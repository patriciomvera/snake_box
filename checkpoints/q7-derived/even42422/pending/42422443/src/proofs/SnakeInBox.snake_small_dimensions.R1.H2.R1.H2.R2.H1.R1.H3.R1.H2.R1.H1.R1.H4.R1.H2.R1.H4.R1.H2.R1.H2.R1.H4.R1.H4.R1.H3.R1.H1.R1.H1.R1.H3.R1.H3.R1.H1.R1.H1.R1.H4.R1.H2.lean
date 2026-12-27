import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012556
namespace Cert012556
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012556
namespace Q7.Orbit012556
open Cert012556
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s16277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 76974940848136) (lf 57349) (lf 57349)) (node (lf 1450033) (lf 7382745158) (lf 1450033) (lf 1450033)) (lf 1099008066820260004) (lf 1116976280136253464)) (node (node (lf 10805715085) (lf 720652913172807692) (lf 10805715085) (lf 10805715085)) (lf 16711688377) (lf 16980549861) (lf 9150539907251877609496)) (node (node (lf 990895282651873420) (lf 11006623780) (lf 990895282651873420) (lf 990895282651873420)) (lf 96718788228420168508112928) (lf 141304359002337) (lf 1117024660526923820)) (node (node (lf 57727112241161) (lf 87967910117408) (lf 57727112241161) (lf 57727112241161)) (lf 8255152219) (lf 3342663) (lf 1117024664016584800))) (node (node (node (lf 2483101701) (lf 9127657480) (lf 2483101701) (lf 2483101701)) (node (lf 434227) (lf 1153051255569743952) (lf 434227) (lf 434227)) (lf 1621361843598311464) (lf 864793392700719162)) (node (node (lf 14429659287) (lf 846753702739410956) (lf 14429659287) (lf 14429659287)) (lf 33539064504365) (lf 140754200477940) (lf 8486511165991677591580)) (node (node (lf 123705863954589) (lf 12617318460) (lf 123705863954589) (lf 123705863954589)) (lf 15369674953) (lf 3547567) (lf 1135039059975962682)) (node (node (lf 11745468579) (lf 792723699739787300) (lf 11745468579) (lf 11745468579)) (lf 138553297895580) (lf 3211615) (lf 76970511982604))) (node (node (node (lf 1122313) (lf 990866690986786824) (lf 1122313) (lf 1122313)) (lf 466967) (lf 138554573168812) (lf 1035945571703898198)) (node (node (lf 85232590831888008332066826) (lf 76972794036236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115557073053) (lf 68726792364093) (lf 1135017068535447592)) (node (node (lf 15235063971) (lf 17180917840) (lf 15235063971) (lf 15235063971)) (lf 2752593) (lf 3211553) (lf 131955624050772)) (node (node (lf 33538124849165) (lf 90167336222756) (lf 33538124849165) (lf 33538124849165)) (lf 6510338081) (lf 3309935) (lf 2023534))) (node (node (node (lf 1155085) (lf 90169349013516) (lf 1155085) (lf 1155085)) (lf 2023575) (lf 2007251) (lf 1080956279746527256)) (node (node (lf 51129505521677) (lf 10335666202) (lf 51129505521677) (lf 51129505521677)) (lf 17114341567) (lf 70927023726687) (lf 9297996777246626889772)) (node (node (lf 8412526040113757855906) (lf 84669777887258) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 135254360342678) (lf 3359031) (lf 1080987070099095636)) (node (node (lf 103915728511117) (lf 990895278289109052) (lf 103915728511117) (lf 103915728511117)) (lf 17181712544) (lf 1008900880973979692) (lf 135802303266876)))) (node (node (node (node (lf 90119) (lf 630578720930889736) (lf 90119) (lf 90119)) (node (lf 1369129474381430828) (lf 120953259130960) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 108203214755541699262988326) (lf 954855489643642920)) (node (node (lf 11879587985) (lf 738667309400621068) (lf 11879587985) (lf 11879587985)) (lf 11585104751533025091634) (lf 16443547829) (lf 1080987066072563736)) (node (node (lf 10805829787) (lf 103365904662576) (lf 10805829787) (lf 10805829787)) (lf 141300197728433) (lf 141304224686305) (lf 1080966177230372916)) (node (node (lf 57727112224777) (lf 1062937480238071840) (lf 57727112224777) (lf 57727112224777)) (lf 12839492374438441861204) (lf 3178833) (lf 1117024664285020260))) (node (node (node (lf 1122437) (lf 693629115714191368) (lf 1122437) (lf 1122437)) (node (lf 1482931) (lf 1062970465721352284) (lf 1482931) (lf 1482931)) (lf 1941613) (lf 963875883037933632)) (node (node (lf 14429642887) (lf 76972793839628) (lf 14429642887) (lf 14429642887)) (lf 35738221977645) (lf 8389615675) (lf 9150539910550412492830)) (node (node (lf 106113677893785) (lf 655430) (lf 106113677893785) (lf 106113677893785)) (lf 125358554284164) (lf 3227913) (lf 1080980471687053376)) (node (node (lf 102266259734690) (lf 8707709969688055742500) (lf 102266259734690) (lf 102266259734690)) (lf 69825364418591) (lf 3391845) (lf 135799082041356))) (node (node (node (lf 1188972293469052934) (lf 74774173319176) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 1564857) (lf 69826438291503) (lf 131956428898400)) (node (node (lf 86871888846994) (lf 76973196771340) (lf 86871888846994) (lf 86871888846994)) (lf 9298023808194401697948) (lf 141304224653533) (lf 1080981569588084776)) (node (node (lf 29140078370853) (lf 852062) (lf 29140078370853) (lf 29140078370853)) (lf 14430150867) (lf 3227941) (lf 1117010368754810966)) (node (node (lf 11068532865974057410596) (lf 96764003139632) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 6510321745) (lf 3252619) (lf 135800424022048))) (node (node (node (lf 9887652997285959254020) (lf 9396092940) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 3825639449) (lf 2056403) (lf 7895981166252251250712)) (node (node (lf 103914654638235) (lf 10737991712) (lf 103914654638235) (lf 103914654638235)) (lf 17114325167) (lf 140754603163894) (lf 9150449846254446313516)) (node (node (lf 8412526040113757855876) (lf 6936714450018637217824) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8120885333) (lf 3391803) (lf 1080987070233313366)) (node (node (lf 130304812884133) (lf 990895279497248828) (lf 130304812884133) (lf 130304812884133)) (lf 15504007331) (lf 16107765827) (lf 16576741446)))) (node (node (node (node (lf 77978150488493595035746308) (lf 87970057289736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106114751766697) (lf 6980091984) (lf 106114751766697) (lf 106114751766697)) (lf 135255434215590) (lf 954857688666898476)) (node (node (lf 792721505079361672) (lf 792710504929165324) (lf 792721505079361672) (lf 792721505079361672)) (lf 16845873339) (lf 974951) (lf 1144046256949018648)) (node (node (lf 12819095707) (lf 11811930160) (lf 12819095707) (lf 12819095707)) (lf 7121298999747529801888) (lf 9482770506747171700960) (lf 131954818580532)) (node (node (lf 97318121824393) (lf 990879886334459936) (lf 97318121824393) (lf 97318121824393)) (lf 12839492374438441811996) (lf 3293521) (lf 1144052859924365436))) (node (node (node (lf 1105927) (lf 8117306057544056471560) (lf 1105927) (lf 1105927)) (lf 11363716799950966136882) (lf 1639378441399517228) (lf 1144019868133081152)) (node (node (lf 10330428900450345598984) (lf 76972793921548) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570810925) (lf 17114816699) (lf 8486276985408123666472)) (node (node (lf 106113677861009) (lf 15838576710) (lf 106113677861009) (lf 106113677861009)) (lf 1468220762288046086) (lf 3244301) (lf 9150548936441364922432)) (node (node (lf 12483674274) (lf 1062939679261245476) (lf 12483674274) (lf 12483674274)) (lf 12913288357932668993566) (lf 3309929) (lf 16577331248))) (node (node (node (lf 110512261177481) (lf 74773770780680) (lf 110512261177481) (lf 110512261177481)) (lf 1564851) (lf 17181843692) (lf 139654084034686)) (node (node (lf 1286173) (lf 90170288537626) (lf 1286173) (lf 1286173)) (lf 4362592303) (lf 139104664527037) (lf 1080990365681238056)) (node (node (lf 88255274414894044227608610) (lf 901224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1744981) (lf 3440943) (lf 1144037464077221984)) (node (node (lf 15906250925) (lf 96763332132912) (lf 15906250925) (lf 15906250925)) (lf 53332555735073) (lf 3391869) (lf 135800424300576))) (node (node (node (lf 94568470151309) (lf 693631313126834188) (lf 94568470151309) (lf 94568470151309)) (lf 8120705081) (lf 8121131061) (lf 7896071238244798824472)) (node (node (lf 121508719730843) (lf 10738270240) (lf 121508719730843) (lf 121508719730843)) (lf 35738221944865) (lf 2105473) (lf 1080980470344876076)) (node (node (lf 11745435815) (lf 738678307201253408) (lf 11745435815) (lf 11745435815)) (lf 8120885273) (lf 3440961) (lf 1080989269256601686)) (node (node (lf 1433647) (lf 6979977286) (lf 1433647) (lf 1433647)) (lf 59930430971941) (lf 131956831207435) (lf 16576741456)))) (node (node (node (node (lf 1335431) (lf 9127378952) (lf 1335431) (lf 1335431)) (node (lf 8855301943827497320616) (lf 129749620686928) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 66527500754985) (lf 837768496401563700)) (node (node (lf 2080579607) (lf 8707655913298387664908) (lf 2080579607) (lf 2080579607)) (lf 1548349) (lf 2023639) (lf 8486367050803601473564)) (node (node (lf 35736342732825) (lf 12617039932) (lf 35736342732825) (lf 35736342732825)) (lf 9445602263833815416992) (lf 9482761497348356702400) (lf 1135039059573309492)) (node (node (lf 792726454291169416) (lf 87968313049120) (lf 792726454291169416) (lf 792726454291169416)) (lf 139103053717661) (lf 3195229) (lf 846775145363636232))) (node (node (node (lf 1122439) (lf 8117360100739585015816) (lf 1122439) (lf 1122439)) (lf 1098981675520925874) (lf 139104127590573) (lf 963886878154211412)) (node (node (lf 101165808427158) (lf 990868890144440332) (lf 101165808427158) (lf 101165808427158)) (lf 139100906021021) (lf 70926889492573) (lf 7896071247040891846696)) (node (node (lf 7084274890716363292816) (lf 770128) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 745483) (lf 3490073) (lf 1080990367291850816)) (node (node (lf 59926672416805) (lf 90166933454884) (lf 59926672416805) (lf 59926672416805)) (lf 70925010329693) (lf 3260781) (lf 974928))) (node (node (node (lf 7379454313395251101828) (lf 74774173515784) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1564823) (lf 111830139851395718072385586) (lf 900812294651707416)) (node (node (lf 33537051025421) (lf 10335420442) (lf 33537051025421) (lf 33537051025421)) (lf 8523341871) (lf 9335178535360133824700) (lf 6862999537914772619308)) (node (node (lf 125905692565667) (lf 792718203121172506) (lf 125905692565667) (lf 125905692565667)) (lf 1761367) (lf 3375413) (lf 138554572865660)) (node (node (lf 12684992653) (lf 1062946276331208752) (lf 12684992653) (lf 12684992653)) (lf 141302345474209) (lf 3473791) (lf 135800692654116))) (node (node (node (lf 1433745) (lf 6051252709085342334988) (lf 1433745) (lf 1433745)) (lf 12416622745) (lf 16980582645) (lf 131954818351128)) (node (node (lf 121508719730829) (lf 103365099356196) (lf 121508719730829) (lf 121508719730829)) (lf 96716463925156082222497824) (lf 70927023808577) (lf 9150548925446248644652)) (node (node (lf 15503581351) (lf 792721502729797664) (lf 15503581351) (lf 15503581351)) (lf 8120967193) (lf 3211591) (lf 1135039061855010902)) (node (node (lf 11879702695) (lf 120953259130950) (lf 11879702695) (lf 11879702695)) (lf 15369789605) (lf 963853892805378072) (lf 135805524607070))))) (node (node (node (node (node (lf 90117) (lf 6051162634893771505672) (lf 90117) (lf 90117)) (node (lf 35737416622121) (lf 129749620686918) (lf 35737416622121) (lf 35737416622121)) (lf 61029942616135) (lf 774704907478728732)) (node (node (lf 11879456909) (lf 720652913575460876) (lf 11879456909) (lf 11879456909)) (lf 12416524441) (lf 16980549845) (lf 8265105198911463276568)) (node (node (lf 990895282853224588) (lf 11006705700) (lf 990895282853224588) (lf 990895282853224588)) (lf 141300197744829) (lf 141304358772929) (lf 1144046258291195948)) (node (node (lf 26940786647049) (lf 990879885126402080) (lf 26940786647049) (lf 26940786647049)) (lf 6241869851) (lf 3162443) (lf 1135039062526099552))) (node (node (node (lf 2483134469) (lf 129751499767816) (lf 2483134469) (lf 2483134469)) (node (lf 483379) (lf 140746079191120) (lf 483379) (lf 483379)) (lf 1621361843598295080) (lf 131953878761530)) (node (node (lf 10671546515) (lf 846753703142064140) (lf 10671546515) (lf 10671546515)) (lf 68723570860085) (lf 1153058410315284664) (lf 1080987066340999196)) (node (node (lf 123705863954585) (lf 129754989428796) (lf 123705863954585) (lf 123705863954585)) (lf 15302557896) (lf 3383707) (lf 7896161332227578953792)) (node (node (lf 12550791341) (lf 8117360116132747804708) (lf 12550791341) (lf 12550791341)) (lf 69825498701911) (lf 3244383) (lf 76973800472588))) (node (node (node (lf 1188963496369373188) (lf 74773770584072) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 516119) (lf 138554371768492) (lf 131955757809750)) (node (node (lf 102815008792731) (lf 1062926485121908748) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472877) (lf 114852675792889672658288700) (lf 7896161319033439420456)) (node (node (lf 1368227) (lf 14764802140) (lf 1368227) (lf 1368227)) (lf 22549364817) (lf 3277089) (lf 1008923977697722454)) (node (node (lf 59927477723173) (lf 8707709976285125509168) (lf 59927477723173) (lf 59927477723173)) (lf 70925010329681) (lf 3482023) (lf 135800021368858))) (node (node (node (lf 1206980094170578948) (lf 9395814412) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 9076653869361316282518) (lf 2023651) (lf 9150341748868272947224)) (node (node (lf 51131384602653) (lf 90170691190816) (lf 51131384602653) (lf 51131384602653)) (lf 12819325103) (lf 70927023595583) (lf 7822284272944942678060)) (node (node (lf 8412490009117514285188) (lf 84668704227354) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 135254360342678) (lf 3424567) (lf 9150593983432754987092)) (node (node (lf 130304812916909) (lf 103361072906300) (lf 130304812916909) (lf 130304812916909)) (lf 6913040483) (lf 109964048228416) (lf 135802303348796)))) (node (node (node (node (lf 155655) (lf 630578721601978376) (lf 155655) (lf 155655)) (node (lf 1369129474381414440) (lf 1062970465587003472) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 108203214782563847118569510) (lf 963862688898400296)) (node (node (lf 88520417976457) (lf 738667310071709708) (lf 88520417976457) (lf 88520417976457)) (lf 94905178124558541550665754) (lf 16443416757) (lf 9150593950447406153752)) (node (node (lf 10805829783) (lf 11811733552) (lf 10805829783) (lf 10805829783)) (lf 141300197728417) (lf 141303956250849) (lf 9297996781644673400884)) (node (node (lf 57728186064937) (lf 87968312852512) (lf 57728186064937) (lf 57728186064937)) (lf 12839366271999406669852) (lf 3211601) (lf 1117024664419237990))) (node (node (node (lf 11074117765) (lf 6936714436824497684488) (lf 11074117765) (lf 11074117765)) (lf 1532083) (lf 68726792478765) (lf 131954281414720)) (node (node (lf 1253401) (lf 1062926485121712140) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 8523833435) (lf 9150548917749667250206)) (node (node (lf 123705863938201) (lf 14764703814) (lf 123705863938201) (lf 123705863938201)) (lf 15302557828) (lf 3326217) (lf 8265105220901695832128)) (node (node (lf 11678351522) (lf 846766897281597476) (lf 11678351522) (lf 11678351522)) (lf 12913288357932669026390) (lf 3408231) (lf 135799082123276))) (node (node (node (lf 1188972293469052932) (lf 990866691121184776) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 1515687) (lf 1648386740300103782) (lf 131956831551590)) (node (node (lf 102265185861787) (lf 1062926485256241164) (lf 102265185861787) (lf 102265185861787)) (lf 9298023808194401632412) (lf 141304224653501) (lf 9150548923247225389096)) (node (node (lf 55528357437477) (lf 15838576734) (lf 55528357437477) (lf 55528357437477)) (lf 14295916691) (lf 3309861) (lf 1035951073020133472)) (node (node (lf 11879686309) (lf 1062946276331012144) (lf 11879686309) (lf 11879686309)) (lf 8657838173) (lf 3449251) (lf 87966299349024))) (node (node (node (lf 95118293082253) (lf 129751768203276) (lf 95118293082253) (lf 95118293082253)) (lf 8120639541) (lf 1859795) (lf 1080958478769815576)) (node (node (lf 121506840682651) (lf 10738073632) (lf 121506840682651) (lf 121506840682651)) (lf 17114325151) (lf 1153061709118619838) (lf 9298023798844391161900)) (node (node (lf 1368103) (lf 738678305187987488) (lf 1368103) (lf 1368103)) (lf 5839167513) (lf 3350935) (lf 9150593984532266614870)) (node (node (lf 130303739076749) (lf 103361475838012) (lf 130303739076749) (lf 130303739076749)) (lf 126459139874978) (lf 138551887888451) (lf 135805524607046)))) (node (node (node (node (lf 1204357) (lf 90169080578056) (lf 1204357) (lf 1204357)) (node (lf 106114751766673) (lf 129749620605008) (lf 106114751766673) (lf 106114751766673)) (lf 16510673062) (lf 963864887921655852)) (node (node (lf 10403111059) (lf 792710505600253964) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 2040055) (lf 1080956280014962716)) (node (node (lf 855771900802187414) (lf 11812012080) (lf 855771900802187414) (lf 855771900802187414)) (lf 9445602264933595545776) (lf 9482770506747171700928) (lf 8265105214304626065460)) (node (node (lf 101716168319113) (lf 87967910314016) (lf 101716168319113) (lf 101716168319113)) (lf 139103322218709) (lf 3342673) (lf 16576659507))) (node (node (node (lf 4764803079) (lf 8707601867903835865096) (lf 4764803079) (lf 4764803079)) (lf 11363716797751741530148) (lf 13429788191944845590572) (lf 117661167124566)) (node (node (lf 88520954929289) (lf 1062926485121794060) (lf 88520954929289) (lf 88520954929289)) (lf 68723570810909) (lf 139654890217658) (lf 1080958479843557416)) (node (node (lf 123705863905425) (lf 901190) (lf 123705863905425) (lf 123705863905425)) (lf 1468229558381068294) (lf 3260685) (lf 8486511185782886891584)) (node (node (lf 1417261) (lf 90167336026148) (lf 1417261) (lf 1417261)) (lf 1843297) (lf 3178861) (lf 12617932860))) (node (node (node (lf 110512261243017) (lf 1062924286098653192) (lf 110512261243017) (lf 110512261243017)) (lf 1466535) (lf 140753663525040) (lf 1135043455203901560)) (node (node (lf 18143888236557) (lf 96767358402586) (lf 18143888236557) (lf 18143888236557)) (lf 4362592287) (lf 139104127525053) (lf 1117024660258488360)) (node (node (lf 88255274378863047984037892) (lf 15838593132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14832804051) (lf 3457327) (lf 131956697792612)) (node (node (lf 12684992677) (lf 96764003221552) (lf 12684992677) (lf 12684992677)) (lf 8657838161) (lf 3416479) (lf 846775147242684452))) (node (node (node (lf 94568470126724) (lf 693631313797922828) (lf 94568470126724) (lf 94568470126724)) (lf 8120639513) (lf 8389566565) (lf 8265006119719660945432)) (node (node (lf 103914654638221) (lf 129753110380576) (lf 103914654638221) (lf 103914654638221)) (lf 70922862567473) (lf 70927023841401) (lf 9150539918246993887276)) (node (node (lf 11342766215) (lf 792721500716531744) (lf 11342766215) (lf 11342766215)) (lf 8120967253) (lf 3473729) (lf 1080990368768245846)) (node (node (lf 1360121175547961382) (lf 129749620490310) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 64328745918501) (lf 702645114417414168) (lf 135805524607056)))) (node (node (node (node (lf 1335443) (lf 9127460872) (lf 1335443) (lf 1335443)) (node (lf 8855234388183685070992) (lf 7382827088) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 66527500738601) (lf 864790094165835828)) (node (node (lf 10268893331) (lf 792710507613519884) (lf 10268893331) (lf 10268893331)) (lf 35738222026805) (lf 2039929) (lf 1080969474154692636)) (node (node (lf 10625756950164884652056) (lf 12617121852) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 581699) (lf 3162371) (lf 1080969476167958586)) (node (node (lf 828755251310133384) (lf 1153009474127855648) (lf 828755251310133384) (lf 828755251310133384)) (lf 138553499295956) (lf 3277149) (lf 12013633548))) (node (node (node (lf 10134560903) (lf 846751501434454024) (lf 10134560903) (lf 10134560903)) (lf 1098979476296319140) (lf 138554573168868) (lf 131955623592020)) (node (node (lf 101165338640520) (lf 990868890815528972) (lf 101165338640520) (lf 101165338640520)) (lf 106115557138605) (lf 70926889492541) (lf 1080969474959999016)) (node (node (lf 8264866511433774596240) (lf 852048) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1486246157188874250) (lf 3162395) (lf 1117024661869101120)) (node (node (lf 33538393350157) (lf 90167336108068) (lf 33538393350157) (lf 33538393350157)) (lf 53332690051105) (lf 3309933) (lf 2023504))) (node (node (node (lf 7379454317793297612932) (lf 1062924286232985608) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 2023615) (lf 2023669) (lf 7822176175558769311768)) (node (node (lf 51129237069837) (lf 10335535130) (lf 51129237069837) (lf 51129237069837)) (lf 12953575611) (lf 9445872510601273245884) (lf 7084360466799689891884)) (node (node (lf 125905692598437) (lf 792718203792261146) (lf 125905692598437) (lf 125905692598437)) (lf 6376054855) (lf 3391797) (lf 8265105231896812109908)) (node (node (lf 15906349229) (lf 1062946276331290672) (lf 15906349229) (lf 15906349229)) (lf 17181712604) (lf 16107307019) (lf 135800692736036))) (node (node (node (lf 1433759) (lf 6936696424625011425292) (lf 1433759) (lf 1433759)) (lf 16711622837) (lf 16712114405) (lf 1117002668952191000)) (node (node (lf 846764701413228684) (lf 11006427172) (lf 846764701413228684) (lf 846764701413228684)) (lf 96718788228421268288241696) (lf 70927023611969) (lf 8486511174787770613804)) (node (node (lf 8486285992611741450374) (lf 846764697855688736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1549291054145634328) (lf 3227975) (lf 1144046261109768278)) (node (node (lf 12819243183) (lf 1062970465587003462) (lf 12819243183) (lf 12819243183)) (lf 16443613413) (lf 1008889889079164952) (lf 140754065293406))))) (node (node (node (node (node (lf 286725) (lf 6493884492663606050824) (lf 286725) (lf 286725)) (node (lf 35737416605737) (lf 7382827078) (lf 35737416605737) (lf 35737416605737)) (lf 57731273252903) (lf 1035913685866692636)) (node (node (lf 10805715081) (lf 6493992581253686394892) (lf 10805715081) (lf 10805715081)) (lf 16711622825) (lf 16980549813) (lf 1080981568514342936)) (node (node (lf 1302559) (lf 129753378816036) (lf 1302559) (lf 1302559)) (lf 106115557171377) (lf 141304224751841) (lf 1008916279371497518)) (node (node (lf 57727649128485) (lf 87967239110688) (lf 57727649128485) (lf 57727649128485)) (lf 6376087579) (lf 3195211) (lf 1144046261780856928))) (node (node (node (lf 9463472261) (lf 9127706632) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 1153042459476607068) (lf 417827) (lf 417827)) (lf 7449976939) (lf 1135009370343440442)) (node (node (lf 14429642899) (lf 76971183226892) (lf 14429642899) (lf 14429642899)) (lf 68723570860077) (lf 136905708437688) (lf 1080990364875931676)) (node (node (lf 106113677910161) (lf 12617367612) (lf 106113677910161) (lf 106113677910161)) (lf 14228717700) (lf 3178761) (lf 8265096213702441074752)) (node (node (lf 12550774947) (lf 8707655926492527198244) (lf 12550774947) (lf 12550774947)) (lf 53332690001951) (lf 3277151) (lf 135799081844748))) (node (node (node (lf 1188972292462395396) (lf 74773099577352) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 93696104730989123072213014) (lf 69826438324327) (lf 1117010364996714582)) (node (node (lf 102815008776339) (lf 76973196689420) (lf 102815008776339) (lf 102815008776339)) (lf 139101174472861) (lf 141304224768237) (lf 9150539916047970631720)) (node (node (lf 1859747) (lf 129757136912476) (lf 1859747) (lf 1859747)) (lf 22549364817) (lf 3326241) (lf 1035945575461994582)) (node (node (lf 59926403915789) (lf 96762392526896) (lf 59926403915789) (lf 59926403915789)) (lf 53332689952801) (lf 3391859) (lf 135800021565466))) (node (node (node (lf 1206988890263601156) (lf 9395896332) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1515577) (lf 2023635) (lf 7084324427007554584600)) (node (node (lf 51131384569869) (lf 96767761055776) (lf 51131384569869) (lf 51131384569869)) (lf 12819325087) (lf 115457138711704186634616894) (lf 8486367059599694495788)) (node (node (lf 8412526037914533249156) (lf 84669375315994) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 16510541974) (lf 3473719) (lf 1117024663211278420)) (node (node (lf 130304007577741) (lf 103361475559484) (lf 130304007577741) (lf 130304007577741)) (lf 15504023779) (lf 123158724870211) (lf 16576544838)))) (node (node (node (node (lf 286727) (lf 630578722004631560) (lf 286727) (lf 286727)) (node (lf 97318524493969) (lf 120953661784144) (lf 97318524493969) (lf 97318524493969)) (lf 16510673122) (lf 131952670801960)) (node (node (lf 97316510998665) (lf 738667311011233804) (lf 97316510998665) (lf 97316510998665)) (lf 12819341499) (lf 2023543) (lf 1117024659184746520)) (node (node (lf 12819112095) (lf 11811815472) (lf 12819112095) (lf 12819112095)) (lf 141300197695649) (lf 141303956119745) (lf 7896071253637961613364)) (node (node (lf 57727649128457) (lf 1153009474127659040) (lf 57727649128457) (lf 57727649128457)) (lf 12839492374438441861148) (lf 3244369) (lf 1135043461646352504))) (node (node (node (lf 1155205) (lf 738665110377365512) (lf 1155205) (lf 1155205)) (lf 1466531) (lf 1639378441399517284) (lf 1116998270368809024)) (node (node (lf 2214797335) (lf 76973196492812) (lf 2214797335) (lf 2214797335)) (lf 68723839311917) (lf 17114833147) (lf 1080987066475216926)) (node (node (lf 123705863938193) (lf 770118) (lf 123705863938193) (lf 123705863938193)) (lf 56630687883271) (lf 3178765) (lf 8486466149786613104704)) (node (node (lf 12483674284) (lf 90165322760228) (lf 12483674284) (lf 12483674284)) (lf 12913153249393756520478) (lf 3457383) (lf 12013797408))) (node (node (node (lf 110510650499207) (lf 990866691792273416) (lf 110510650499207) (lf 110510650499207)) (lf 1515671) (lf 1648378493627318318) (lf 136355549151352)) (node (node (lf 102265051635858) (lf 1152998479011627020) (lf 102265051635858) (lf 102265051635858)) (lf 9298023808193998979228) (lf 141304224522429) (lf 1080987067146305576)) (node (node (lf 55528894308389) (lf 901214) (lf 55528894308389) (lf 55528894308389)) (lf 14430134419) (lf 3457325) (lf 131956429357152)) (node (node (lf 12685025453) (lf 96764405792816) (lf 12685025453) (lf 12685025453)) (lf 6510321697) (lf 3187075) (lf 87968916832288))) (node (node (node (lf 85771571798148) (lf 9396142092) (lf 85771571798148) (lf 85771571798148)) (lf 4362543145) (lf 9224480056518695862450) (lf 9150359763266782461976)) (node (node (lf 103914386186381) (lf 120957017227296) (lf 103914386186381) (lf 103914386186381)) (lf 1581121) (lf 140754603131070) (lf 131954818514988)) (node (node (lf 6912548903) (lf 8117306070738196004896) (lf 6912548903) (lf 6912548903)) (lf 8120967255) (lf 3375425) (lf 9371954913417183887446)) (node (node (lf 130304812884109) (lf 120952453726278) (lf 130304812884109) (lf 130304812884109)) (lf 1876069) (lf 131956428505099) (lf 140754065293382)))) (node (node (node (node (lf 1335429) (lf 96766150443016) (lf 1335429) (lf 1335429)) (node (lf 106114751733905) (lf 7382745168) (lf 106114751733905) (lf 106114751733905)) (lf 66527500755045) (lf 131952939237420)) (node (node (lf 14161240211) (lf 792710506539778060) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 2089207) (lf 8486276978811053899804)) (node (node (lf 1318945) (lf 11812061232) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 9482770506746634698944) (lf 1080981570393391156)) (node (node (lf 101716705222793) (lf 87968312967200) (lf 101716705222793) (lf 101716705222793)) (lf 123709890928797) (lf 3227993) (lf 12013600776))) (node (node (node (lf 4764917767) (lf 738665113061720072) (lf 4764917767) (lf 4764917767)) (lf 103916265447589) (lf 1639378441399468076) (lf 123158725263456)) (node (node (lf 101715631349897) (lf 76973196574732) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472891) (lf 2072701) (lf 900818892795314216)) (node (node (lf 123708011454617) (lf 17180917830) (lf 123708011454617) (lf 123708011454617)) (lf 1646728) (lf 3293453) (lf 1080987068756918336)) (node (node (lf 33538393350181) (lf 990882084149657636) (lf 33538393350181) (lf 33538393350181)) (lf 6510338141) (lf 3195245) (lf 1466438))) (node (node (node (lf 6198790635083801870468) (lf 1152996279988240392) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1466519) (lf 16175169712) (lf 1144050654458658936)) (node (node (lf 33537319477275) (lf 103364428267546) (lf 33537319477275) (lf 33537319477275)) (lf 8523358271) (lf 9445872513900345000124) (lf 1144046258022760488)) (node (node (lf 88255274414894044227608580) (lf 738675006653104154) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 16443482325) (lf 3211569) (lf 131956832010342)) (node (node (lf 11611185293) (lf 96764405874736) (lf 11611185293) (lf 11611185293)) (lf 6510223393) (lf 3441021) (lf 135800692457508))) (node (node (node (lf 11745239175) (lf 693631315408535564) (lf 11745239175) (lf 11745239175)) (lf 12953526453) (lf 8389566517) (lf 963880281621315608)) (node (node (lf 121506840682637) (lf 10738319392) (lf 121506840682637) (lf 121506840682637)) (lf 70922862567457) (lf 70927023841345) (lf 8486466138791496826924)) (node (node (lf 15503532199) (lf 8117360113933724549152) (lf 15503532199) (lf 15503532199)) (lf 6510256153) (lf 3522881) (lf 9150621006130030886998)) (node (node (lf 1360147564766552102) (lf 7382630470) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 13134604255219359170596) (lf 864774701003046936) (lf 16576790608)))) (node (node (node (node (lf 89070240841860) (lf 120955406614536) (lf 89070240841860) (lf 89070240841860)) (node (lf 8855301943827497320592) (lf 140746079141968) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1621361843598311524) (lf 131953476108340)) (node (node (lf 10671562903) (lf 846753700457709580) (lf 10671562903) (lf 10671562903)) (lf 35738222026797) (lf 8658034793) (lf 1008916278163537948)) (node (node (lf 10625756967207516225564) (lf 120958896275516) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 680003) (lf 3318163) (lf 9298023806540972556346)) (node (node (lf 828759099802173576) (lf 6936768495413189017636) (lf 828759099802173576) (lf 828759099802173576)) (lf 123160135106716) (lf 3293533) (lf 792710503654096908))) (node (node (node (lf 11208302727) (lf 846751503716155400) (lf 11208302727) (lf 11208302727)) (lf 1098981675319574692) (lf 1135039063399366828) (lf 1117009265485086804)) (node (node (lf 101165808427144) (lf 990868891218182156) (lf 101165808427144) (lf 101165808427144)) (lf 106115557138589) (lf 70926889361469) (lf 9150449844055423057960)) (node (node (lf 8265006124671624773776) (lf 15838576720) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 22549364817) (lf 3195163) (lf 1135039060378615872)) (node (node (lf 59927477755949) (lf 1153011673150914596) (lf 59927477755949) (lf 59927477755949)) (lf 6510338129) (lf 3342701) (lf 15839158380))) (node (node (node (lf 106507) (lf 1152996279988371464) (lf 106507) (lf 106507)) (lf 1368215) (lf 2056437) (lf 7895963151853741735960)) (node (node (lf 51131384569883) (lf 10335617050) (lf 51131384569883) (lf 51131384569883)) (lf 12953575599) (lf 2089087) (lf 9297969755648862617644)) (node (node (lf 125906229502117) (lf 846761399320805402) (lf 125906229502117) (lf 125906229502117)) (lf 5839052823) (lf 3424565) (lf 1080981572540874836)) (node (node (lf 15906218125) (lf 96764406071344) (lf 15906218125) (lf 15906218125)) (lf 15101296800) (lf 131952669949963) (lf 103366106071100))) (node (node (node (lf 95668115996806) (lf 720652911562194956) (lf 95668115996806) (lf 95668115996806)) (lf 12953526441) (lf 16712114389) (lf 7896161310237346398232)) (node (node (lf 990879889489084556) (lf 11006509092) (lf 990879889489084556) (lf 990879889489084556)) (lf 96718788228421268288176160) (lf 70926889590849) (lf 1080987067414741036)) (node (node (lf 1384489) (lf 846764698258341920) (lf 1384489) (lf 1384489)) (lf 6376104027) (lf 3260743) (lf 1080989269927690336)) (node (node (lf 1433767) (lf 120953661784134) (lf 1433767) (lf 1433767)) (lf 15906676901) (lf 1035911486843437080) (lf 135805524607080))))) (node (node (node (node (node (lf 548869) (lf 630578719320277000) (lf 548869) (lf 548869)) (node (lf 1369121227842879528) (lf 120952588042320) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 108203214782563847118798886) (lf 131951999713310)) (node (node (lf 11879456905) (lf 6936714439023520940044) (lf 11879456905) (lf 11879456905)) (lf 16711622809) (lf 16443547861) (lf 9150548914451132366872)) (node (node (lf 52229017165851) (lf 11006754852) (lf 52229017165851) (lf 52229017165851)) (lf 106115557105825) (lf 141304224751809) (lf 7084387492795500675124)) (node (node (lf 57728185999397) (lf 87967910199328) (lf 57728185999397) (lf 57728185999397)) (lf 1810525) (lf 3244363) (lf 1080990369707769956))) (node (node (node (lf 11074084997) (lf 140746616209416) (lf 11074084997) (lf 11074084997)) (node (lf 417811) (lf 1062970465587101788) (lf 417811) (lf 417811)) (lf 8255283307) (lf 954868683783176256)) (node (node (lf 14429708439) (lf 76972122750988) (lf 14429708439) (lf 14429708439)) (lf 68723570860061) (lf 140754200477880) (lf 7896161313535881281566)) (node (node (lf 123708011454623) (lf 140750105870396) (lf 123708011454623) (lf 123708011454623)) (lf 15302459524) (lf 3211529) (lf 8486457142587358347328)) (node (node (lf 12550791331) (lf 846766894597242916) (lf 12550791331) (lf 12550791331)) (lf 69825364451415) (lf 3318163) (lf 135799081926668))) (node (node (node (lf 9740061028098481635332) (lf 74773770665992) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1515699) (lf 61030076833839) (lf 1035951069262037088)) (node (node (lf 837756402579759250) (lf 1062926485121990668) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401697964) (lf 139105067180253) (lf 8486466136592473571368)) (node (node (lf 1351717) (lf 14764851292) (lf 1351717) (lf 1351717)) (lf 22549364817) (lf 3195173) (lf 131955758268502)) (node (node (lf 59927477723149) (lf 96763332050992) (lf 59927477723149) (lf 59927477723149)) (lf 70925010329633) (lf 3539315) (lf 135800021647386))) (node (node (node (lf 1206988891270258698) (lf 9396011020) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 4362543157) (lf 2056419) (lf 7822194189957278826520)) (node (node (lf 88521223397517) (lf 103364830920736) (lf 88521223397517) (lf 88521223397517)) (lf 17114325179) (lf 141304358985919) (lf 1080969475228434476)) (node (node (lf 8412526040113556504708) (lf 84669777969178) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6510272597) (lf 3359035) (lf 1144046260975550548)) (node (node (lf 103915460010125) (lf 990895279094595644) (lf 103915460010125) (lf 103915460010125)) (lf 15369789603) (lf 16107765771) (lf 16576659526)))) (node (node (node (node (lf 548871) (lf 84671522357256) (lf 548871) (lf 548871)) (node (lf 106114751783057) (lf 1153042459476590672) (lf 106114751783057) (lf 106114751783057)) (lf 135255434215590) (lf 1116985076229275688)) (node (node (lf 97317584773261) (lf 738667312084975628) (lf 97317584773261) (lf 97317584773261)) (lf 12685107355) (lf 1040503) (lf 1135039057694261272)) (node (node (lf 10671579287) (lf 120958090969136) (lf 10671579287) (lf 10671579287)) (lf 141300197630113) (lf 141303419248833) (lf 9298023803242437673012)) (node (node (lf 92919941079177) (lf 990879885260718112) (lf 92919941079177) (lf 92919941079177)) (lf 12839492372788973043740) (lf 3260753) (lf 1144050660901109880))) (node (node (node (lf 1351813) (lf 738665111048454152) (lf 1351813) (lf 1351813)) (lf 1466515) (lf 1639370194860933164) (lf 1135012668878323776)) (node (node (lf 2214797321) (lf 76972122832908) (lf 2214797321) (lf 2214797321)) (lf 33538661785629) (lf 16980598971) (lf 900814494748737576)) (node (node (lf 123708011454621) (lf 852038) (lf 123708011454621) (lf 123708011454621)) (lf 1468229559387742274) (lf 3195149) (lf 1080981571198697536)) (node (node (lf 12483657890) (lf 90166262284324) (lf 12483657890) (lf 12483657890)) (lf 12913288357932669026334) (lf 3228009) (lf 12013928496))) (node (node (node (lf 110511187435657) (lf 990866692194926600) (lf 110511187435657) (lf 110511187435657)) (lf 2023609) (lf 141303419347121) (lf 138554572406908)) (node (node (lf 102265185853586) (lf 87971265249306) (lf 102265185853586) (lf 102265185853586)) (lf 4362592315) (lf 139104664527069) (lf 1080989266169593896)) (node (node (lf 88253503491431971867082756) (lf 15838576744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117661972979858) (lf 3408175) (lf 1117015866312949856)) (node (node (lf 11879686285) (lf 990888681219424304) (lf 11879686285) (lf 11879686285)) (lf 70925010313297) (lf 3219847) (lf 135800424103968))) (node (node (node (lf 94567664820356) (lf 5903651734897633214476) (lf 94567664820356) (lf 94567664820356)) (lf 4362543129) (lf 8389599349) (lf 7822203197156533583896)) (node (node (lf 121506572230797) (lf 10738188320) (lf 121506572230797) (lf 121506572230797)) (lf 35738356162593) (lf 140204511772862) (lf 7896161321232462676012)) (node (node (lf 11342766243) (lf 738678306127511584) (lf 11342766243) (lf 11342766243)) (lf 6510272537) (lf 3408193) (lf 8486529212276024311894)) (node (node (lf 8707709976289488437388) (lf 6308888646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 64328745951333) (lf 131956428505155) (lf 16576659536)))) (node (node (node (node (lf 1204359) (lf 103363220307976) (lf 1204359) (lf 1204359)) (node (lf 7084346957107568115856) (lf 140746079060048) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57731273498665) (lf 1116987275252531244)) (node (node (lf 945853788618670227) (lf 792710507210866700) (lf 945853788618670227) (lf 945853788618670227)) (lf 9224227824150620029082) (lf 2023655) (lf 1080958479038251036)) (node (node (lf 35736342749209) (lf 140749300564016) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933327044768) (lf 9482770504547611443392) (lf 1080987067951611956)) (node (node (lf 828759099802173604) (lf 1062937480238268448) (lf 828759099802173604) (lf 828759099802173604)) (lf 139103322218653) (lf 3178845) (lf 806234502379896840))) (node (node (node (lf 4765048839) (lf 792708306576998408) (lf 4765048839) (lf 4765048839)) (lf 9002857885867424759972) (lf 132507057823917) (lf 16107765904)) (node (node (lf 87971199107208) (lf 1152998479011381260) (lf 87971199107208) (lf 87971199107208)) (lf 139100906021045) (lf 68727732019293) (lf 7822284270745919422504)) (node (node (lf 123708011454609) (lf 14764703824) (lf 123708011454609) (lf 123708011454609)) (lf 876635) (lf 3326221) (lf 9150593972437638709312)) (node (node (lf 26941055082509) (lf 90166262366244) (lf 26941055082509) (lf 26941055082509)) (lf 53332690051153) (lf 3244397) (lf 2023494))) (node (node (node (lf 7379382255801213173892) (lf 1062924286098735112) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1564839) (lf 17181843632) (lf 1144052853481914492)) (node (node (lf 51129505521691) (lf 10335338522) (lf 51129505521691) (lf 51129505521691)) (lf 4228341791) (lf 9445872513899808129212) (lf 8486285994806401679404)) (node (node (lf 125905424130211) (lf 792718202181648410) (lf 125905424130211) (lf 125905424130211)) (lf 134155184283858) (lf 3309873) (lf 136355549610104)) (node (node (lf 15906218149) (lf 990888682024828976) (lf 15906218149) (lf 15906218149)) (lf 8657838113) (lf 3383707) (lf 135800692539428))) (node (node (node (lf 1302673) (lf 693631315811188748) (lf 1302673) (lf 1302673)) (lf 12416622761) (lf 7852433461) (lf 1008916277895102488)) (node (node (lf 121508719763613) (lf 96768029491236) (lf 121508719763613) (lf 121508719763613)) (lf 70922862469153) (lf 70927023808609) (lf 1080981569856520236)) (node (node (lf 15503515811) (lf 792721501656055840) (lf 15503515811) (lf 15503515811)) (lf 8120868889) (lf 3162439) (lf 1117024663345496150)) (node (node (lf 1450159) (lf 140746078945350) (lf 1450159) (lf 1450159)) (lf 15906676963) (lf 954846693550620696) (lf 16576741470)))) (node (node (node (node (lf 872488965) (lf 9127575560) (lf 872488965) (lf 872488965)) (node (lf 8855301943827363070096) (lf 129749754937424) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1621353597059760168) (lf 1135006071808557108)) (node (node (lf 10268893319) (lf 8117414146134136815628) (lf 10268893319) (lf 10268893319)) (lf 68723839311931) (lf 8121032761) (lf 131954818383900)) (node (node (lf 10625756967207516209176) (lf 12617236540) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 811075) (lf 3514795) (lf 1080987068354265146)) (node (node (lf 828759099802157192) (lf 792723699068698660) (lf 828759099802157192) (lf 828759099802157192)) (lf 138553499295900) (lf 3162463) (lf 792710508217499660))) (node (node (node (lf 1368199) (lf 846751504118808584) (lf 1368199) (lf 1368199)) (lf 516153) (lf 131957302001836) (lf 1008923973939626070)) (node (node (lf 32437673631771) (lf 9445723834631716569100) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 68727329366109) (lf 131954818482216)) (node (node (lf 1351843) (lf 901200) (lf 1351843) (lf 1351843)) (lf 22549364817) (lf 3178785) (lf 1144046259633373248)) (node (node (lf 59926672416781) (lf 990882085357715492) (lf 59926672416781) (lf 59926672416781)) (lf 8657838175) (lf 3285391) (lf 16577822828))) (node (node (node (lf 221195) (lf 87970325725196) (lf 221195) (lf 221195)) (lf 2023591) (lf 2007267) (lf 8264898033328603856920)) (node (node (lf 33537319477261) (lf 129752707727386) (lf 33537319477261) (lf 33537319477261)) (lf 12953575583) (lf 70927023824991) (lf 7084387488397454164012)) (node (node (lf 6641602578041397330052) (lf 84667764621338) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16510542034) (lf 3506485) (lf 9150548947436481200212)) (node (node (lf 97318390243469) (lf 1062946276465541168) (lf 97318390243469) (lf 97318390243469)) (lf 140752589652128) (lf 131952670171176) (lf 135802303070268))) (node (node (node (lf 9731940489) (lf 720652912501719052) (lf 9731940489) (lf 9731940489)) (lf 12953526425) (lf 16712114357) (lf 8265096191712208519192)) (node (node (lf 990895282853224602) (lf 120957285662756) (lf 990895282853224602) (lf 990895282853224602)) (lf 96718788228421268019740704) (lf 70926620958785) (lf 9150620983040286703660)) (node (node (lf 57727649128487) (lf 87966299504672) (lf 57727649128487) (lf 57727649128487)) (lf 6241869907) (lf 3293511) (lf 1080990369439334496)) (node (node (lf 1564847) (lf 6980091974) (lf 1564847) (lf 1564847)) (lf 16443547813) (lf 131951597060120) (lf 7382827059))))))
set_option maxRecDepth 524288 in
private def p16277 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2bae0f5802b00e52ba60db806495cf05141f54ae586b62b723a2c35b08061d12571c27d032d2b86257829686970d2c1ab4adf87b20e7a56ec403065d2b6e244823c95b3113c264844095af10fc22184c908ad2b560e8843e95a70ff45524ad183a206aa555caab00c92b3e012808b159b07740374ac783ae2b1a565c4c9087516b60c18a648a3300bc1fe832a8963146428b84ad09d90b9e17384b109d909162d68244959307dc26d4ac7805e0ff409f848302ce058c13b8238958b0df41c54a35816a28d2561c2e3153d2b062d2857c89070fec22184830655052e210814b083914962bb8524957f0d2c04b4abd897210d255dc3f1083d121e1928487080129261f68351065528ae25c84308ba70d6c29285770661023e04785d28cfb00f402a45d3839e1a2a2b4c2fb0ad215ba2e8c4310a430cdc1c643f987f20ffc23644598a4211622e7c4030665173622685a70afd172e00f80628b9306fc53545c786b60cc22e2c191032a098a203c491080d170e1bc867c88131244204440b8922102a272c48f09c90cbe18d832e86670c6c19945af882a1d5a060c05f018108ce110823286630c6c198406380ba018a033c05d00cd01a602e80688a37172c28d45658b9e15922a3c5cf0a8d15362e1854c8b53174c2e2459f8ba617422cac5d30b5115a62e985688b0f17242d745858b9216522bdc5c90af5158e2e685628023173400845838b9a167a22cc5c708b10cee2c3833a8acb161419d45638b060cea122c5650489146e2b182448023146c008436180520c9a1a6c34d06c105e624b81788823125c208468189262922253c493094d13be2498680833f125c0cf44e9892a13a2276c49509dd129624984a48943124c250422f892a13b204bc22f012d08e61148238881b125c20645bf892e28aa207c497081d104e24b841286bf12641af436589320d9226dc1d709b516962df85a48397072c26d4ab9805e0d541ff832a8b83127432643e787ce00722d3c5a70b812ade19a8326956b072c0fb84da956712bc0d7403d807600f207ac08b01e900f601e826294a7023c52940f581ea15ae012806c8a5715ac29545378a6e15ac2c98340956303ac0644aaf89820e32532c03314c905a60198a9a82c305a400a8160955b043c131453d8b9e14f22a0c541023d2aae293852f8b9e14ba554c15b03312a9e05780b70bfd249e17b8926954b00bc1934a2f845628ba551c4c1086114ee00f853a83ff07fc131429784560b9414b4aa185e218aa54fc22b052d2a761788208953702bc0214a9983aa1a2a54bc1d5152b04fc0d74a9390ca039449b45c58b8a11622dac0ff00d9012e2da85cf0b150126025800100912a4612c8310951f04fc0b24a8d8b2615162b5854486c712641b14a8b85e20472544c18d00892a1e0a281b094f300ac53c4a8583aa136a541c0e700d92a0613f831087730ee41c64a7f8026033253ac02b027e29d253ec1bd037622aa53dc56b0a6d29e60ea80728a8716fc2a145998b9e166253bc3d5068d29d60ea815e94e7038c1c64a718b1629be1e9834694db020407a806c94d7007c0324a69868e082c533c5570b2114ee031852d0a5e17342e7853b0a4e0304005804494cb007c0224a63851e032a523c185148d29860e98a5f827e058a2cec5bb0b392896117822d0039283e5198430931f0f241ea898e91730f2445c45578b4e155a1e5c3cb141e0ef41e48a24941f0f2c50783b5142d0f2e1df83d30796281a52ec10b021a098a203c16d080d16ee2d385ba86c302941b04561892a0b9c2b044eb892a13aa13cc22904f208e252dc0650a530cfc251c5370ad6164a145c5c90a51088e2e785b4817f088c05f828a850b124c14284a28baf15dc2d9436386920d8a2aec5cb0ab9159e2eb85668a73124c142853894b3124c2514a57892614e2234c46909a908c61108230946f125425684e88903120426a423d845208f22bac22904ea08e2290c5210ae916b62e185ac8d7b124c23f827b094510461f284108ab7174c2ad4561896213aa291c5230ac209120bcc179082514e623c84a28477122411d451f8a3e14e211bc229046d08ee114823a8513088c14444db827e06aa05dc09b0175135e26d845d09ad1ae6249847b0d01136624084d90d6f119c20046838926295a2b6c48309b10bfe16882ff048a28dc2b643e989261a0a0bbc49702ee0fa420743198d7a1ae41b486b6817b11742348356816f02f412680b6862b0c64124831494af0a1423e84a494ab1cec3c684f50f1d294e07a8a51805a01b22d8c2830339147628e85b0949f09f40ce8a4d84ae0c4a253c281094d292e01683268aa309142a885cb0ac51a1e24986868d1700b40374687850a129a0efc1df00dd17662ec85538b86154a0cfc175082506660cc824b033d1a0614284a48cff19fc340868706ce1a2a341c287094919fe33e868306d219fa33ec36d06e619f2524c47b0941291e01181b700ca081c29785cf0aa92916299859b8b7e166a521c021031201122a5c5a70a9528c60118a3100cb01740324a41830628fe0198044947b016402b8a3b8506065a51cc27f062d15de2e68576946f175c2b04a358166098a519c5bb0b4e14d2518c1530a6215262e4854884870fc421742418482090c17d4a2f85ce12c414b4a2d84fe04a405c478b8f16105c3694a2b82ea103a203c3e3080d) (q (ReplayFast.packedGroup 6 0x63451f44a38682128c574401380262a0a5f5c4b5059103262ce84348027004c08480e701912fa61e48bd116392f9e3b58b170b8d2f96025833c97c706f4260843497c3100c20f4bdf898203741c64ab182122ac25d7c58d0ed502d601380b5175d2f76025843497b70bcc4c64aad8a7a2ab22b2c4250ac92f660048b8887d706f45ac414182820faa5e8c05f17a12f5e0de8bd5898210c6212843094bf00ac0ea8a5e972706f426085d181c617422d4c1bd1725101e2d485ab080d2f4e1a081690b192f461c18b528127024c00e4833804a01fc4194bcf83b2248a0c9c34114ce081a0c7c193031e098a5e6c35b17812a760de8a9c818b00740d8807d0147028c0624a8b820e2a2a5e5c643009e1a12545c0d515152a8e0de8aa297930d3400e438b8706035c1c54bc3827e2f0a5e3c05f07062c845a98588978b024c0674bc3851e074c0d44bc1820e0e141d64a7f83b20a3c0768a7f00e52efe270873e976b017c5da42cb851e0b2a062c2e5018a044a5dec90311f624045728906977700e40138a249773037c0728982859b0c1c16641fb811207ec086807c976f078c5bd4bb5870a158a5d9c38306fa258a5d8c1f70359167e0fb8b608a9f167c2a74baf832601525d6c40306652b0e0d78ac303550ade0b382b708852eae2c58344971f14a40314237891208da10dc499014e098a0cdc21b043a09f40cd4b87971e16225aac09d017129760428a5c941f071c50742e1946e0b82588c1c5162119de0df8676851b076c1464a8381022a0a54fc1d316a90ade15b8a9e880f105c2034657857e2e1a32ac02d06490d8e0508362869b12641a6428588f60a12318c6550c6213f432b4b3f81d60e7a2dfc4d3174d031e1478b3f018d0f961f285be975300b40394ba781e20e82146c28d03592e960f6806e97470f041ad83ac97432c842518234973f100c3254b9d86fa0e320f5c1eb08852e6e0c68007001e01125ccc02103062d9a5cbc47d09412e56006815297270fb45794b91838a2c325c7c31b17112e3601985c697170f1419f434986920d7a5c4c37d0ac515860db806885c308bc2b082e1059509e624582788acf159c2ac447588ea08c25c3c275090a08da5c2c47909412e0e174822e970311ec1f4447f899a0e7a13dc47f04f612925bfc48b0ae92df6265844096f7134c220427f84fe02e211ac0e100cd057e01382350326057a5bcc1d90dbd2dde07c8b6e96eb06ec072806695d3008c5744a6381e2298a5b9c1b516b12dbe0158b6e96e300ac0f3806e96df079c0394b6780662d9c1a04b6d83ee01f25b5c2e1045d2bc60108af08b9b1734199452587ca1032023c525008d2da60d4801b01992d9e58c804494cb0d0458c8a64947f00cc51f85250b9d297601c81950322297403e4b6581de15aa522ca4500cd2d8e0f48b54868b0edc1a2432980520ca2507c4c1084a283a204c3e308112d8614781ac96bf075c54a4b5d810607dc037801503552d6e0f6807096b30bc41054b55827e0a3c0d7433380660cca5a7c1bf00c9025604a834e934b0f5405789a5068d29b65a78066938700b419549a98b1e0cfa4d2cb19009126761098314910f00a4195483383aa01ba375c1c100d11b86175822e8dbf03e403946dd87f200bc19546db96aa224236cc6d90dd61b7414d86e08db31b6436f82a30db51b6614f82ab0db1154e2a985728e9f00b4536409f813e026c00e4749830a1b3a3a1c53700cd0296052801c8cf704fc01381648cef071c0e2899c8ceb19d44e181c1134919d60dd81b713510dbe33a836f0cee0db433d436f86e20dbc3a746758e8619d41bc87488ed70ef41a24763804e0144547475f831a0614419475b837e06e40de88868413082433fc5571625170e33f85c30eb60dbc1b587628eb71d7c1ba876a8b870ddc2e183710eb52d5e35f875308361d5a5aac35b11292d4e212856296a306fc2184b4f948a0e2a5a6c37d0ac92d2e1e4833e9693034c0df8066968f015c02c817114752d16141819a941f283c0344b4383ba06ba5a0c0cd167f006c0d74b3d80ae016404e85c496771ae434183288a2b145c28a847909dd2c4601183f116212a7e24284af153e092417184db046d13ae16982fa895b12b427543b986fa0ee255bc02f156d2ce601181c500c928c61f88a30963f0c6c58f4b3788062cca59ac03316632cc42e74b33883e14742bf4b31962e0d02597c0e1162a2c820efc02b03bd2cb6075839c96572ca42518b209653007c070806282d30a2c0b440438a5e010c2c5833e964f0d54592c35308d9010e019852d0a6215dc145833106de010a591c30f043d2c861e8833e963f173c212833a963b162419e4b1b80422bc41a08b198a56164a55bc3fd156d2c5e2bd858c962b128c0314b138b220d02588c42f14660192587c01f161b0d04251806496170e0c2b24b09866a292a19dc57b06752bf60128afc80db03bc0364b0783ca01ba582cb03052a12ca57dc02d15f52c0e1fb83fb08d92c061b38330839f03bc0e74afb81062bea0e7c1cf00e52bfe1ad874695fb023457dc1cf00dd2be6053836495ef034c1c28107075a16842d1853d0af60304005833083ff07f40ff411b86d6046a562c3bb1589174e0b480330ba52ab60838385018104460888aac95eb00640b24af3884a10ba578c189147d2bbe01681dd00e52bb6012808b00d9) (ReplayFast.packedGroup 6 0x21c408448d804612340f18023010e0d042c5852f00c6034c2cf880e891b021c5fc8bfa88c7021c400808710460ebe0118b9086770d6c5c684e10afa16941d542ff810e206a138c02104e10a360198b1e84e3062451f421786360df40cac33b171905ee25c8bf28223100c0c483f116660cca023c0330312011c2e7410b89820e4204ec0f11585021e55a809d0f8202740438afb02f6118c043809d0072042c0bd81110faa1fa43f383bd0ed6162c2c4852f0446160c0fb807d020a04243e18385051a0ebc3ef84e10fda29c43f581c507e22bca088c087013a00e4085817b032a1f643fb840303ee01f40848111038a07043fc87e1060e29c45f887fb02fa29bc24e85910a3a1082088c7c5042e0d0c53783b30ff60c3c28b844f02221fe210bc4030f260454249848d092e08042c585890a5e15dc14685cf0fc200dc01a8307039a1b9437f86d704e2127417f4195810e02740bd86f5010e027401c810b02f60d6c1de81f700fa041408487c7070a085a0bdc49709321f943f8817b0fdd042e57d809d02160654231c7a90f4a1bd43d541958216027423187d50f921f9c0118b8b032a162c3e1852f00ca06cc0e0859f0fbd118e04e84630fb2118c085809d04b6098401c80870af607dc03e811306f606cc0e08b610fc115ee3fb809c88c7042c04e84630dea1f6a231c10b010e00e404e825b04c207dc03e81130dea00e404381f700fa042c04e87d108c60f1c0e8828f01861f8c06f81c10c05118e0118b910ff9042e04e810b15f61e9a085c09d0fde02743f2809d0fe2100c04e87cf010e00e412d8261092e07dc03e811302160f1c0e8828f01862ff448d80df0d29042e3f887d708c6116c24b849908021fcc1f8835b0edd027601c857b021602742e2cafb10d9042e085809d120e02744a68023013a24fc47a8b8b0b1614bc03280630366070406989250b3e238204ec09d0b7b00e42bdc02914490ec627083bf06b60ec21e3c1d117610a3606c81fa84370a445814217875a16944d441fb80461baa0cacbef171505ee201835b0c81054e2c78344813b042c04e4111880610941f8842f0b6616dc2dd85770b0e164456e841d06da0cf2085c087005200e40fd81f700fa2974085810900aa28d40a1801d02f6025c235840c813b2bec04e40a78826192a04ec15310c6054c053887b036622c40fb8087007222bc03e8105005221f404e81950322085c088838510e5054e14688fb051a13b414680a70366054c01c8087137225ac01481f700fa027410d89b7032a064448d83c1022203044aa428d814e06cc011828d125200e404381f700fa300c00a8143013a0654088834104fe2c52146c3c7014e0a340fb8087007201f420181b3068216442c4851d0aee052c56e80290b7a02742e2805306e217f2146c3c7014e07040a9891b03ee00a410dc087007201f420181b3013a17140ca8191022215ec4c4898514e20a341ad898d0d0e086c24e87748af724e41e0835b15ee23621e3c0a70382008c0d983c713e207dc4c089e316c215ea1e3c0a702a6021c01c81b303820f1c0fb807d004600a404e8195032204442bd8997132625ec5d883bd06b629c414682e707c2266c10d876c8af72a6c03180d311b90f1e043891b130e28640fb8b6114e225945088a1d06b60f1c57b40a78af6218c053857b10f721a443cc6f510cd15ee05388790af6240a43cc7bd014d1bd62a48ae4814f24a40a9893b03ee029a2e2c19f082601541258b54814f00a42018087007201f449e893903a22ec4568835b013a0b940bb86f5014e171210bc35b17462b0456e415382a6085c437c8fd09db0d042c485771779085e0d98087084a00e40e281c310d20fc443281f700fa218c18d8403042e21ec5b084ec842f00a404e817d083e14742c88a76813b015404e82168b7b00a459e82e50359054e0a9890311fa15ec4448879111a2e2c2c485858aee2b922bdc37b11f515262bd8bae86f72c340008b3082a7109401c808706f605f40ca81910b0a0fc421785b30b6e16f42bb85490b0e29ec0fb807d0222054c5f0886282a7008c034815304fe00342e7458592761ef4434437b86f60fc42c287bf95e616ec589458587e2109421785b30aee24e4572892886f700a4043803900aa02ac49d87bd110222a446083d50ed60d6c2c5858d04461614579837b07da0d4444347bd80462c32050c0a106c9012e0258af289db21fc43784ed0ed5168e20f853d8b0e1632060c35b020e2f041c280d50b42168c29e857b16d20302131c7bf0f7a098a568c1f715a1302e270877a97e307dc5f844ef821213ba234c46108d1302606988de980f08ec163421f83c6087a602c5a7089529c60f1844f14e1300e0fb81aa843f113c10f4bfd97fa1f5a13fc8e901a6235a04ec09d04fd2fe65fc881098031d5c3aa84190d7d2ffe47980df12452ff60e0891a96d3002c2e34ac3851e2da2559cab3158512f625e83b88edb13843b64bfb80c62a6e297858b14ed14ae2958a9a97eb134c221430997ea012c537421f8612087a5fcc0df102d2fde2bb852c976b018c06988171786203a538c309043914562978a7089df03a409c44ed976a1622258c4b10a2a13bc22e84ec97eb12ec2184bf3884a10b21c4c33707112fc60e682168a2f124c24a8516941f03945074bef81a62c525f6c3c11799046e1b3811a9507))) (q (q (ReplayFast.packedGroup 6 0x2722b2c31b0ac902fe2b380be8f330764517479784962932396c1db0885122e245823c8bab05f40558054818f03a408480c68aeb0a3c0ed8b408a0f0f040604497892e124c60044b98a0e02c2066c72d0199005e0fb8016879f088c2cc83cf09720e24515415f827e074c0af40938076024a15ec2bd0ae915760948a8088eb09f41088310857717542ae847484eb09d415d8310850b0a1421e4795826e143c4ce439f873e02f22b3c56704611e4e1348230848f0a04123443f87fa10fa3c8c17700391e2e12e819681bb0f3c5f28abc81930e0c06e81c301920e323c3c1e90879194e3c0878309fa1cd223fc3d908fd18c624e86310ca613d431645298a522ba23bac1bf16191dbe3408b9706550bfe20182ff1759114e0ed8b7a866f134c2668452857306cc5864277866e10b20a1c14303fa06aa015c1dd088600ac5758b5f027e297c15c82768edb0204104401781122ac4084801700f91d562128b108c8f074456c45fd837224222d5cab3088111160df844511e5165614885fc8b1f100c3234445888a06cc0dd88e7090b2d8c15b427782ce09dc2428238856f2d7c09f83fd005e0ada2b7c6ed15521afa1c8c2ab0721157e1ad83bd0759156e0ee86d68a3f0f2452d408d811a078204fc09f017112b60118aab15e1078634581e114a111160db88e284830ba425640b185022962054c26f0abe156c28f856f048202c2052c0a9014910ce51b844083bf020c0ef41eb95d60ff428c839903d50eae1a8843286770d6c19b83bd067616941d584450ed62c5c197433b8b1e1daa116c3bf0675085e212821684571ebc116822b03ee06c21fac01f15050f8e1f185ab0b2a0fd2312c0f314a1187e30f829b0c490eee4bb83bb12e9064612b8191062d119612b819686af11941ab475385be0b7439942d7900a225c0c48884817f0b5c05f4733807201f2396c01b03610eee1dd83b712e516be2d787528e4f0ef44c745119236037446c44958926125428845af8b5e1d52067c0cf01f51b3e367878b0f1100fe0a1803f018907e601f81f900f9154601f807c82e705cc2a8470b893a1e3a1dcc4b907711b76250868108f210ea36bc02500fe01ba2a8c16f003905561fc86dd08da122c0b341518aa207ca002c155000a05422d0c5a113461b5c41845a18b42275c0c1884c8b4306140c4883889d70f04005c385020e2f3427585a100162ab2384c97b07e225a235bc45d0d6d094e2cc822304a50d9e399872706ce1cb2367c7090d9e10543684709883610643c3470796a62c72180c0e714f10bf60ec80fe8097012c1a1423f860208fc17e42a585620a9438346ff852a06c22a7c4f90da50aa614e82ad05521c2a295c54f14aa14ac39f456b80fe15aa375c021148119de33b86e583061b5e0c689028cef20f40c2882a8a9f13742a7423384de08ca063c1db018d063e23b818e8a77017c29d467586362d4a1a5c13f004e00e41fe85190906007456b834a8a7b06141a083f10a7a2f82317c18d1349188623584008c3710945a8460388d6117c1ab45fd83a62a522e9c3710cf1173607281fa8b3f036c46b444d8806109422645818cee19d22bfc3770cf1153e52a854f0a5713e4295454f89e61cf2295c4fd0f2114860ec8ba889d7171c5608ba288fb01fc5b2446f89922b7a0a9c59b02a5118e0738aec88670fb44e1440783da1b7a131c3d11642162c2cc8223172509560768b6e84a714842194233822e13aa0c7c2690465058e24883e3080d016e0138af500b500f6013816304ee063c01e809284a3036c031424788fa2962104c0f316b506be104824704a206bc58742518b7a09440d787bd0f2d09461158b5e848f14ac3cd420984a60944123825504c501d61298251048e095410482630b7a118c03a81bf0682162c2978a6b0f2901d603a879a841311bc3d9846304121eb20d7c1b3035d11be0ed81af845a08ac0d740758a9e076403a41a98c361884151862e80eb11bc116822b0d1601d40d4454f88c61eb4237822b152e082401c87d308c61e640c1802116ce1f72104c22d045606c40d781b303e20bc4104452b845a08ac5a144ab85560a7c384446f805a28920f0c1e101fd118e3d687af08de1ed4231857b0f3511be57d87ae88c7021c3ca407383da01ca0e2c1c5167228cc579400f83120122004c009001e2d4a085c0e30215027602380871032118c0238863165624ac1ea833f161e162c0e3852f1232172c04e827e88c7011c494414d829a0524579409d83ee073404e441d81be2a6c033437b833e14940bb816285ff30142bf428d969a2eaa023cafb06f621941bd804705fd060619a8324808f007c019837b008e021c1008463030224ec5d6852b0b0106061c3805d130e100c5d685790afe088c2d3851d156e2624212828d0b9a112c16c84ab0b3e0fb45f9841d083e10bc23784f30302071c261854f03e5167e19a8aa488c70dec475893b126e2eb45fb8b2886f7021c1bd8801166a21a21bdc047010e118c2bd8ab70682162c2c885890a5e169c2bb88211046100c1bd85cf084a11340e3800103e22ed22bdc01f17a5118e0438811166a23c2023c04711fa021c4098861003e2f4c471404788c6011c28b827111e115262a48b8c8087010c032451780422f4a023c8eb08c6008405780470042174c508446388c61236043880088c70bfc231848d0933) (ReplayFast.packedGroup 6 0x2c842c8851d0b1616641e8838b06a2270c1f685ab166a1eb45f045ab920e0eec41242718baa09c4488855f8dea2452138c27101160d042c885890aae15dc2c185ab11a21a2c0c281b3040e236c0f8837d15ca157a2d5c3410b22155c2c585470446022c18d82fb159e1a2c31285ab084a100c22a89050c9606140cf860c8b5706cc4a989070b5224922afc225129a04142af42718ba216ac2ed8953104609c448245d58baa2b3c18d894f11ba2fa44a845d5922617542edc31b0bb62e644688be9120d176e4078be9104917562e889051732208a2e8c02d01022b322dac4c10d3d16ae47b8b1b102915d6012807f174a16d2248cacd128909de0c28b7904ee248a114c1dd045216aa1aecb37175909de13b8b7286630f440f3426b80f22a12118c3f1030a2d6420f80050846082c1038491080a0884238826b04620b442ac8523006a0d741984565830a2dca28bcb8706890f3e1118abd14920f3a1c4c4c107122a8a13bca6714ed079e13b810b8756042a0b1c4750086079c28b83d10aca21b41a1858902c623020ffc027027e057e0af8bc3012607fa2b2c47503ce15944648047118e0d2c40545658086145c23a81e700662c842c485770b8e219a28bc4751176079e18d804312860f4428b856512a22f1c1a1858902c6077c4888263123e079c12a86d7105115960ef8429063601042b28425178e15d41468455066a179a2bac1df1222098c48f825511b5159659085890aee2e344a645178a2e00ac41988568a2f010455b894e84f3298413c8a8e8933021c4274277898209dc3e34475802221a21c0c1db17e90c260788574829b0f141a18a8d15150046008838112a2010c481814d07aa0d0c2c5822306110fce0d986df0bf90c26184804712250c26214820103722bcc1f689c308aa01fc2b583950c91053602189511206145c0a68047102905361ea83430b22155c2c5822303722bcc1f689c306aa0f540168b79102e08f440f834905e20c241f5835b104e053438687130a1e1c521c0c6eb129d0bd624c891705ea242219cc4f50ca1070e3a9847480231c24008886882c70df40048be68023070c02181630022240c19c838115fa29fc48485fd06650e061e8820104c60d0c2c58a7f00fe247c22a89eb06fa176c2b2433986720c6c57e895b178e277219cc26306720dfe0ec86d686730c6c4ae8bc713d50cce26083d11642162c2cc82230ba1070e0b180110086240c2b580d1010e276c36b803900fe0f440128b210b22164c2ab8545179e047e1788b730baa047a0b1c011004a010c03f80870072275c34581d908aa279c178862b0ea62a0423a8054808b0f5402540118faa240c4108043063600cc59083bb0042162c2c4858d044615dc1458333008a1f5c00887a915f61f22008c59907a21ea44f581c30982038c3e3825306720e041bf83f30022058a3d4c7a90d16020c48947d795f6276a3eac9030086145c42647d383862f523e4c5fd17aa24223e3c4c114e51f0653f88f88e1321a4375c55b0086240c28b88208aa707b436b449985e2249a1ddcb2116321baa17dc05f1615010e474804311ca0eec47a88f1166200043e441f585f6154c0fa434b83ae0d2a1ddc3bb1102220c1a085890aee2b9443f40438086126234fc34107e22f722f8c05114bd0fe62ca83f88b731bb4035869e87772bec1dd45b7805a2de22d4c3f1030a1f021ddc8e90b5200b43e3831b077601b446788f511de017c1c283bd0e0d06860d08732877716a434581d914a203440d987c70fa616dc4ba8909098210c42dc859b07762e744bb45b78f8e16a434581d903aa1f4c016803f14a203440d9842911da115420985f117ae13042db85b90b0e166c384838d86fa0edc1c64709932625bc2018185157517c6384891f12f62bcc1be84030b6617c433a47d394a203444c8897d098226540a9c37d076e054c1c647d187e20322368c403030a1b423e3c5a9005a2b3447945a9808601fc40844c38996110a222c18914c907960f28b5c844f089c47a4043808623a42228033166223d2222c0471331060e1a98094808723944748b9911d2010c42f818311d21f1c47a88e316ee00cc02083411662162c11188f312f616a458441838f8e060c47288f30682162c29785c910bd060e474818311ca23a43e3831b0682162c2c4822311e6130c47688f517a22f5c22288ce89870c6c4b6897117a22f5c2618968888b09544734043803e111402147c9888a2c323e3c8e90306010455b88e2830700845b3818311c91f1658c83448f87039455747c1886a0014155820a80570ff40154227808e23a2112c0850e65004611282270021121e24383608f7b020431240c9898203223dac3dd0c911ece4f683b513dd168e1f885a306811ea63d488208f5b061440947ab90b2061441a415185b205423d4c1d9008207340e986e505ae1ea40d98b0f13a51ea60e681d30dca062447b45fd838617f23cdc0df038e019a261ca7f119d0aee15d84c28ad3289c4fd84031451159e1268a90895303b4039446584fa11d40ad8464890b093c12d831088ff274c4e2840313a90b3e09a8a3885130b3c2b4828881ff2dc407f419d849a09740ce428989520b3c14f8288855b03dc23f41918496064201fc1fd007d0a9615682a483d307a424242b783ae0ada25cc479097108a600a8acc807b08a401e409d822a)) (q (ReplayFast.packedGroup 6 0x14f43ce879f006900160c38004839f002c09c886a830f04e4005848c82fb04e40058087101905460c3849f0845052e1a085890aee16442d38403084a2cc456e844b074e0022002c1390182002c00288990f3a1e7c44d803587e20d042c8851d0b4e100c2128b3117c211342258037006a061c0a84005818204e4005800511961bd44614005818206141a083f103721a7c2c585910446151c2ab851d0b5210bc002820b0846109c2388267093a0aea09cc1391202030409c86f5120d04e6060844502fa008c0a58b2f00860e1c1d783c90a3e0cfc0d9858b0a5e018c12881eb01a2021c0448335101e18d408483db03f2113c1878b23168a04e20bec14b094605f448a414b8182052c0e784990dea021c42541cf8296128c487414b839e0304144814b008e021c412414b80460d04586858b038214bc03180d1036611bc1a085910a3a0acc24e814b08060c04269830705c20b3413d80890c610c06043883e8567021c42e86f510a90a260e780c10946008c1a08b0d0b1606cc0e0852f1212018c5bd84570512010c06989150dea0c244ac428981a211ba0e7c1cf01820ebc043885b0dea214a0e7c3af0946277c06083af09461bd44ec40c1839e002c4338549018109c61ed8648843b074410e40c18182073c0058087101508d62968234843b02241e38ad103ee006410e807d060e11040848ae0839f073c02180c10af6021c41041eb810e208a0e7c0c1039e15244a441cf839e021c42841cf97ce0d6c0188087066a022431981f715f201f20bec0d5122103060608912823f131428940c18182047a0b1c29f051105361ec84c90c7e0d241cd411f801621a2077c35b0c85035619d83c9067e162418d8bd917cd03062518902814f007c3ba408d80162182041c1bf0e85002e041808d005a073c005408d8106002c23e808d122a035440a408d8106002c0778a7901061d3c005847d01de2ea4528802d00c211d458480a7080e0fec11e808c814f0184041874f08ea002c23e8b0901de2ea40d98455014e1d7c06040a78106002c23e80610e9e11d458483ed01de2ea40d983410b16088c57980a701830cd42b740a7831a1eaa046c1b3005a101c5848335086e10e42b785b90e221d640c68185056620aa041c08300c202340b180a70bb50236009808c814f029c041c8330105029e053808306ba09c412a8ac710462cd44a940a7810620cc03080a702c60d042c585990086088c198808304e209540f540a781060c04138408395f6002c041811f0182156c03f802d002600fc2b48455014d030600580c106ba047c36b81b30026010c1a083f10b16088c579814c823f020c40e800b0106004c02185a11349030647f808395f6020c060835d001605f42318043164216442c985570a8a156c231804307a200b403f80390ad60344076803f124611542098b9f023e277a0bec08301820d74005817d00862c842c8858d0aae0a2c5788823102a00b4254818516e6205a041c0c1005a12440418b0712091246005835d0026010c590858b0b320f44016849100fe1b5c2b580d10aea0f74324843706560d443018ac5081a163c4e0457588aa1ed2248c813166a241a060c35d0016004c021849104622bec06044918016004c02183410b16088c1e8859903ce1f04005435d80c205f40b141df84461f4a0bec013001505361188914818329fc2da400b8182077c00540c1818205f40a68b1b11a105f600580c115fa203a0a6c00b011a018452984748017002c46980c195f6030400580ff922a035659a891281832bec06a800b011a20542b580f912120f54060891081ab02343a780428017002c1a085910aae03fc021808d01aa053411888d116ee23541f5818d1066203a0a6c8dd01ab002c1a085910aae03fc021808d01aa08c40be883316ee010c0a681eb902e2cd4492414d87d605340c6881e82fb05f40f588f9057b03e42b54231868216242bb85910a3a155c2c58547037208c20f5c3eb029a07860c2890082fb00b45bc817d07d6205c5cc88f882fb06343d640d580c211d45bb89210086018423a8ab90852080417883eb037a05f453c81d514ea115415e86e6802306341f5400b811a002c020801103d6253c0c68b0907da0d740f589528023002c07f8061002218bc021400b811a002c0f081eb11bd002e07f8043011a07845bb81eb124603541ea800b1295078607f820103c20184008802d104601fc01f895308aa104c5cf41e181fe0184008808d005a101c100855b03ba050c56b88130332209440b8411030a100c0da86b081ff1d3c046c2710922078407f808d121d03fe030849102c615d41a085890aee164428e85570b16151c0f0804304e203fc36b88ff036608c22bac1e1092209c42ba894483c3124413885d503c2243a2edc81d166a251a2eac0610922058c13880430c5e2072248c2710baa1244045868b03aa23fa248c4910baa09c42ed8afd121d176e57680f3123a022c34581b30682162c2c882230a8e155c2d4894289231754045802d04e212422eac08f04e2243c40e8b9905fa23fa0f0c08303c109c657d827081ff15ac03f80fe8b6b24242fe85b48b570f4402144898912270a1ddc08b153109c6138826b83aa09ac34542fd81022a62138c06104e2010c0b183bb0ad60bf436b43bb9642163414583bb11ee2bc440a43bb8b5623441dd880e8b57) (ReplayFast.packedGroup 6 0x83c27984a70f0104660e483c309e2046427083e1041904660e4824709e2086451b83e10786192408c81530f020e0410982150dfa1b340b086570e2e052424e890282c30ff428c8b7f02c1054e26784f1094104661e18649096a10a40d784f102320e0410982150dfa10fc36686570e2e05244d589bf055e054a08cc32d08d212d424986bd08f2295c25c846d0e2e0a1c39a84af0d121c7c14d897d023227a210cc1c9078613c41f084f1041a083c26e82b30502099c1d340b181620fec21d41c9839213841e18218846f0ff411b426d89e21b72106c4f10f0a2dac51b820c843313c410c826d146e19440998691040e0a76267839309421d9c1bb878e84db086427886dd07de194409b852a843313c410c82f904cd083e278820e839307440e4426789e21924109820f859a08361bd8652839313c413284410392133c25080890b8107261e1824709e210cc220811507b6080427884290dfa192456a8481095e1c7c0d6820f041a1cd413386cd053a09b435e81c884cb00045024247878613c40f18265048e13841f08218848f099427881e308660f0c18283e1048d0c1613284f103c610cc1ef83c30c92078c37e84f1050a0c1410783a705660ad40d643a78162295c1fd843c850b0f0c3c284f10e6a0b3413384f509a20d7429c86bd14b21b3438b828702921a244b889bf023304640a94265976e13c40f1843307860e9c1ed84d1060e04540f18299040213c421482670a721af452c82650391091e26984f107360acc12382cc843313c420e878505da28dc5c18653050a0862149c29312f90bd618a82f50e69109e05a8312821b02141178b83021a1cca189c753062510763c28b6b0e690fbe0e8843285f328dc3c242d58d76153c36a41c98e6a1bf43c287170d9a0b5417c81490ae615340e443a783c611021c0c267070213fc27d878e8703099c39f84f70e750a9e1cd812f07410a2614482a68547188c32782a30c390dee11784e90492117452c435d972e14621a5c33112550846324864d09ee1942104c21108c901c61048070867f11dc3c9433983d22b1a0aac02f02a90cc62cf8862865b117c23384d486031d042bf875685c30e5c1ef42d9808625fa06cc0d911ad0a9e39e869b054e1c6a16bc0b90b850ace3c082b30f050b46326865109e6193a166c7850f0613d439a42bb894a144a14fc62b0c460a7c32742b98c560ce432742b389e61e12152c2a50c550aa6549891a854b193427c86508543193c32684fd0c550a5e00d834e85270bcc39a428989561c6414d8720835306a430f829f05561862133c7850f0213e439a423184621b64152870f05421c72118c2ed05521b62114c2f1078a29a2103c4f107b507d6372860c83e7036c1c1853a83d7039448c41cf9656010a0e0c7c51485061e458849d116d05ce0e081b712110016002880a81cf05cc0cb407183ba08a4073807082bf008c47e414b81b2236207fc0a506c9030619a81990d7d00160028185100500f601483fd056e075c09f8b5f052600f2046c6771211009e046891a8017002c0138846811b0bd45ed897281070d6c395406580a20582013c00b106e0614417400b8dca274c0c489a0800b1b9416b40018182002c0138001014e03fc01340018002001455b802712a62cd44a74027804e000441288210296207a031c3fd030d00de0e381bf1211009e0008823000a2adc000c0870002073c0318429000a009c0058039027e019400e8043069a021422a8037011a2442032c13f0f621ebc01380df01a624240af88d280030d0400581cf037e162c2c4852f0aee01940008be71292173c4a64063810614dc00580630002244c59889148107073c041800a839f021c0f981cf08aa073c0f58005004e002c103808503ea253a103c04317fe2a7c60441f3839e07cc0f541f5801600145988b9f00020ae41bd41f383e6253a0e7c087039d07ce0058b310682000458a41eb810e073c4a9415183761072005c00b02a221a20e7c34b0009061e269878682fb1934027868c82f70d2428c4167866a024431b4151801621e4436414d897e0fbc216403d807a059a0a0cab9005e0cac0a08b24827312743bb40dd87062f7a06ac365027e0292060cab500090236321864b065a2f9a01bc17906f6103411281d308ce2a1c0848296800b001409c808c800b030458d80050272002c4334005800a04e400580d510d900d60ed8b60800b001406081390016203437a8808800b001404380350086030409c800b006e226c37a8894806f03041ea83470b2214742ab8139001606145b9803701ba22f444f840317c210841f6849d03b6130c45f40dd918a06145f083ed0702247a01bc0c107aa0d1c2c88557030a2dcc2c485830272002c37a8bed117a228c1848876806b04e400580850052219c09c80c100160ef41ad86f5117a053446684570ede1702002c1cf000a00d406083f1040200dc0be4035806a03041a085910a3a0fc40a880050272002c06e817b100903761f883410b16088c2c885570a8e06140dc823101ba16a42d182070416101416881f482f700d406083f10682164428e85570272002c22a889b030a06e411880dd08461a7c1058043119a126c25a82ed02c6021428982e70c4500de1a085910b4e162c1118403084a2cc40a58bf302f611342258037096e0b6427285d903e500d609c80c10016)))) (q (q (ReplayFast.packedGroup 6 0x2a449d802f066a206c0c686bf033a2cec1b28747015606fc0b340ab8eae1afc2b785af02ea16c42e940a98076002c060405b86920d7c0568886807701b4098803b15da118c04580f501e61a2c0ea891b009a02a44e180bd0ada016c103835b13e227b43d987d112bd02a648d83ed09b2016c103835b13da1ecc064895e80b7246c3bc84c1126d01361a4835f015a270a01dc929026201b402d803b009a02ac054888706b61dc406a88b1116e0f643b480ef0eee106c1bc86c900a61a12077c27b0d0619ea06ac88702ca24ea054c13100760134054892906b6052437b40a9826200ec0d980a9114a27b43d9837d03a6246c07280d4815304c4036805b0076013405580a9005203bc029827881df04c4036805b0076013405580a906b61dc401481d3123603bc09288b081df0d440d9816501dd049601c808500aa067c341812481df28241be83b501ca29b2054c0ef015224a206ac8a5148a1f0a054c041022a0d6c0ab86850eba09ec1ba87150ed20f6c286850501521cbc155877881570c841ff80d5064224a41ad812d01562f2a096c35b02ae1a143ae868106ea064206ac0d5025a05260df8864825b1bdc378836b0cd6013c30a40d581de05741f6812d0d02129418681d301a902a6342875d0e2a1cbc054833e81ab246c06a835b0d0a1d7438a872f06ea0aac3b485050ef104b60e9891b02ae035645289ed0f660df45f1859d0f85013601480d48077016c098804d0076082449d818b11f904963bb84150ee500ee014835f06ca0d34230824d04ba00ec3c884a5032e1b3c49d404d80b600a40368131064202b41af804d01df013c096404d826202b41af8209024a09ec23d84a5050210041268865125202b40a4815f127608340f780ef07da01345a783e70a6a025c2dd828f01d22fac21a420d8d661bdc0c28206824b04c40a483ed125202b41af8125031d0826028812c831f27c40abc35b0d0a1ddc1bb875c825b03bc4944125825a24fa056c4610c41016e0148131015a055c0c78329069209e402d827b0249063e098806d015a055c10480a107fe0fa4292818e841300a40e4415780520d840ad815701fe08240df86ec84132bfc452412596ae04920c7cc01024b2bfc4f840f9812e04242a840ad81f202b4235835f00da04c40928aff13ed03e6056860301f1059e1ad88a481f300a419240ad8052121a036c131015a01b419a865506921d1c10980b7041a19e2052c7530ab901b6056802d026202941a4807f14a21a2c0b3864307320e5407c806d0c92246c1d283a30c0e19443cc82eb054609d414f418b87e21d22052c02d138601fc528868b0c7606cc0b380f91236062c31582f105b20d6c0528642831708242b38a2d007201520b3c3dd0c920f041da8982815b059c09880ad10ca0d2449d892902cb00a41ad87470c860c8402887710d92106c20b8777065e1dcc13d857902ee14bc0b2815f169d02961af846108d6029420040ad815a21920accb3715c902b609880ad078223aa096caf30bae2b92056c20f00520c941958131015a1d84324804f0d120ddc1b587810ed211ec252824d06c902b61f0893b11d624a40df803900520c9419583ed06b604b40a38ab9042a029437b864302ba056c02787150d921a14110818f031605fc1bb80ad0f7215643bb85230a1a0bbc39740a581420d9412680a5094a056438083770cd50856378875d02b22f22096c1bf02be2d3c29a852d0b7615dc57985c7001a04b44dd421386b60b62107c13107ba24dc43281bf00ba0ed449f85ef084a2e2411a88ea82c7058c311420d815e206a103c35b1359072601c808500ad06461ec876882c30f6c1b74149837206fc4454137927200044ff413181ee24e2096c1bf030a28c2092c2ad03de1d6c37641198002271a07bc001125903761ee87270c9102fe06e8b01071d02c60ec86b280e7019449f84e1077e0832032c0b109e2019403980bf08721a2c5d4812d05c102fe016832b07260f6a039c06509e20f8403284f1016228dc03984e10ca204cc348829d07b501ce032800109e202c408c83db072614640b0406589e202c451b81190786083432484e100ca020407b802d0786134c0f680730dfa0b14142406587860834270864909e202c451b8119017e024403280f785ea0c54149897880cb13c426984d109420e0416282bf05861a8c38b86fd00ca03dc0a486cd04fa06440cb40f792e226fc070888e80cb0ff40328ad2817f0f0c10684e109c6137c2478649000213c40588a37023202fc04284f1170a03dc3c0838107ee293c3be86cd0836254207bc4f1170a1e041c0812502621e5c52786ad0d12103c366809904e61dfc20c816d08161ffc12240bf89e2134425082990f020e0416282bf056a049409886a30e2e1c7c356868904d211c405f40b1878603dc270820d0232000405884f107c213c410386dd026e08bc1738b6b04ae092421d81c9082208dc1fe812d0742065c14483211802278a07bc3c309e2054c07b83e0839313c4150837b057103de1e180b102a60004278826d026e08bc1738b6b049210ec1508237025a0a244f240b1878613c40e480f707c213c43c1820d041e13cc058878081ef018c1e184f102a603dc1368137045e0b9c5b58249087608ec16441c9878613c41ed815282c3273445684a3136504de295813705a1054e2788783041a) (q (ReplayFast.packedGroup 6 0xdf41da835b15ca15f42d283ad020a1ccc0bc86408013016c22a855b0012019405ec0011231019607280650179028601480a080cb0394433806501cb06ec3a1800101ca24aa004c91b0232016c22a800910ca06ec0af80690a5a15dc49c892912762b9449f40098a32002401e412392be05644b24121837603643a1411981a22bb4549410d8a5e07ea079c1bb037e248a05ac18502b101c629780c880cb21a437a886280c729f449181bf1139016e02d806d01e5016e0328085007202d402d807109e20d740868119054a018c189406580b6048c0388065010a00a4278800102320f4c4d780f50ede14a4090412380b601c42788123024a018c48d82f3010a00e4213862a824b016c091802900e213c43b780850072043410882d1054a134c3cb813515c60152091c07109e2046604283cb04e1016e02d802900e213c408c876f010a1934000849d1405046649e805b80b60eec079806d010a046425a8071005213c43b7810d05a104660798071005213c43b78085021a048c09081bf0232193a091c05b010a00e405a807109e20434014876f06260a92090c0010c9a127445440f3810a01c427880290ede03cc32641198c2a0b0c15240f3893a24ea05dc1bf0c29016e038805b011603d4278862509ae02ec07a83d30116189434581b309e2135c014833d0b160f3c000811881772434038808b0c4a246c25d8aed09e20bcc39e8129025e1a3c3c184a706f21e3202dc07101e602ec01484f10db6016c44b40bb824203cc05d812101e6000459c852f0b161dac4e34121921a03ce09080f30246049202dc76f00b604e2091c12101e601c400083d3068e22a42c8851d0245049600088888247061424e83f10845048603880f309da145457440f381e600a403884f10ede048c02781210b82240a090c07101e6048c02984f1024224ea091c0f3005201c4092812311f90496278876f065602b41af8125093a1a343b2836b0eed04960c78a10824700a4278876f064224ec24e83f10f1103ce0388029064a13c44948349127224fc08680f2824312740c2818b0d021b4a08cc64f09762782079c35b181502fe00089328163130418d838305f6158c2bc8597017d01c600180b1011601c2058c0b1015603ca05ec001115902c60148003085203cc0d780bd0242245c1ec84c9092a0e6c1a98acb06420ff458180b1073d02f607980030242046402e80bd0abe242a05ec9dd13ae02f44e44121800224b400083bd0a5203fe3db803d11f503ce49c800301e624a41ad894107b213241cd8acb06920c843a340b1810a072409480b081e700a406e80f3142a27bc5088403010a192a079c003125224fc01c80850052037449d835b08061dcc050c0a106ca05ec02a824d0f150376292840d0c060caa06ac40306b61dca064c0230ac102f619d8516817700044cf40b18072072402c8b47147a089412b81230961000e001808d921a01b6000890a80d70f640758109156204ec09e830d0175013607a8043005209da01dc8ab094626c2001c003007600160008930800700ec0988003000a01342db80f500862e2c2c9854500020f1403f856b0dae11f432481b3072a270c1f6804b13ca2a2c4b0404d800a00ec098804d008601ac000806d125501ae393804307ba0374000892b1716162c2cc85ed0bde0a3429080d100d60e3421586fc809b0014098803b000602340268aed08c6022c34583bd022a190c3248121025e04ac1ed86070c5617fc1d4826f0ca214043cc81630c9d01b65c5858b0446166400083c500da2462046c3bb07ba1c9c03f86488013116c1ab4003800a00ec0988003005a1d3c0218b8b0002162c2c882230a8e155c004884316f220ec0de8a9d0b5207c4542882c80130024010c6e5134900265c585910aae00045bb892f00222462003c0011255000e098803b000a000c0cc8001000e010c1e28b8b0b16166411180091086210441681e703720614058883a8013066402183c51716163414585910aae000437283eb0bbe177400489e100020df438389e4801329fc05e4007807600040988005000606643de8007076e0d142c585990446151c03689a7011a20ec4f181b9038200841f88b94800f0004420808103e9000e17e8043078a2e2c000858b0b121634111828b16120fb406480d5037a27844f189e506fa10940048003151220ea001c003000e0a3206ac001009610d44fe84c113c903265c5858d0516000412a8819017b00044978b9b000224cc4958be911ad01b65f183ab0711001601d80ab000a00ec098800100da010c1e280c080db00ec002813100862e2c2c5852f0f3606fc033800100da09fa002c131007600140558001017a0ef4060c52911f502f61de83430b1606fc2978067017a00040148935055a04fc1ec891901fe19243a6876901b2013c596868906420dc40778780817b0ef41a1858b037e14bc033852f000224ac1a58b7500db2a7c48c4005800a01b4400885f01222a9a036c03b000a02440df86150262029c1de8529102606fc1de83430b1614bc03381d317f1001601d813100da02f40cc8005066a1afa05ec0a7077a14a440940ab8002218a036c03b02620cd4017800100da201c454818d077a18dc35f874d0266067459d867906ca1d5c054c3710e8d01b600080a7103100163728004807724f4036803b05fa02a201dc1310076) (ReplayFast.packedGroup 6 0x26da045c00113790206000896a80eb0004445406d800226ea031c0011125013600088b0809700043d34045800203d440d40438002206a01fc001126d00ee00088ea806f0004432400580122392000c0bf00020012010cadb047a0d5444340058076008401b800507fa0362002c021007600dc01f80050ab600140048043008a012c1ea85291215012e002800900862244454889d114e06140724045800a0024021899f111205444d3403f83d2001401484070012010c184886304fe2fec01188fa807724c401b803b007e2ddc00280210012010c02583ed1216036c022404b807600fc0408004807f008401f890b0f7e06fc431403f804200dc002803b08aa051c004807500520fb444383410b16088c485813f01de012c031843108e600e4036864d007e031420981f10c96064c0b6804c80db04fc0148039003a221c1a9836115721d8c11c824d049e092c04b8413028201e437f404d882a03a2025c13f006e0014443835306c200a4530859503a601440cf80bb15ce1e940aa403b804200dc002803b0096272c501804d1361012e01080370076022c03680050052012a036c021006e00ec00283ed110e00a4045806d08aa0d042c58223086212d42b5839500060f4c0a9408b857a0012025c04b00db0fcc4cf81bd134d012e0028009008a010a01dc021009600ec4e5404b80da012c44483f11151012e00280090086012c444889103720112036c3af11f5012e0e288fa806f00044958001126600040368005010e002402180370116012c597802301fd022e002855b006d012e00280090b56010c4548891113a1e941a385910aae00f42b28888806f0014043806d0012010c025808b1742018c01b89ca8097001403f868b03aa021c004806d0052294403281b3008602ac02584551542248a055c0050012010c48483331395022e00280090086224444e8263115501b60008005010e0024021808b165e008c07f8005010e00140048043174201b40df8930814f035c1c58bc1020e046a045c00506fe218a040c1d50d1617c4525404b87a20d0c2c582230b3200040f3804b134e0fc44f14021810e0012008c08700110016002808a800f11540014005800e001405380ab000e000400280110e9e2c2416c83ed00422ddc04087bf01b706f448c4081800a001c0008a0513ca063433f83ea8043004400380010e9e008416c401180220bf4003800105b218bc000892e8023001405f84250852001c10084550002066437280db01020b6407b83410b1616441118557002204344d381b9048504360ec86b3037223ea07bc0070dca08040cc800508521154000890313f206e413186b303b2278a074c3e3081100160008819000a2adc0748007005a1b945668081134a010a074cab7000e02ac00088fb036e2c3a072c1b50451036e10086e503321832003c00700d903660eb8ad68153011c40c400781162bec0034031847a0d54244400f8eae02a433c4007806208ac00380ab01b2010c06d8ab7000223ec007892e81b7010c0008933013a24c206cc0db066a007c07b83bd00020f1c5688017002a0c9c1928353171e03643db821b1231036e55a800111f600041d78930806301b4018808a81830cd40b040a582120062045c001103100c60458030811f05140d5400f815e003a045cafb0182029406d808f156a022c46081111119022e1db83450116162c45081df1205023e44e88a7013a010c1a2858b04461f4c55a808e81b7030421280a5070e036c0fb81cd16c2039446088b90115039618d83b7051a022c02f887481b7030404e8043060e0a6421280a511521e843d1833507922d2c2c58223029a036c17d80bd10e1036e214831f063a17a42f285e308a2142427885eb047e12dc22c40c195f6030405280db066a011c1c381f715a208741e38177089e0b9c1e583db0ea21c14224874a81b7231c1e4808a81832bec43180a5803e00040528a0f0182278c3aa8ab5134d03060308001070e2d2c2c5852f0b9629ac0d981f716c20d2a052c1cf000202945a5858b0a5e07ac2e540a5800201845a5858b0a5e172c1988335070e001456980a4811f023c44440318b8a00c459588f4806300c42e240bd83ee07345b0401983ee2b4400c807c814b022408481f9060e03a4277813d168a087c1ed4031956a0994000808913660624052896103e6041401840a5800202240848031940207040188b6c801f0d0458c800e81172eb458b834280cb00e40e180a500a9016e0dd81bd1165002602d808b00120194055405b80b601b4045405b8116016c22a800903d2000405e83bd094626ba05ec0010181022e494800900ca2194486800900b6115c15680bd011624e205ec05b08aa07a4004408b80b6115c00484550996022c50489b5141a06140ac83ed0e59022e045805b08ae002422a84cb03b6110c1f680bd01b624fc49d840311fa0614064841f0b0e14c205ec96712ca25540c281228117002402d845701d20c2c22a84cb03b60b2a032c08b0c490026032800900d9028629284130f220cac12e8abe8013019405e80650012016c22b845507b2132459f80f50002048443140658012016c22b83d908aa132459f82b71236002402d845708aa24e407a886512520f642648b3f029624fc49d88fd15ca04342bc4009801201b4042803900b6115405089cf13a611fc4e289d513a2))) (q (q (ReplayFast.packedGroup 6 0x394079845302d903ce08281bf15e616cc2c183b1026d035e014832509e21dbc04384570eca021c278845715f21ddc1b5817c818f021c27884570012061c0c583d7018e1e0439d876515f20b3c3bb836b0d19034e01d803701a604aa053c029010e0d9405380d70b860e741cd8a2d099a134c51b833701db0e0400340d78ede13341cd40a786ca035c053808703ad029e043800907c213345d3807f01ba029c1d980ed025604c4083811d0a7e160c5f680ee81db021c00483e1099a2e9c095807f01a600da06ec08700c6046c00280d301b9029e0148325010e00241f084f10532221c04c850b014e000a04cc051010e002407980ed01321aac1bb86a6813309bc1698117046602640c8818f05b204342b8851b02d605fc20284110d8d03b6028804f01c603b45e540f380a2013c043800901e603dc07e865b040601e433740fd86e2045c35440f785b20d6c0a840f381c60dac1b4868d01db10dc22a40e381c603b41b583690cc6081433640ed81da0dc437982050d8903b632d82050ccd038e07180ed06ee1b0c10286ee81db1b2c10286f881c71974102866881af021c00483e1099a2e9c278836500520c9444380390742001c06880d700aa28b405c828703b6037407080e301da0da430582050c2503b630882050c11038e30782050c2d0386313862d06d218a206ec087023604cc00284eb0189035e35c805301ae18e432283770bf1035e06b863d06e217da06bc36b06d21802064cb550342027a063c06305ee05ea060c387001902c604e80f680cf06fc03340a9884a0bfa053c1db16f9023e047846c80cf019c519861a814b2c0c273811e80b7002409d400d801a00fa009c385032900360068afb002500d60e1804702cd004e0068013044e00d402d805f833e011c06d4035810e00d202dc01f165214c40b480ee806b02a409d4013802600dc043804300ba05240b08131042e03ba009c01303c60c1c044808703ee2b2400c814317e229c457c8b450d0e0302009c089014a073c0808087043a113c1e583db066a1a72006c03f011a004c006805b00be00d4076856a806b05240098035001a016c02f8141006e077c058405f801a016c1bf8149006a003402d803b02c2035c0a08037025606fc02f80fd10dd016e01d805b079a00d405b845507ba1a2202fc38300be2d243aa852d0cea039201ac08d001a00d40538553006d029e01d83cd001a016c05b81e907ba002c0cc865e806b052400681db03d2031c01480dd007601840bc80a7006a07c4523886e818f00ec03080b700b602440ac40a781c2029c064812f0242048c2c2852c814f03841ee80a701d213ac05540a7870601741e681b715d21bec2f0852d0a66160c2b185430b36111c0538a47026d003604680c7001a06bc01d83cd05e200dc071807f004a15ac345845500ca0f7439a40e3835e016c0b082f101c60f340de810b0a81031e00680c70ab600da063c03b016e016c19c800b03320cd432c403d826e04bc28380e4801b06bc0e2800d011a06bc07980670a6a16ec0f38148801b02340d781bb00c2040c0e2803d001a0f34178814901de00a40bc80dd08061a6435286a10d2a1e54302403d812202dc2f9803380b600ea006c1bb00ce14cc2cd852d0aee14d428e854b0aae064c0ba82d9007a02040868023030a173c2018add04160034210814f06d20db41c84013807e004c01987bd006d00ce01980130012010c0468149018e2a7c02e81610b9214b407781cd0ce9031e0a480b183aa05e2019c01300661db401b4033802607a40098009008600cc063812a8067057c12885310516074c437401383ea004c01f803305fa00da019c149011a06bc00480f3008629ac29a85bb03cd004e0fd803f029206bc0048037002607240218161084a03bc095803300be02c20fdc03f029201840e7815f0b0206bc03485350b7605845eb808c83eb07d40048ab683eb07d42e8803683eb21bc01f8009008606bc2e685310516074e04685ad01dd03f60e981df01fa115434b40d781ae04aa0f9c009103d042e2cc84c10216094a0f7c0e5030a03a20f5c5f50c520dac313415987ba17ec1e083cd02b1032609280c9031107560ea886e83cf2f5c0b040a78782029a032c2c100c9065618d819483bf2eec0ff41d98b9205820ebc009007507563aa816080b702bc02140018002016a0e7c0010551052e000814a80170004005415f8002057a013c001004d07360008bb2830f00040c341c9800214420e2c0011771070e0008a1e8383000450d41af8002246a0cfc0011169067600088b2832700044c5419180021f2a0c7c0010f99062e000887c83130004439417b800222da0bcc001127505de00087f482eb00043e7416d800228620b3c00113e505960008a1282c700045104161800224f20aec001141505660008a0682ab000445741538002285a0a8c0011309053600088448293000449f4145800225020a0c0010f7504fe0008a148277000442441398002283209ac001144504ce00089d0825f00044b2412d80022632095c00111b104a60008966824b00044aa41238002258a090c00112bd046e0008956823300044e9410d8002261a07fc001143903de00089f481eb00044f740ef800224a2074c0011359039600089f081b7000445240d9800227b2062c001138902fe00087e4817700044fb40ab8002) (ReplayFast.packedGroup 6 0x1400b4011802201aa026c055004500060008022808f0fd4011403f8072015a01ac03900b100ce0c68022803b0104019401380260072003c013000d00c6009805a805f004c07340038026000a013c013004d00b60098a3a8057004c04840258026115a011c013011900860098454803f004c18a40198026065a00ac199002705240988015070a004c0068087008603bc11686470289004e009813f02c2021c0218137156a03d408880aa802703bc00a803102c201740438043002610940a44015802a04aa00bc02f0301005600a80170212022457d8023010e010c0bd819f02aa138400c8020802f005408480890032021c021801f002a042404481f915f602f40d7802308a2005c0e781f7156a066c0d980690a66166c01f804c802f005c00ac1f715f602f40d780870086089c02f8015006a011c016809d038e12b40e5806c802b00ac01281f7040208ac0438ad1078e074400a82950906023c1a98180807f051409883b9007d01360b1815d097a0592011c0230019011e058803480632bec01b402380622bec323802280630224084830f001a03ac1ec813c805b05b404e81c08057030409c804701b1009605f804702ed008e01d8161013a0522007c00f06920c02010c19f01b60674054804c803b13c422b86b2803707cc043814c801700ac006801d15de0e640f2801b053200c42ad81dd0332002c19a86b50d5e0ac4360401d805a00140c0401b805a06bc0f686df00190026006801b004200240d7828f14c601ec066401b8036045403080d30039008600481af001a03c4068801d81de04ac27581308037010c00481af001a0af401b40098086006c043886f1066002400e803701be05840a480670976001a00ec33910dd006e006811500860014043801b0ad6009403f839900de019414c8147000a122c08a81a9007200740d18732803b028c0d2801c8037021c00d8037029204c406f802300d214b42bb80ef15ca05e200dc29902e606d40314009810e0232002c00d0052221c002801b0ede008428c824d010e002412c831708ae08bc1f080ec80430934043800904b20c5c014876f07da021c22b8009045e0f841c080bb01fe245c0a9808b016a04d200dc4f100520c940438021000e156c0048887000a1464126825d032e13241fd83a100a2129412c83ed003606bc18880fb021e024c5e28733034a013c077808d00e20bc40298055836a06ec03a40538dd21b8c1bb8664803713c40438021000e156c0048887000a1464126825d032e132413085bd0742014406883b30b7e076c06e8055035a06ac148801b16060d3c1ac80ef0b7e1464043888707da00240298071821a02040a8405382622bdc094812f016a0492028c2610b7a132412c824d0052156c03c807b0cfa027c11d809b0192069c22080cf0a1e0b1a010c4f100e100160438005004213c4029403d89920e6a010c0290ede021c002802106ca092400482d6800b021c00483e1000a221c0108249010e13c42668303007a0bac172808300a2001a02ac18b01b60554275818880a3092428c8437180d00f61b28005099a2e9c010830309e20af414c824904ae00a41928887010e002401c800701ba14641fd8197094a02e402a8099063203cc0f7835b02610016010824904ae00a41928887010e00240d7803d00ee0d9405380070a320fec0cb84a500a20bb40528095086e0b8c399804f01c6031c00240a58992096c2de888707f60e8412484a50a26029417481830e6601fc07d40518492221c03b803d010e001c1fd84a504b616f412b8519032e1324208805101860b7416d850309662c0c14b81b081870384061831880a300f403b80a70492221c043800707f6129412b8519032e143c18c8051018707bc06240a780ee00f40d788870492021c16f82eb05ca020c00380958a1208dc04a4083800613241fd82ba80ef021c00483e0804300a40438009014e00842788315004e115c3b7872907c2021c00484f1062a009c39d83730e6900f6043800909e20f82010c0a7035e00a444380870012020c01e811300e2035c28c84c900420e840618095088201dc03281a8812b10dc287823080e3021c029c39b0992001a01ec083014e0d9401e80d7035e021c062800905b20bc40148325110e146426483fb03de03a40da83a101a201c439980951502014c1f48318812b021c01c805502e22b8c0f54071810e031403f820b01b601c42aa403d86ca020c053888707da021c004803d012a031e0d7808705e2023201ec88707da021c004803d012b00140868151000e020628c8193016a020201ec1af00520c9444385bd010e002406380d70a321324292805101c21214540850d0622140c13e803d012a0d6c099813f0da202aa04ac7730806055c09f403d807a025458240e181c20d6c39740e1826e04fc201873880a314640148325010e143c28580e10e660144027831901e60d6c09981e1026d03ce398867106ee1c8a070c07901c1035e0438006818f021c00480d7018e0f0409b80f308f61294125841106ce100c09f40f38b86013c07040d795020c4414085c2818f1c94395836906d61cdc5c086728107029c0438009062a009c09680bb06ca0f840a983c10105029e05380c7010e00240a284cd174e044a063c2bd0052021c278876f018e035c079849d023103ce04384f108ae221c1f6849d0382)) (q (ReplayFast.packedGroup 4 0x6bc008816d02ce03540184011804606fc0dc804b07f201d2007c28302b600b401781fd01f1002e010800982f2002400580370292011c0774009804e0024018801b0072005c014802507b2004405080ef06b6003c320840302f1003e1a4803c8013114c00781150016002401580af008617fa007c13102f2004c020843b07ee007c007803b07b21a042068c00801f2b4c009843b009a0fdc00a8017005228941928353164e1ae400c8283001d006600c802f04ba05c40b786ff012d0136127825f0032125a020c0130876007c02081af00260c8401d802307b205141798179093a0a9c39d404180821a041ec803a8083004c21d401f82f2004c21d839b064214941a480ef0e8a0522009c013099205140398130802713240a28051003e0e4c26d800b004606bc0268041087200543728012808301041914051899209041cb8393035e0f840058519009a0144014801b00620cac27084390e0501465c2804d00460054372801305aa1b4c34981a3024e061c065814a803f13242638023035e0bcc004801709d2007c01c801b006201f40938bbe804f002401d401f803e009c0a88193177e04b2020c041066900ae020802a8087010405b40158082005201fc03f008500d601a8042809f02cc02140298052010a01cc0850085005e01c8042800b) (ReplayFast.packedGroup 3 0x340018001000a007400380490a4e14bc01b8023000200240ec4007800200cc0bc400584d6002400180010086008c00a86e500420074330400380061d3c0008023006e04c42e4852d0aee2e34077400380120582000c02900120084013800106560d24004800309e21dbc278801b0072005c01880050dc22e0c03e400589c21c2c3bd835b01c90006000802700120c8400286b7015a0d7c0108007001613c43b7400b89e2006c01884e909c21e3c3bd83690ecd000601380090036005c5128039008a0c941938035007e0d4c1b183e5009e002c00786ed0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16277 : (runProg 6 (evenMask 217) (s16277,get4 s16277 0) p16277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h56 h71 h74 h85 h98 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6714 u10 10) u74 74),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1201,(R (R (R Z7789 u99 99) u111 111) u119 119),Z1201,Z1201⟩,(R Z2589 u116 116),(R Z4748 u8 8)⟩,⟨⟨(R u71 Z381 71),(R Z6942 u116 116),(R u71 Z381 71),(R u71 Z381 71)⟩,(R u91 Z1427 91),(R u121 Z2977 121),Z5026⟩,⟨⟨(R Z722 u74 74),(R (R (R Z7210 u10 10) u74 74) u111 111),(R Z722 u74 74),(R Z722 u74 74)⟩,Z1632,Z3293,(R Z5503 u56 56)⟩,⟨⟨Z999,(R (R Z7457 u99 99) u116 116),Z999,Z999⟩,(R u37 Z2284 37),Z3651,(R Z5847 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z6760 u10 10) u74 74) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7816 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2672 u36 36) u56 56),(R Z4838 u8 8)⟩,⟨⟨(R u91 Z548 91),(R Z6988 u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1505,(R (R Z3099 u108 108) u116 116),Z5173⟩,⟨⟨Z807,(R (R (R Z7244 u10 10) u74 74) u116 116),Z807,Z807⟩,(R u98 Z1752 98),Z3339,(R Z5703 u56 56)⟩,⟨⟨(R u85 Z1069 85),(R Z7504 u104 104),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R Z2380 u102 102) u109 109),Z3752,(R Z6065 u99 99)⟩⟩,⟨⟨⟨Z141,(R Z6850 u99 99),Z141,Z141⟩,(R u27 Z1365 27),(R (R Z2803 u102 102) u117 117),(R Z4878 u8 8)⟩,⟨⟨Z640,(R (R Z7027 u111 111) u116 116),Z640,Z640⟩,Z1540,Z3178,(R Z5380 u36 36)⟩,⟨⟨(R u65 Z866 65),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z3470,(R (R Z5757 u36 36) u56 56)⟩,⟨⟨Z1112,(R (R Z7559 u111 111) u119 119),Z1112,Z1112⟩,(R u44 Z2442 44),Z3824,(R (R (R Z6228 u10 10) u74 74) u119 119)⟩⟩,⟨⟨⟨Z247,(R (R Z6903 u10 10) u74 74),Z247,Z247⟩,(R u91 Z1392 91),(R u121 Z2933 121),(R Z4948 u56 56)⟩,⟨⟨Z686,(R (R (R Z7186 u10 10) u74 74) u119 119),Z686,Z686⟩,(R u91 Z1586 91),Z3219,Z5452⟩,⟨⟨Z931,(R (R Z7368 u99 99) u119 119),Z931,Z931⟩,(R (R Z2219 u108 108) u111 111),Z3572,(R Z5798 u56 56)⟩,⟨⟨Z1135,(R Z7699 u99 99),Z1135,Z1135⟩,(R (R (R Z2486 u104 104) u108 108) u111 111),Z4343,(R Z6516 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z6726 u111 111),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7804 u104 104) u116 116),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2618,(R Z4790 u8 8)⟩,⟨⟨(R u71 Z387 71),(R Z6950 u99 99),(R u71 Z387 71),(R u71 Z387 71)⟩,(R Z1469 u21 21),(R u121 Z2981 121),(R Z5038 u56 56)⟩,⟨⟨(R u71 Z752 71),(R (R Z7227 u10 10) u74 74),(R u71 Z752 71),(R u71 Z752 71)⟩,Z1647,Z3304,(R Z5594 u56 56)⟩,⟨⟨Z1005,(R Z7465 u104 104),Z1005,Z1005⟩,(R Z2350 u38 38),Z3689,(R Z5857 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z6774 u111 111),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7840 u119 119),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2753,(R Z4851 u8 8)⟩,⟨⟨(R u91 Z558 91),(R (R Z7005 u99 99) u116 116),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1511,(R u57 Z3112 57),Z5282⟩,⟨⟨Z815,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z815,Z815⟩,(R u98 (R Z1762 u97 97) 98),Z3353,(R Z5721 u56 56)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z7519,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2401,Z3776,(R Z6084 u111 111)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z6861 u104 104) u119 119),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R u91 Z1379 91),Z2824,(R (R Z4885 u8 8) u56 56)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7032 u116 116) u119 119),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1549,Z3198,(R Z5393 u56 56)⟩,⟨⟨Z894,(R (R (R (R Z7283 u10 10) u74 74) u111 111) u116 116),Z894,Z894⟩,(R u121 Z2093 121),Z3491,(R Z5765 u36 36)⟩,⟨⟨(R Z1117 u21 21),(R (R Z7656 u99 99) u116 116),(R Z1117 u21 21),(R Z1117 u21 21)⟩,(R u44 Z2446 44),Z3854,(R Z6316 u99 99)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z6913 u10 10) u74 74) u116 116),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u27 Z1397 27),(R u121 Z2940 121),Z4958⟩,⟨⟨Z700,(R (R (R Z7193 u10 10) u74 74) u99 99),Z700,Z700⟩,(R u91 Z1597 91),(R (R Z3258 u111 111) u119 119),Z5461⟩,⟨⟨Z935,Z7400,Z935,Z935⟩,(R u44 Z2226 44),Z3591,(R Z5819 u56 56)⟩,⟨⟨Z1139,(R Z7721 u119 119),Z1139,Z1139⟩,(R u121 Z2529 121),(R (R Z4575 u36 36) u56 56),(R (R Z6588 u99 99) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6749 u10 10) u74 74),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1238,(R (R (R Z7808 u104 104) u111 111) u116 116),Z1238,Z1238⟩,(R (R Z2644 u99 99) u116 116),(R Z4804 u8 8)⟩,⟨⟨(R Z405 u104 104),(R Z6973 u99 99),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u85 Z1482 85),(R u57 (R u27 Z3014 27) 57),(R Z5053 u56 56)⟩,⟨⟨(R u71 Z764 71),(R (R (R Z7233 u10 10) u74 74) u111 111),(R u71 Z764 71),(R u71 Z764 71)⟩,Z1653,Z3311,(R (R Z5613 u36 36) u56 56)⟩,⟨⟨Z1021,(R Z7477 u119 119),Z1021,Z1021⟩,(R Z2355 u38 38),Z3694,(R Z5871 u56 56)⟩⟩,⟨⟨⟨Z88,Z6800,Z88,Z88⟩,(R Z1330 u10 10),(R (R Z2777 u38 38) u56 56),(R Z4858 u8 8)⟩,⟨⟨(R Z586 u10 10),(R (R Z7012 u104 104) u116 116),(R Z586 u10 10),(R Z586 u10 10)⟩,Z1518,(R u121 Z3144 121),Z5322⟩,⟨⟨Z820,(R (R (R Z7262 u10 10) u74 74) u99 99),Z820,Z820⟩,(R (R Z1787 u36 36) u39 39),Z3375,Z5729⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z7536 u99 99),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R Z2407 u39 39),Z3799,(R (R Z6188 u10 10) u74 74)⟩⟩,⟨⟨⟨Z186,(R (R Z6874 u111 111) u116 116),Z186,Z186⟩,(R u91 Z1383 91),(R (R (R Z2906 u104 104) u116 116) u119 119),(R (R Z4900 u8 8) u56 56)⟩,⟨⟨Z671,(R (R Z7174 u10 10) u74 74),Z671,Z671⟩,(R u27 Z1558 27),Z3202,(R Z5408 u56 56)⟩,⟨⟨Z905,(R (R (R (R Z7288 u10 10) u74 74) u116 116) u119 119),Z905,Z905⟩,Z2117,Z3539,(R Z5773 u36 36)⟩,⟨⟨(R u85 Z1125 85),(R (R Z7662 u104 104) u111 111),(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2450,Z3874,(R Z6336 u116 116)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z6923 u99 99),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u27 Z1401 27),(R u57 Z2950 57),Z5004⟩,⟨⟨Z707,(R (R (R Z7198 u10 10) u74 74) u116 116),Z707,Z707⟩,Z1620,Z3264,(R Z5477 u56 56)⟩,⟨⟨(R u91 Z967 91),(R Z7409 u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2233 44),Z3616,(R Z5824 u56 56)⟩,⟨⟨Z1148,(R (R (R Z7772 u99 99) u104 104) u116 116),Z1148,Z1148⟩,Z2554,(R Z4693 u56 56),(R (R Z6616 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1249,(R (R Z7812 u104 104) u116 116),Z1249,Z1249⟩,Z2656,(R Z4826 u8 8)⟩,⟨⟨(R u27 Z518 27),Z6979,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1500,(R u121 (R u91 Z3041 91) 121),Z5143⟩,⟨⟨Z789,(R (R (R Z7239 u10 10) u74 74) u99 99),Z789,Z789⟩,Z1658,Z3316,(R Z5648 u56 56)⟩,⟨⟨(R Z1038 u116 116),(R (R Z7484 u116 116) u119 119),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z2374,Z3743,Z5986⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1356 u74 74),Z2797,(R Z4868 u8 8)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z7022 u111 111),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1536,Z3172,Z5365⟩,⟨⟨Z824,(R (R (R (R Z7267 u10 10) u74 74) u104 104) u111 111),Z824,Z824⟩,(R u37 Z1886 37),Z3437,(R Z5743 u56 56)⟩,⟨⟨Z1108,(R (R Z7542 u104 104) u116 116),Z1108,Z1108⟩,Z2438,Z3814,(R (R (R Z6203 u10 10) u74 74) u104 104)⟩⟩,⟨⟨⟨Z190,(R (R Z6879 u116 116) u119 119),Z190,Z190⟩,(R u91 Z1388 91),(R u57 Z2929 57),(R Z4942 u36 36)⟩,⟨⟨Z679,(R (R (R Z7180 u10 10) u74 74) u104 104),Z679,Z679⟩,(R u27 Z1571 27),Z3209,Z5431⟩,⟨⟨Z916,(R Z7338 u111 111),Z916,Z916⟩,Z2170,Z3563,(R (R Z5784 u36 36) u56 56)⟩,⟨⟨(R u85 Z1129 85),(R Z7679 u111 111),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2477,Z3884,(R Z6384 u111 111)⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),Z6932,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,(R u91 Z1423 91),(R u121 Z2973 121),(R (R Z5017 u36 36) u56 56)⟩,⟨⟨Z717,(R (R Z7204 u10 10) u74 74),Z717,Z717⟩,Z1627,Z3271,Z5485⟩,⟨⟨(R u91 Z980 91),(R Z7432 u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2242 44),Z3644,(R Z5833 u56 56)⟩,⟨⟨(R u71 Z1180 71),(R (R Z7783 u99 99) u116 116),(R u71 Z1180 71),(R u71 Z1180 71)⟩,(R u98 Z2577 98),(R Z4743 u8 8),(R Z6680 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6717,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1206,(R (R Z7791 u99 99) u116 116),Z1206,Z1206⟩,Z2600,(R Z4753 u8 8)⟩,⟨⟨(R u71 Z382 71),(R Z6944 u119 119),(R u71 Z382 71),(R u71 Z382 71)⟩,(R u91 Z1428 91),(R u121 Z2978 121),Z5029⟩,⟨⟨(R Z723 u74 74),(R (R (R Z7211 u10 10) u74 74) u116 116),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1636,Z3300,(R Z5505 u56 56)⟩,⟨⟨Z1001,(R Z7462 u104 104),Z1001,Z1001⟩,(R u37 Z2285 37),Z3661,(R Z5848 u56 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6761 u10 10) u74 74),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7817 u104 104) u119 119),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2673 u36 36) u56 56),(R (R Z4845 u8 8) u56 56)⟩,⟨⟨(R u91 Z550 91),(R Z6990 u119 119),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1507,(R Z3100 u116 116),(R Z5174 u56 56)⟩,⟨⟨Z810,(R (R Z7245 u10 10) u74 74),Z810,Z810⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),Z3341,Z5717⟩,⟨⟨(R u85 Z1070 85),Z7506,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2388,Z3753,(R Z6067 u99 99)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z6852 u99 99) u116 116),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u27 Z1372 27),(R (R Z2804 u102 102) u117 117),(R (R Z4879 u8 8) u56 56)⟩,⟨⟨Z647,(R Z7028 u111 111),Z647,Z647⟩,Z1541,Z3181,Z5382⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z7279 u10 10) u74 74) u116 116),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),Z3472,(R Z5761 u36 36)⟩,⟨⟨Z1113,Z7640,Z1113,Z1113⟩,Z2443,Z3830,(R Z6260 u99 99)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z6908 u10 10) u74 74) u99 99),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1393 91),(R u121 Z2936 121),Z4949⟩,⟨⟨Z687,(R (R Z7188 u10 10) u74 74),Z687,Z687⟩,(R u91 Z1590 91),Z3221,Z5455⟩,⟨⟨Z932,(R (R Z7372 u104 104) u111 111),Z932,Z932⟩,(R (R Z2220 u99 99) u108 108),Z3575,Z5799⟩,⟨⟨Z1136,(R (R Z7701 u99 99) u116 116),Z1136,Z1136⟩,(R u57 Z2490 57),(R Z4515 u36 36),(R Z6520 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6727 u116 116),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7805 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2619,(R Z4791 u8 8)⟩,⟨⟨Z390,(R Z6951 u104 104),Z390,Z390⟩,Z1470,(R u121 Z2982 121),Z5039⟩,⟨⟨(R u71 Z755 71),(R (R (R Z7229 u10 10) u74 74) u99 99),(R u71 Z755 71),(R u71 Z755 71)⟩,Z1648,Z3307,Z5596⟩,⟨⟨Z1007,(R (R Z7466 u104 104) u119 119),Z1007,Z1007⟩,(R Z2351 u38 38),Z3690,(R Z5863 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6795,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 (R u91 Z1293 91) 121),Z2762,(R (R Z4855 u8 8) u56 56)⟩,⟨⟨Z565,(R Z7006 u99 99),Z565,Z565⟩,Z1513,(R u57 Z3117 57),Z5289⟩,⟨⟨Z816,(R (R (R Z7259 u10 10) u74 74) u99 99),Z816,Z816⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z3359,Z5725⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z7520 u119 119),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R Z2403 u39 39),Z3786,(R Z6088 u116 116)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z6869 u111 111),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u91 Z1380 91),(R (R Z2827 u39 39) u56 56),(R (R Z4894 u8 8) u56 56)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z7034 u119 119),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1550,Z3199,Z5394⟩,⟨⟨Z896,(R (R (R Z7284 u10 10) u74 74) u111 111),Z896,Z896⟩,(R u121 Z2100 121),Z3495,(R Z5769 u36 36)⟩,⟨⟨(R u85 Z1122 85),(R Z7657 u99 99),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u44 Z2447 44),Z3861,(R Z6317 u104 104)⟩⟩,⟨⟨⟨Z287,(R (R Z6914 u10 10) u74 74),Z287,Z287⟩,(R u27 Z1398 27),(R u121 Z2942 121),(R Z4962 u56 56)⟩,⟨⟨Z701,(R (R (R Z7194 u10 10) u74 74) u104 104),Z701,Z701⟩,(R u91 Z1598 91),(R Z3260 u111 111),Z5462⟩,⟨⟨Z936,(R Z7403 u104 104),Z936,Z936⟩,(R u44 Z2227 44),Z3613,Z5820⟩,⟨⟨Z1140,(R (R Z7728 u116 116) u119 119),Z1140,Z1140⟩,(R (R Z2537 u97 97) u117 117),(R Z4583 u36 36),(R Z6592 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6750 u10 10) u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1241,(R (R Z7809 u104 104) u111 111),Z1241,Z1241⟩,(R (R (R Z2645 u99 99) u116 116) u119 119),(R Z4805 u8 8)⟩,⟨⟨(R u65 Z443 65),(R Z6974 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),(R u121 (R u91 Z3029 91) 121),(R Z5084 u56 56)⟩,⟨⟨(R Z773 u111 111),(R (R (R Z7234 u10 10) u74 74) u116 116),(R Z773 u111 111),(R Z773 u111 111)⟩,Z1654,Z3312,Z5625⟩,⟨⟨Z1029,(R (R Z7479 u111 111) u116 116),Z1029,Z1029⟩,Z2367,Z3696,(R Z5934 u111 111)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6803,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1331 u10 10),(R Z2778 u38 38),(R (R Z4860 u8 8) u36 36)⟩,⟨⟨Z596,(R Z7013 u104 104),Z596,Z596⟩,Z1519,(R (R Z3155 u109 109) u117 117),(R Z5323 u56 56)⟩,⟨⟨Z821,(R (R (R (R Z7263 u10 10) u74 74) u99 99) u119 119),Z821,Z821⟩,(R (R Z1788 u36 36) u39 39),Z3376,Z5733⟩,⟨⟨Z1095,(R (R Z7537 u99 99) u119 119),Z1095,Z1095⟩,Z2435,Z3810,(R (R Z6190 u10 10) u74 74)⟩⟩,⟨⟨⟨Z187,(R Z6875 u111 111),Z187,Z187⟩,(R u91 Z1384 91),(R (R Z2907 u116 116) u119 119),(R Z4901 u8 8)⟩,⟨⟨Z673,(R (R Z7176 u10 10) u74 74),Z673,Z673⟩,(R u27 Z1559 27),Z3204,(R Z5412 u56 56)⟩,⟨⟨Z906,(R (R (R Z7290 u10 10) u74 74) u119 119),Z906,Z906⟩,(R u98 Z2148 98),Z3540,(R (R Z5775 u36 36) u56 56)⟩,⟨⟨(R u85 Z1126 85),(R (R Z7663 u104 104) u116 116),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u44 Z2452 44),Z3875,Z6358⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6924 u104 104),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u27 Z1404 27),(R u57 Z2951 57),Z5005⟩,⟨⟨Z711,(R (R Z7199 u10 10) u74 74),Z711,Z711⟩,Z1621,Z3265,Z5478⟩,⟨⟨(R u91 Z970 91),(R Z7426 u104 104),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2235 44),Z3617,(R Z5828 u56 56)⟩,⟨⟨(R (R Z1169 u7 7) u21 21),(R (R Z7773 u99 99) u104 104),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,Z2559,(R Z4733 u8 8),(R Z6620 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1250,(R (R (R Z7813 u104 104) u116 116) u119 119),Z1250,Z1250⟩,Z2662,(R Z4827 u8 8)⟩,⟨⟨(R u91 Z541 91),(R Z6980 u119 119),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1501,Z3052,(R Z5144 u56 56)⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7240 u10 10) u74 74) u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 (R u1 Z1672 1) 37),Z3317,(R Z5659 u56 56)⟩,⟨⟨(R Z1039 u116 116),(R Z7485 u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z2376 u102 102) u109 109),Z3746,(R (R Z6034 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6830 u99 99),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1357 u74 74),(R (R Z2800 u102 102) u117 117),(R (R Z4872 u8 8) u56 56)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z7023 u116 116),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1537,Z3173,(R Z5369 u56 56)⟩,⟨⟨Z825,(R (R (R (R Z7268 u10 10) u74 74) u104 104) u116 116),Z825,Z825⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3441,(R Z5747 u56 56)⟩,⟨⟨Z1109,(R (R Z7544 u104 104) u119 119),Z1109,Z1109⟩,Z2439,Z3816,(R (R (R Z6204 u10 10) u74 74) u104 104)⟩⟩,⟨⟨⟨Z191,(R Z6881 u119 119),Z191,Z191⟩,(R u91 Z1389 91),(R u121 Z2930 121),Z4943⟩,⟨⟨Z680,(R (R (R Z7183 u10 10) u74 74) u111 111),Z680,Z680⟩,(R u91 Z1580 91),Z3210,Z5432⟩,⟨⟨Z922,(R Z7339 u116 116),Z922,Z922⟩,(R u44 Z2175 44),Z3564,Z5789⟩,⟨⟨(R u85 Z1130 85),(R Z7682 u116 116),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z4033 u8 8) u56 56),(R Z6388 u116 116)⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),Z6935,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,(R u91 Z1424 91),(R u121 Z2974 121),(R Z5018 u36 36)⟩,⟨⟨(R Z718 u74 74),(R (R (R Z7206 u10 10) u74 74) u99 99),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1629,Z3274,Z5489⟩,⟨⟨Z985,(R Z7440 u116 116),Z985,Z985⟩,(R u44 (R Z2245 u36 36) 44),Z3645,(R Z5834 u56 56)⟩,⟨⟨(R u71 Z1182 71),(R Z7784 u99 99),(R u71 Z1182 71),(R u71 Z1182 71)⟩,(R u98 Z2584 98),(R Z4744 u8 8),(R Z6688 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1212,(R (R (R Z7792 u99 99) u116 116) u119 119),Z1212,Z1212⟩,Z2604,(R Z4763 u8 8)⟩,⟨⟨(R u71 Z384 71),Z6947,(R u71 Z384 71),(R u71 Z384 71)⟩,(R u91 Z1429 91),(R u121 Z2979 121),(R Z5032 u56 56)⟩,⟨⟨Z724,(R (R Z7212 u10 10) u74 74),Z724,Z724⟩,Z1643,Z3302,(R Z5544 u36 36)⟩,⟨⟨Z1002,(R (R Z7463 u104 104) u111 111),Z1002,Z1002⟩,(R u37 Z2291 37),Z3663,(R Z5849 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z6762 u10 10) u74 74) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7836 u111 111),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u37 Z2703 37),(R Z4847 u8 8)⟩,⟨⟨(R u91 Z554 91),(R (R Z7001 u99 99) u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1509,(R (R Z3102 u108 108) u116 116),(R Z5183 u56 56)⟩,⟨⟨Z811,(R (R (R Z7246 u10 10) u74 74) u119 119),Z811,Z811⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z3351,Z5718⟩,⟨⟨(R u85 Z1073 85),Z7509,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2389,Z3754,(R Z6068 u99 99)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6858 u104 104) u111 111),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u27 Z1377 27),Z2817,(R Z4880 u8 8)⟩,⟨⟨Z656,(R (R Z7029 u111 111) u119 119),Z656,Z656⟩,Z1542,Z3186,Z5387⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7280 u10 10) u74 74),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),Z3475,(R Z5763 u36 36)⟩,⟨⟨Z1114,(R (R Z7652 u99 99) u104 104),Z1114,Z1114⟩,Z2444,Z3835,(R Z6276 u111 111)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z6909 u10 10) u74 74) u104 104),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1394,(R u121 Z2937 121),Z4955⟩,⟨⟨Z691,(R (R Z7190 u10 10) u74 74),Z691,Z691⟩,(R u91 Z1591 91),Z3234,Z5459⟩,⟨⟨Z933,(R (R Z7373 u104 104) u116 116),Z933,Z933⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3577,(R Z5811 u56 56)⟩,⟨⟨Z1137,(R (R Z7703 u99 99) u119 119),Z1137,Z1137⟩,(R u121 Z2516 121),(R Z4563 u36 36),(R (R Z6572 u99 99) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6729 u119 119),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1233,(R (R Z7806 u104 104) u119 119),Z1233,Z1233⟩,(R (R (R Z2641 u99 99) u116 116) u119 119),(R (R Z4795 u8 8) u56 56)⟩,⟨⟨Z391,(R Z6954 u111 111),Z391,Z391⟩,(R u85 Z1475 85),Z2999,(R Z5051 u56 56)⟩,⟨⟨(R u71 Z758 71),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u71 Z758 71),(R u71 Z758 71)⟩,Z1651,Z3309,Z5600⟩,⟨⟨Z1008,(R Z7467 u104 104),Z1008,Z1008⟩,(R Z2353 u38 38),Z3691,(R Z5869 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z6797 u99 99),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u121 (R u91 Z1295 91) 121),(R (R Z2774 u38 38) u56 56),(R Z4856 u8 8)⟩,⟨⟨(R u44 Z572 44),(R (R Z7007 u99 99) u119 119),(R u44 Z572 44),(R u44 Z572 44)⟩,Z1515,(R u121 Z3132 121),(R Z5294 u56 56)⟩,⟨⟨Z818,(R (R (R (R Z7260 u10 10) u74 74) u99 99) u111 111),Z818,Z818⟩,Z1785,Z3372,Z5727⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z7531 u99 99) u104 104),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R Z2404 u39 39),Z3789,(R (R Z6174 u10 10) u74 74)⟩⟩,⟨⟨⟨Z174,(R Z6870 u116 116),Z174,Z174⟩,(R u91 Z1381 91),(R (R Z2829 u39 39) u56 56),(R (R Z4898 u8 8) u56 56)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z7036 u119 119),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1552,Z3200,(R Z5399 u56 56)⟩,⟨⟨Z898,(R (R (R (R Z7285 u10 10) u74 74) u111 111) u119 119),Z898,Z898⟩,(R u121 Z2106 121),Z3531,(R (R Z5770 u36 36) u56 56)⟩,⟨⟨(R u85 Z1123 85),(R (R Z7658 u99 99) u119 119),(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u44 Z2448 44),Z3866,(R Z6319 u104 104)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R (R Z6915 u10 10) u74 74) u119 119),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u27 Z1399 27),(R u121 Z2945 121),Z4963⟩,⟨⟨Z705,(R (R Z7196 u10 10) u74 74),Z705,Z705⟩,Z1606,(R (R Z3262 u111 111) u119 119),(R (R Z5469 u36 36) u56 56)⟩,⟨⟨(R u27 Z945 27),Z7405,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2229 44),Z3614,Z5822⟩,⟨⟨Z1141,(R (R Z7770 u99 99) u104 104),Z1141,Z1141⟩,Z2541,(R Z4657 u56 56),(R Z6600 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6752 u10 10) u74 74),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1244,(R (R (R Z7810 u104 104) u111 111) u119 119),Z1244,Z1244⟩,Z2649,(R (R Z4809 u8 8) u56 56)⟩,⟨⟨(R u65 Z450 65),(R Z6977 u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),(R u121 (R u91 Z3038 91) 121),Z5097⟩,⟨⟨Z777,(R (R (R Z7236 u10 10) u74 74) u119 119),Z777,Z777⟩,Z1656,Z3314,(R Z5628 u56 56)⟩,⟨⟨Z1032,(R (R Z7481 u111 111) u119 119),Z1032,Z1032⟩,Z2368,Z3727,(R (R Z5962 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6804 u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1344,(R (R Z2779 u38 38) u56 56),(R (R Z4861 u8 8) u36 36)⟩,⟨⟨Z608,(R (R Z7014 u104 104) u119 119),Z608,Z608⟩,Z1530,Z3158,(R Z5342 u36 36)⟩,⟨⟨Z822,(R (R (R Z7264 u10 10) u74 74) u99 99),Z822,Z822⟩,(R (R (R (R Z1869 u99 99) u104 104) u108 108) u116 116),Z3378,(R Z5734 u56 56)⟩,⟨⟨Z1106,(R Z7540 u104 104),Z1106,Z1106⟩,(R u44 Z2436 44),Z3811,(R (R (R Z6198 u10 10) u74 74) u99 99)⟩⟩,⟨⟨⟨Z188,(R Z6877 u111 111),Z188,Z188⟩,(R u91 Z1385 91),(R (R (R Z2908 u104 104) u116 116) u119 119),(R Z4902 u8 8)⟩,⟨⟨Z674,(R (R Z7177 u10 10) u74 74),Z674,Z674⟩,(R u27 Z1560 27),Z3207,(R Z5414 u56 56)⟩,⟨⟨Z909,(R Z7312 u104 104),Z909,Z909⟩,(R u98 Z2160 98),Z3546,(R (R Z5779 u36 36) u56 56)⟩,⟨⟨(R u85 Z1127 85),(R (R Z7665 u104 104) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u44 Z2453 44),Z3876,(R Z6368 u99 99)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6928 u116 116),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1421 91),(R u57 Z2953 57),(R Z5013 u36 36)⟩,⟨⟨Z712,(R (R (R Z7200 u10 10) u74 74) u119 119),Z712,Z712⟩,Z1622,Z3268,Z5483⟩,⟨⟨(R u91 Z971 91),Z7428,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2236 44),Z3619,Z5829⟩,⟨⟨(R (R Z1174 u7 7) u21 21),(R (R (R Z7774 u99 99) u104 104) u119 119),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,(R Z2565 u34 34),(R Z4740 u8 8),(R (R Z6624 u104 104) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6758 u10 10) u74 74),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1251,(R (R Z7814 u104 104) u116 116),Z1251,Z1251⟩,(R (R Z2668 u36 36) u56 56),(R (R Z4834 u8 8) u56 56)⟩,⟨⟨(R u91 Z544 91),(R Z6983 u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1502,(R u44 Z3069 44),(R Z5150 u36 36)⟩,⟨⟨(R Z801 u8 8),(R (R Z7242 u10 10) u74 74),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 (R u1 Z1677 1) 37),Z3326,Z5661⟩,⟨⟨(R Z1040 u116 116),Z7501,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (R Z2377 u102 102) u109 109),Z3747,Z6053⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6835 u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1358 u74 74),(R Z2801 u117 117),(R Z4873 u8 8)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z7025 u119 119),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1538,Z3174,Z5370⟩,⟨⟨Z827,(R (R (R Z7269 u10 10) u74 74) u104 104),Z827,Z827⟩,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z3443,(R Z5748 u56 56)⟩,⟨⟨Z1110,(R Z7545 u104 104),Z1110,Z1110⟩,(R u44 Z2440 44),Z3817,(R (R Z6222 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6883 u119 119),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1390 91),(R u121 Z2931 121),Z4944⟩,⟨⟨Z681,(R (R (R Z7184 u10 10) u74 74) u116 116),Z681,Z681⟩,(R u91 Z1584 91),Z3211,Z5441⟩,⟨⟨Z927,(R Z7349 u116 116),Z927,Z927⟩,(R u44 Z2179 44),Z3566,(R Z5792 u56 56)⟩,⟨⟨(R u85 Z1131 85),(R (R Z7683 u116 116) u119 119),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R (R (R Z2483 u104 104) u108 108) u111 111),(R Z4297 u56 56),(R Z6498 u99 99)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R Z6938 u104 104),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,(R u91 Z1425 91),(R u121 Z2975 121),Z5021⟩,⟨⟨(R Z719 u74 74),(R (R (R Z7207 u10 10) u74 74) u104 104),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1630,Z3277,(R Z5490 u56 56)⟩,⟨⟨Z989,(R Z7442 u119 119),Z989,Z989⟩,(R u37 Z2278 37),Z3647,(R Z5839 u56 56)⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),(R (R Z7785 u99 99) u119 119),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,(R u98 Z2586 98),(R Z4746 u8 8),(R Z6692 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6722 u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7803 u104 104) u111 111),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2616,(R (R Z4780 u8 8) u56 56)⟩,⟨⟨(R u71 Z385 71),Z6948,(R u71 Z385 71),(R u71 Z385 71)⟩,(R u91 Z1430 91),(R u121 Z2980 121),Z5033⟩,⟨⟨Z728,(R (R (R Z7213 u10 10) u74 74) u119 119),Z728,Z728⟩,Z1646,Z3303,Z5587⟩,⟨⟨Z1004,(R (R Z7464 u104 104) u116 116),Z1004,Z1004⟩,Z2329,Z3665,(R Z5853 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6763 u10 10) u74 74),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7837 u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u37 Z2708 37),(R Z4850 u8 8)⟩,⟨⟨(R u91 Z557 91),(R (R Z7004 u99 99) u111 111),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1510,(R (R Z3103 u108 108) u116 116),Z5277⟩,⟨⟨Z813,(R (R Z7247 u10 10) u74 74),Z813,Z813⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z3352,Z5720⟩,⟨⟨(R u85 Z1079 85),(R Z7513 u99 99),(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2394,Z3756,(R Z6072 u104 104)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6859 u104 104) u116 116),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u91 Z1378 91),Z2819,(R Z4884 u8 8)⟩,⟨⟨(R Z665 u69 69),(R Z7031 u116 116),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1548,Z3192,Z5392⟩,⟨⟨Z883,(R (R (R Z7281 u10 10) u74 74) u119 119),Z883,Z883⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3489,(R (R Z5764 u36 36) u56 56)⟩,⟨⟨Z1115,(R (R Z7655 u99 99) u111 111),Z1115,Z1115⟩,Z2445,Z3841,(R Z6280 u116 116)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z6912 u10 10) u74 74) u111 111),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u27 Z1395 27),(R u121 Z2939 121),Z4957⟩,⟨⟨Z699,(R (R Z7191 u10 10) u74 74),Z699,Z699⟩,(R u91 Z1592 91),Z3241,(R Z5460 u56 56)⟩,⟨⟨Z934,(R (R Z7375 u104 104) u119 119),Z934,Z934⟩,(R u44 Z2224 44),Z3589,(R Z5813 u56 56)⟩,⟨⟨Z1138,(R Z7719 u116 116),Z1138,Z1138⟩,(R u121 Z2523 121),(R (R Z4573 u36 36) u56 56),(R (R Z6584 u99 99) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6748 u10 10) u74 74),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1235,(R Z7807 u104 104),Z1235,Z1235⟩,(R (R Z2642 u116 116) u119 119),(R Z4796 u8 8)⟩,⟨⟨Z393,(R Z6957 u119 119),Z393,Z393⟩,(R u85 Z1481 85),(R u57 (R u27 Z3012 27) 57),(R Z5052 u56 56)⟩,⟨⟨(R u71 Z761 71),(R (R Z7232 u10 10) u74 74),(R u71 Z761 71),(R u71 Z761 71)⟩,Z1652,Z3310,Z5606⟩,⟨⟨Z1018,(R Z7474 u111 111),Z1018,Z1018⟩,(R Z2354 u38 38),Z3692,(R Z5870 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6798 u104 104),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u121 (R u91 Z1296 91) 121),(R (R Z2776 u38 38) u56 56),(R Z4857 u8 8)⟩,⟨⟨(R u44 Z583 44),(R (R Z7011 u104 104) u111 111),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1517,(R u121 Z3138 121),(R Z5317 u36 36)⟩,⟨⟨Z819,(R (R (R (R Z7261 u10 10) u74 74) u99 99) u116 116),Z819,Z819⟩,(R (R Z1786 u36 36) u39 39),Z3373,(R Z5728 u56 56)⟩,⟨⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R Z7534 u99 99) u111 111),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R Z2406 u39 39),Z3795,(R (R Z6186 u10 10) u74 74)⟩⟩,⟨⟨⟨Z185,(R Z6872 u119 119),Z185,Z185⟩,(R u91 Z1382 91),Z2900,(R (R Z4899 u8 8) u56 56)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7173 u10 10) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u27 Z1554 27),Z3201,(R Z5404 u56 56)⟩,⟨⟨Z904,(R (R (R Z7287 u10 10) u74 74) u116 116),Z904,Z904⟩,(R (R Z2112 u97 97) u109 109),Z3538,(R Z5771 u36 36)⟩,⟨⟨(R u85 Z1124 85),(R Z7661 u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2449,Z3868,(R Z6320 u104 104)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6917,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u27 Z1400 27),(R u57 Z2947 57),Z4970⟩,⟨⟨Z706,(R (R (R Z7197 u10 10) u74 74) u111 111),Z706,Z706⟩,Z1614,(R (R Z3263 u111 111) u119 119),Z5473⟩,⟨⟨(R u91 Z964 91),(R Z7406 u111 111),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 Z2230 44),Z3615,Z5823⟩,⟨⟨Z1147,(R (R (R Z7771 u99 99) u104 104) u111 111),Z1147,Z1147⟩,Z2552,(R Z4659 u56 56),(R (R Z6612 u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6753 u10 10) u74 74),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1248,(R (R Z7811 u104 104) u111 111),Z1248,Z1248⟩,Z2651,(R Z4810 u8 8)⟩,⟨⟨(R Z455 u74 74),(R Z6978 u116 116),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1496,(R u121 (R u91 Z3040 91) 121),(R Z5098 u56 56)⟩,⟨⟨Z783,(R (R Z7237 u10 10) u74 74),Z783,Z783⟩,Z1657,Z3315,(R Z5634 u56 56)⟩,⟨⟨(R Z1037 u116 116),(R Z7483 u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z2371,Z3742,Z5974⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6821 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1355,Z2792,(R (R (R Z4864 u8 8) u36 36) u56 56)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z7015 u104 104),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1533,Z3166,Z5364⟩,⟨⟨Z823,(R (R (R Z7266 u10 10) u74 74) u104 104),Z823,Z823⟩,(R u37 Z1885 37),Z3380,Z5735⟩,⟨⟨Z1107,(R (R Z7541 u104 104) u111 111),Z1107,Z1107⟩,Z2437,Z3813,(R (R (R Z6200 u10 10) u74 74) u99 99)⟩⟩,⟨⟨⟨Z189,(R Z6878 u116 116),Z189,Z189⟩,(R u91 Z1387 91),(R (R (R Z2910 u104 104) u116 116) u119 119),(R Z4903 u8 8)⟩,⟨⟨Z675,(R (R (R Z7179 u10 10) u74 74) u99 99),Z675,Z675⟩,(R u27 Z1565 27),Z3208,Z5426⟩,⟨⟨Z913,(R Z7335 u104 104),Z913,Z913⟩,(R (R Z2166 u74 74) u108 108),Z3550,(R (R Z5783 u36 36) u56 56)⟩,⟨⟨(R u85 Z1128 85),(R Z7674 u116 116),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R u44 Z2454 44),Z3881,(R Z6372 u104 104)⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),(R Z6930 u119 119),(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,(R u91 Z1422 91),(R u57 Z2956 57),(R Z5014 u36 36)⟩,⟨⟨Z713,(R (R Z7203 u10 10) u74 74),Z713,Z713⟩,Z1626,Z3270,(R Z5484 u56 56)⟩,⟨⟨(R u91 Z977 91),(R Z7429 u111 111),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2239 44),Z3642,(R Z5832 u56 56)⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),(R (R Z7775 u99 99) u104 104),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,(R u98 Z2573 98),(R Z4742 u8 8),(R (R Z6676 u111 111) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z6759 u10 10) u74 74) u111 111),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1253,(R (R Z7815 u104 104) u119 119),Z1253,Z1253⟩,(R (R Z2670 u36 36) u56 56),(R Z4836 u8 8)⟩,⟨⟨(R u91 Z546 91),Z6986,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1504,(R u44 Z3072 44),(R (R Z5153 u36 36) u56 56)⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7243 u10 10) u74 74) u111 111),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 (R u1 Z1678 1) 37),Z3337,(R Z5689 u56 56)⟩,⟨⟨(R Z1041 u116 116),(R Z7503 u99 99),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R (R Z2379 u102 102) u109 109),Z3750,Z6055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6837 u119 119),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u27 Z1363 27),(R (R Z2802 u102 102) u117 117),(R Z4876 u8 8)⟩,⟨⟨Z621,Z7026,Z621,Z621⟩,Z1539,Z3175,(R (R Z5378 u36 36) u56 56)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R Z7270 u10 10) u74 74) u104 104) u119 119),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3469,(R Z5749 u56 56)⟩,⟨⟨Z1111,(R Z7555 u119 119),Z1111,Z1111⟩,(R u44 Z2441 44),Z3823,(R (R Z6224 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6902 u10 10) u74 74),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1391 91),(R u121 Z2932 121),Z4945⟩,⟨⟨Z685,(R (R Z7185 u10 10) u74 74),Z685,Z685⟩,(R u91 Z1585 91),Z3214,Z5443⟩,⟨⟨Z930,(R (R Z7362 u99 99) u104 104),Z930,Z930⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3569,Z5793⟩,⟨⟨Z1133,(R Z7685 u119 119),Z1133,Z1133⟩,(R (R Z2485 u104 104) u111 111),(R Z4299 u56 56),(R Z6500 u99 99)⟩⟩,⟨⟨⟨(R u71 Z380 71),(R Z6941 u111 111),(R u71 Z380 71),(R u71 Z380 71)⟩,(R u91 Z1426 91),(R u121 Z2976 121),Z5022⟩,⟨⟨(R Z720 u74 74),(R (R Z7209 u10 10) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1631,Z3283,Z5500⟩,⟨⟨Z996,(R (R Z7453 u99 99) u104 104),Z996,Z996⟩,(R u37 Z2281 37),Z3649,(R Z5843 u56 56)⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),(R (R (R Z7787 u99 99) u111 111) u116 116),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,(R u98 Z2587 98),(R (R Z4747 u8 8) u56 56),(R (R Z6693 u116 116) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16277 ok16277)
