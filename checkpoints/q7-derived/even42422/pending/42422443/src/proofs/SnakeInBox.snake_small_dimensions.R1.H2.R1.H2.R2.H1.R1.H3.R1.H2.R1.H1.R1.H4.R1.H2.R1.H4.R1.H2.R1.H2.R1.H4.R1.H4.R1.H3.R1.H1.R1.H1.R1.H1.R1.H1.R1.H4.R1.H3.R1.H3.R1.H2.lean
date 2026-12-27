import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s35954 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342667) (lf 8707863122861712195676) (lf 155655)) (node (lf 1026919682631024772) (lf 7084387492795500675124) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 7121298999747529801888) (lf 1062977063395098728) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 138554371768492) (lf 87971265249306) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 11745353871) (lf 3473791) (lf 11745353871) (lf 11745353871)) (node (lf 15906349229) (lf 999897533097164814) (lf 15906349229) (lf 15906349229)) (node (lf 6107619411) (lf 7674728314962298044424) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 8707709967489032486944) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715631349897) (lf 123157382692916) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 1062937480976498720) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 8707583856803861233678) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 130853695766576) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014166282383) (lf 9297933718055750565916) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 936857582130823238) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906709733) (lf 6493974571253223391252) (lf 15906709733) (lf 15906709733)) (node (lf 3244301) (lf 8707908145663846449220) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 1117019164847833190) (lf 1384489) (lf 1384489)) (node (lf 125358554259588) (lf 8117206978352254140424) (lf 125358554259588) (lf 125358554259588)) (node (lf 7449976937) (lf 8560136011600552755226) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509587) (lf 126454307012636) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403519221903) (lf 9932529684) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330671253) (lf 8707800026287440527368) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040055) (lf 8707800039481580060704) (lf 2040055) (lf 2040055))) (node (node (lf 86871888846994) (lf 136352327729216) (lf 86871888846994) (lf 86871888846994)) (node (lf 4362543157) (lf 990890336124108848) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 8560136005003482988558) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 108864268189756) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18144022470681) (lf 9371783744745506291740) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401632412) (lf 16577593424) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777063) (lf 8781442893991406600212) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195163) (lf 140750776959046) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (node (lf 15637815465) (lf 846775145363636232) (lf 15637815465) (lf 15637815465)) (node (lf 128107132035269) (lf 9445399573259522048008) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047094321) (lf 114359544709146) (lf 7047094321) (lf 7047094321))) (node (node (lf 7822122132367603810436) (lf 139648580960286) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 882803943590625306) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 9445732839631948070920) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 8707908125872637149216) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384602653) (lf 138553498501216) (lf 51131384602653) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 1044938474622779443) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 8781541969884674048014) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658067553) (lf 8707908141265799938108) (lf 8658067553) (lf 8658067553))) (node (node (lf 123705863938201) (lf 9371954881531346681884) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 16577691740) (lf 17114341567) (lf 17114341567)) (node (lf 66527500738601) (lf 9445615752638705991700) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309867) (lf 130855843250256) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900803497552822404) (lf 3375481) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342130966965370924) (lf 1153019920025387016) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1958097) (lf 8781370829800298774536) (lf 1958097) (lf 1958097)) (node (lf 2056419) (lf 8781641055673546145818) (lf 2056419) (lf 2056419))) (node (node (lf 7895918115861830975622) (lf 13423181868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 891800691847618592) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 6493947546356924235790) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 7674737344151785357360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990879889489084564) (lf 6346436651858344083484) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026805) (lf 13154312260) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 8781641049076476379150) (lf 15369789603) (lf 15369789603)) (node (lf 1157563659344150720) (lf 9445669822222513602628) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 15369314467) (lf 1035937876733116456) (lf 15369314467) (lf 15369314467)) (node (lf 96718788228421268019740704) (lf 17181335680) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742819) (lf 130851816718356) (lf 7315742819) (lf 7315742819)) (node (lf 3178821) (lf 122060555403356) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548883) (lf 3260753) (lf 9445777921807710224476) (lf 548883)) (node (lf 6912548903) (lf 9150539925943575281722) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1112519965414375528) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 138554371768492) (lf 7231916395095520575514) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 82814444134824463330082835) (lf 98966247473176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 1112518859862933518) (lf 7449485359) (lf 7449485359)) (node (lf 117661972979858) (lf 8707745983091911983112) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712114357) (lf 8117450185926272122912) (lf 16712114357) (lf 16712114357))) (node (node (lf 828750302635278472) (lf 13423296570) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023609) (lf 846775148047990832) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 7305703364793423233038) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8707854091473201627184) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014032031887) (lf 8412499009715336232988) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187765) (lf 990900775847247923) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443613413) (lf 8560009907512451268628) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 9445804930211334963268) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 10920940896786848227366) (lf 9372063005305799114848) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1468229558381068294) (lf 8781289765007005958152) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 8657952873) (lf 7674728324857902694426) (lf 8657952873) (lf 8657952873))) (node (node (lf 10182836931263069331474) (lf 92369580261406) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1071961176731410574) (lf 1044916485397217300) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 990909030104334484) (lf 122054918258696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039929) (lf 122056528871456) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 15302459492) (lf 1286173) (lf 1286173)) (node (lf 3825541145) (lf 1112518862144634928) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 7674728318260832927758) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841401) (lf 114361826410556) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53328528777241) (lf 1035937875927810076) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592315) (lf 1044949470746050640) (lf 4362592315) (lf 4362592315)) (node (lf 9076843046387410583718) (lf 8117414150532183326740) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326235) (lf 9445723866517553774662) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 936823497270362120) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249747652) (lf 84671522357256) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007715) (lf 8707800036183045177370) (lf 1007715) (lf 1007715))) (node (node (lf 2080579607) (lf 105564391079976) (lf 2080579607) (lf 2080579607)) (node (lf 97318457409704) (lf 16577151002) (lf 97318457409704) (lf 97318457409704)) (node (lf 6376087635) (lf 8781713103371979554824) (lf 6376087635) (lf 6376087635)) (node (lf 8255135803) (lf 9445795903220870905888) (lf 8255135803) (lf 8255135803))) (node (node (lf 6241624093) (lf 136354877866086) (lf 6241624093) (lf 6241624093)) (node (lf 67624059232283) (lf 1062952873400696883) (lf 67624059232283) (lf 67624059232283)) (node (lf 141302345474209) (lf 8191291195521168441358) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657838145) (lf 8117459212916736180292) (lf 8657838145) (lf 8657838145))) (node (node (lf 1008894837821505688) (lf 9150620974244193681436) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 15570722920) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915977) (lf 9445624759837960749076) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522869) (lf 8707854109065387671632) (lf 3522869) (lf 3522869)))) (node (node (node (lf 900812294652502148) (lf 3473785) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4094042157) (lf 1112492471583473678) (lf 4094042157) (lf 4094042157)) (node (lf 1630351) (lf 8117360100739585015816) (lf 1630351) (lf 1630351)) (node (lf 1859763) (lf 8781713113267584204826) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 136350985551916) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363716797751741530132) (lf 936847139521822752) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492374438441861148) (lf 8117261024846317568014) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180221) (lf 8560181059691454447664) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1302559) (lf 9150341751067296202780) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 999906881429028932) (lf 33539064504365) (lf 33539064504365)) (node (lf 57731139264581) (lf 8707908115977032499214) (lf 57731139264581) (lf 57731139264581)) (node (lf 3252619) (lf 129755526299716) (lf 3252619) (lf 3252619))) (node (node (lf 11611218053) (lf 9150620980841263448104) (lf 11611218053) (lf 11611218053)) (node (lf 106115691323553) (lf 1112516666074136668) (lf 106115691323553) (lf 106115691323553)) (node (lf 909419) (lf 8707854076080038838292) (lf 909419) (lf 909419)) (node (lf 3293509) (lf 140752253354076) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 8707908159957497610334) (lf 1204357)) (node (lf 11342766215) (lf 9298167925027583557696) (lf 11342766215) (lf 11342766215)) (node (lf 178126521409602) (lf 1153057310265835630) (lf 178126521409602) (lf 178126521409602)) (node (lf 7449927727) (lf 8191147086930162090010) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 95667980976156) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 806241100255068180) (lf 7449600047) (lf 7449600047)) (node (lf 64327672045637) (lf 108860778528776) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 9445615759235775758368) (lf 16443547861) (lf 16443547861))) (node (node (lf 50029859676187) (lf 126456320278586) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564839) (lf 1112497971423395888) (lf 1564839) (lf 1564839)) (node (lf 52232909938719) (lf 8191147080333092323342) (lf 52232909938719) (lf 52232909938719)) (node (lf 115457138711701987074490430) (lf 8781695110963702595632) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122608365592719) (lf 900818891990007836) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021021) (lf 1044943972181000243) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 7231916391796985692180) (lf 1892455) (lf 1892455)) (node (lf 3391763) (lf 8560226107782356140102) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 11879653543) (lf 135798813253640) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044231) (lf 6936642379230459625480) (lf 127008023044231) (lf 127008023044231)) (node (lf 8657952817) (lf 8560172040397571784730) (lf 8657952817) (lf 8657952817))) (node (node (lf 117108257235091) (lf 102265185058846) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719405) (lf 1062930883906732052) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 140746616209416) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 140748226822176) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025429) (lf 17047289982) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622745) (lf 1112496872717058108) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 8560172033800502018062) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658083961) (lf 129754989428796) (lf 8658083961) (lf 8658083961))) (node (node (lf 87046201075363972919820312) (lf 8412670146501176623132) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341791) (lf 1062963869255565392) (lf 4228341791) (lf 4228341791)) (node (lf 7047274597) (lf 7305793440084505690132) (lf 7047274597) (lf 7047274597)) (node (lf 3277089) (lf 8707908146763358076998) (lf 3277089) (lf 3277089)))) (node (node (node (lf 145138219417609) (lf 3457393) (lf 145138219417609) (lf 145138219417609)) (node (lf 8560118009301034123400) (lf 990866690986631176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1044949476249747592) (lf 6936696422425988169736) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023669) (lf 122056126218266) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 126455112319016) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 1044933530176258074) (lf 1466419) (lf 1466419)) (node (lf 8255135771) (lf 7231790287708884205582) (lf 8255135771) (lf 8255135771)) (node (lf 139654890217658) (lf 7305793455477668479024) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 103914386186389) (lf 139654889193596) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559963) (lf 1071960077420576828) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564941984) (lf 120955809267726) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224751841) (lf 8781541999571487998020) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1008911880453062808) (lf 7822176178857304195102) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1581121) (lf 15839158380) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 8560226080294565445652) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 8707863116264642429008) (lf 3359035) (lf 3359035)))) (node (node (node (lf 17985536028) (lf 3375485) (lf 17985536028) (lf 17985536028)) (node (lf 7315365933) (lf 891811142040076302) (lf 7315365933) (lf 7315365933)) (node (lf 1071978771065127054) (lf 7231970428395444469768) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389599349) (lf 8117360113933724549152) (lf 8389599349) (lf 8389599349))) (node (node (lf 31338296188937) (lf 105564793733166) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058197) (lf 990879885126164512) (lf 12685058197) (lf 12685058197)) (node (lf 123709890928797) (lf 6493974567954688507918) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 8117504237917893689392) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52229017165839) (lf 6862963500321660567580) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860077) (lf 1071964470836232243) (lf 68723570860077) (lf 68723570860077)) (node (lf 13134604257418583777378) (lf 9445804900524521013262) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3547567) (lf 8560280149878373056580) (lf 3547567) (lf 3547567))) (node (node (lf 12148121733) (lf 7084387488397454164012) (lf 12148121733) (lf 12148121733)) (node (lf 106115557171361) (lf 1112519964609069148) (lf 106115557171361) (lf 106115557171361)) (node (lf 8389501035) (lf 8707863083279293595668) (lf 8389501035) (lf 8389501035)) (node (lf 3227975) (lf 140752387571806) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 8781713156148537688168) (lf 1335443)) (node (lf 11745419399) (lf 1008922878186094676) (lf 11745419399) (lf 11745419399)) (node (lf 125358554284229) (lf 6936615357632695353352) (lf 125358554284229) (lf 125358554284229)) (node (lf 13503584176538450182190) (lf 7231970438291049119770) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 891811142442729492) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785989) (lf 114358336749576) (lf 121510330785989) (lf 121510330785989)) (node (lf 991351) (lf 114359947362336) (lf 991351) (lf 991351))) (node (node (lf 10404369013426366930962) (lf 13423345728) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 2023591) (lf 12013928496) (lf 2023591) (lf 2023591)) (node (lf 12913288357932669026334) (lf 7231970431693979353102) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304358887615) (lf 107764756545596) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8191210140627843104910) (lf 8264979100320919928860) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 1062958375723958342) (lf 139100905971869) (lf 139100905971869)) (node (lf 108203214782563847118798886) (lf 8117360107336654782484) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375385) (lf 122059079008326) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3391845) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 135805658841139) (lf 128104984289447) (lf 128104984289447)) (node (lf 110514274869385) (lf 8191020976244990836744) (lf 110514274869385) (lf 110514274869385)) (node (lf 8657936465) (lf 7674737332057157451802) (lf 8657936465) (lf 8657936465))) (node (node (lf 99516071190661) (lf 123155906297886) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288703017) (lf 806232304564568090) (lf 3288703017) (lf 3288703017)) (node (lf 1108007568553951382) (lf 8781641045777941495816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445854497302812360888) (lf 8781641058972081029152) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214830101) (lf 139652339056726) (lf 2214830101) (lf 2214830101)) (node (lf 16711688377) (lf 12617441340) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450596896) (lf 7674737325460087685134) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658083905) (lf 8560280145480326545468) (lf 8658083905) (lf 8658083905))) (node (node (lf 106113677910169) (lf 9371909845535072895004) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341855) (lf 1153035862406725683) (lf 8523341855) (lf 8523341855)) (node (lf 7047274537) (lf 8191237155624174780436) (lf 7047274537) (lf 7047274537)) (node (lf 3457321) (lf 120960238452816) (lf 3457321) (lf 3457321)))) (node (node (node (lf 92919001325701) (lf 3424627) (lf 92919001325701) (lf 92919001325701)) (node (lf 7181017123) (lf 1112516660436992008) (lf 7181017123) (lf 7181017123)) (node (lf 876635) (lf 8117288043145546956808) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 140747824168986) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 95669054717996) (lf 14429642899) (lf 14429642899)) (node (lf 417811) (lf 846764694902824992) (lf 417811) (lf 417811)) (node (lf 53332555816989) (lf 8117234003248553295886) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889361469) (lf 8191237171017337569328) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506840682645) (lf 8264852999531353325596) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126004373065261234) (lf 936856486645727300) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 130851414065166) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124410592) (lf 8191291225207982391364) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1368227) (lf 8486276985408123666472) (lf 1368227) (lf 1368227)) (node (lf 70922862567473) (lf 15973376110) (lf 70922862567473) (lf 70922862567473)) (node (lf 1049465172316979368) (lf 120956211920916) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3350935) (lf 8781695128555888640080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 148437156880390) (lf 3539325) (lf 148437156880390) (lf 148437156880390)) (node (lf 7315365933) (lf 12013649934) (lf 7315365933) (lf 7315365933)) (node (lf 15034097864) (lf 8560136001704948105224) (lf 15034097864) (lf 15034097864)) (node (lf 8389566565) (lf 7231970441589584003104) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954929289) (lf 136351119769646) (lf 88520954929289) (lf 88520954929289)) (node (lf 516153) (lf 1044923082466983968) (lf 516153) (lf 516153)) (node (lf 123160135106716) (lf 7674566188674247294990) (lf 123160135106716) (lf 123160135106716)) (node (lf 139104664527037) (lf 120958090969136) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521357615247) (lf 8264916049926136627228) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311925) (lf 1153029268759904324) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676963) (lf 7674539170375017906196) (lf 15906676963) (lf 15906676963)) (node (lf 3227913) (lf 8560289157077627813956) (lf 3227913) (lf 3227913))) (node (node (lf 810742502202294404) (lf 954873083708735532) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115288670369) (lf 1044957167327445086) (lf 106115288670369) (lf 106115288670369)) (node (lf 68726792429613) (lf 9445795896623801139220) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195211) (lf 130857722298476) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286727) (lf 3178833) (lf 9445732885811436437596) (lf 286727)) (node (lf 1026919682631073924) (lf 954873084245606452) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 9445602264933595545776) (lf 1112518865902731368) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906668716) (lf 8117288053041151606810) (lf 15906668716) (lf 15906668716))) (node (node (lf 95668115988614) (lf 774704902311346204) (lf 95668115988614) (lf 95668115988614)) (node (lf 129754989985965) (lf 1044933529370951694) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430150867) (lf 107761266884616) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 8781496943784004911136) (lf 16980582645) (lf 16980582645))) (node (node (lf 6789122479188201341064) (lf 126455917625396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564857) (lf 1112518861070893088) (lf 1564857) (lf 1564857)) (node (lf 53332690034775) (lf 8781370833098833657870) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345000124) (lf 140749300564016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606352326799) (lf 9371720694350722990108) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919622172) (lf 1112503470458011718) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134705812644037) (lf 7231844334202947633172) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260685) (lf 8781695121958818873412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3178845) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 1135043458961997944) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 8190993954647226564616) (lf 1630279) (lf 1630279)) (node (lf 8657952877) (lf 8707709964190497603610) (lf 8657952877) (lf 8657952877))) (node (node (lf 46731190542357) (lf 136349911810076) (lf 46731190542357) (lf 46731190542357)) (node (lf 855780697969049742) (lf 12013699092) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134705007206549) (lf 8781587002582412951560) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089207) (lf 8781587015776552484896) (lf 2089207) (lf 2089207))) (node (node (lf 102265185861787) (lf 138551351017536) (lf 102265185861787) (lf 102265185861787)) (node (lf 3825639465) (lf 990888683031461936) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051153) (lf 8707709957593427836942) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445881518900173848766) (lf 8117459208518689669180) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 53328528793629) (lf 9371810766343270563868) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 990906273405468723) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608413863) (lf 7231970434992514236436) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244315) (lf 8191345269503022563398) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (node (lf 12416524425) (lf 891787497708085256) (lf 12416524425) (lf 12416524425)) (node (lf 114912455598217) (lf 6936669400828223897608) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657707057) (lf 8117504225823265783834) (lf 8657707057) (lf 8657707057))) (node (node (lf 7822230218758660702340) (lf 94569274638376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 936833392875012122) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 8707908112678497615880) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 8781695102167609573408) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878293) (lf 139653010145376) (lf 4093878293) (lf 4093878293)) (node (lf 1531963) (lf 1044938479656304700) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 9445624756539425865742) (lf 141302345490641) (lf 141302345490641)) (node (lf 8658067521) (lf 8781695117560772362300) (lf 8658067521) (lf 8658067521))) (node (node (lf 123708011454621) (lf 9150611967044938924060) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 14899634270) (lf 12819325103) (lf 12819325103)) (node (lf 8121032745) (lf 7674737328758622568468) (lf 8121032745) (lf 8121032745)) (node (lf 3326251) (lf 140751448047696) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900812293645844612) (lf 3408249) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1342130966965354530) (lf 806225706689396750) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1712271) (lf 9445453616455050592264) (lf 1712271) (lf 1712271)) (node (lf 2056403) (lf 9445723842328297963546) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 891811143248035872) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 6936669404126758780942) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 108863462883376) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 990895282853224602) (lf 6862945485923151052828) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738222026797) (lf 16577495108) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 9445723835731228196878) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 120959433146436) (lf 3162371) (lf 3162371))) (node (node (lf 12148121763) (lf 1117002670025932840) (lf 12148121763) (lf 12148121763)) (node (lf 106115691421873) (lf 17180917879) (lf 106115691421873) (lf 106115691421873)) (node (lf 893035) (lf 140747421515796) (lf 893035) (lf 893035)) (node (lf 3195205) (lf 127558113624156) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3342673) (lf 8781713149551467921500) (lf 548899)) (node (lf 6912598055) (lf 9150611983537613340730) (lf 6912598055) (lf 6912598055)) (node (lf 565315) (lf 1153049059969204328) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 7674638252865355120666) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 1071955127135223822) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 8781532959386884407304) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 8560172043696106668064) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 891809487940640816) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 7674638246268285353998) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023726687) (lf 8781641067768174051376) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606218076303) (lf 9297942725255005323292) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 1112510067527876678) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676933) (lf 8707583860102396117012) (lf 15906676933) (lf 15906676933)) (node (lf 3211535) (lf 114362497499206) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3342685) (lf 1006706695) (lf 1006706695)) (node (lf 10920940892388331929608) (lf 9372081019704308629600) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15503794375) (lf 9445372551661757775880) (lf 15503794375) (lf 15503794375)) (node (lf 7449944145) (lf 107762474844186) (lf 7449944145) (lf 7449944145))) (node (node (lf 10182981059645553156114) (lf 94568603549726) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1071961176664227982) (lf 1112516661242298388) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 127552476479496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515496) (lf 127554087092256) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 2214830107) (lf 15436677222) (lf 2214830107) (lf 2214830107)) (node (lf 8120639529) (lf 1112519961656279088) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 107761669537806) (lf 53332689952801) (lf 53332689952801)) (node (lf 8658083965) (lf 120958896275516) (lf 8658083965) (lf 8658083965))) (node (node (lf 53330676293657) (lf 1117002669220626460) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 1112516665268830288) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266164902) (lf 8560136008302017871892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 8560289158177139441734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 1112503466297262088) (lf 128105521225897) (lf 128105521225897)) (node (lf 936859236700815496) (lf 8117261021547782684680) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811091) (lf 8781587012478017601562) (lf 811091) (lf 811091))) (node (node (lf 5838675991) (lf 13423149096) (lf 5838675991) (lf 5838675991)) (node (lf 105564995961004) (lf 1112510064575086618) (lf 105564995961004) (lf 105564995961004)) (node (lf 8255168603) (lf 9445795890026731372552) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 9445804910420125663264) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (node (lf 8254906427) (lf 1062952874139287612) (lf 8254906427) (lf 8254906427)) (node (lf 141302345375905) (lf 8560226076996030562318) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304359002361) (lf 8191246189211708604484) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8265006124671624773784) (lf 9298275991627431346204) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 15570231400) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915945) (lf 114359142055956) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359031) (lf 8781641085360360095824) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2195484) (lf 3506553) (lf 2195484) (lf 2195484)) (node (lf 401453) (lf 882803942785318926) (lf 401453) (lf 401453)) (node (lf 1958111) (lf 8191147077034557440008) (lf 1958111) (lf 1958111)) (node (lf 1728691) (lf 9445804907121590779930) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 138550008840236) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685090997) (lf 10737836064) (lf 12685090997) (lf 12685090997)) (node (lf 12839492372788973043740) (lf 8559982882616152113166) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067049149) (lf 8707755012281399296048) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 18144022454287) (lf 9297915703657241051164) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 1044942877702815812) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520133) (lf 8781695092272004923406) (lf 59930162520133) (lf 59930162520133)) (node (lf 3318163) (lf 130855037943876) (lf 3318163) (lf 3318163))) (node (node (lf 15369347241) (lf 6862999537914772619308) (lf 15369347241) (lf 15369347241)) (node (lf 141300197744817) (lf 1062970465587003443) (lf 141300197744817) (lf 141300197744817)) (node (lf 1007723) (lf 8781641052375011262484) (lf 1007723) (lf 1007723)) (node (lf 3342661) (lf 127558247841886) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 8781695136252470034526) (lf 1335429)) (node (lf 15503532199) (lf 9371954901322555981888) (lf 15503532199) (lf 15503532199)) (node (lf 178127595151426) (lf 5460875831733246869512) (lf 178127595151426) (lf 178127595151426)) (node (lf 8523735087) (lf 8560081968405024210970) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 7449468943) (lf 846775146168942612) (lf 7449468943) (lf 7449468943)) (node (lf 51132995510293) (lf 8560181037701221892104) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 108862389141536) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404224882845128286226) (lf 136351925076026) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564823) (lf 936845484885434416) (lf 1564823) (lf 1564823)) (node (lf 69825364451359) (lf 8560081961807954444302) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985967) (lf 9445777897618454413360) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 7010483411371519295630) (lf 7084387479601361141788) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557138605) (lf 1044943977214443590) (lf 106115557138605) (lf 106115557138605)) (node (lf 61029942616135) (lf 7305703368091958116372) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473683) (lf 8781587036667273412678) (lf 3473683) (lf 3473683)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 11342766217) (lf 135802974158899) (lf 11342766217) (lf 11342766217)) (node (lf 1035945575462789254) (lf 7231790284410349322248) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449747505) (lf 8707745992987516633114) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108525670547) (lf 13423067166) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 1112518860265586708) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 8191345235418162102280) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956283625) (lf 8191345248612301635616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878299) (lf 123159530176596) (lf 4093878299) (lf 4093878299)) (node (lf 16711622837) (lf 1112497972228702268) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313249) (lf 8707745986390446866446) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808609) (lf 130854501072956) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10625756967207516225564) (lf 9150539909450900865052) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341883) (lf 1112518864292118608) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 7674728321559367811092) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375401) (lf 8781695123058330501190) (lf 3375401) (lf 3375401)))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154485283) (lf 990890333439754248) (lf 3154485283) (lf 3154485283)) (node (lf 1044949476249731208) (lf 7305631303900850290696) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056437) (lf 127553684439066) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 136350717116456) (lf 10268893319) (lf 10268893319)) (node (lf 434227) (lf 1112516661644951578) (lf 434227) (lf 434227)) (node (lf 104576584825608357357961242) (lf 7305577264003856629774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 7674728336952530599984) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 900805697581842456) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001528627387) (lf 1112519962461585468) (lf 138001528627387) (lf 138001528627387)) (node (lf 9445746397716005126304) (lf 122055320911886) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304224751809) (lf 9445624786226239815748) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1335331) (lf 900822190659158046) (lf 1335331) (lf 1335331)) (node (lf 35738356260897) (lf 15838666860) (lf 35738356260897) (lf 35738356260897)) (node (lf 136904835670185) (lf 8707800032884510294036) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 8781650092559614853200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 892973) (lf 891790799531458574) (lf 892973) (lf 892973)) (node (lf 1712209) (lf 7305757404690416893960) (lf 1712209) (lf 1712209)) (node (lf 8121131109) (lf 8191147090228696973344) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428900450345598996) (lf 13423198254) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16443154581) (lf 999887084515123232) (lf 16443154581) (lf 16443154581)) (node (lf 139103322218653) (lf 6936696425724523053070) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653501) (lf 8191291214212866113584) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52228882915343) (lf 7084324429206577840156) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860061) (lf 1071964475467087940) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132963) (lf 6936669407425293664276) (lf 130307766132963) (lf 130307766132963)) (node (lf 3383707) (lf 8707854102468317904964) (lf 3383707) (lf 3383707))) (node (node (lf 15369412781) (lf 900822191598682156) (lf 15369412781) (lf 15369412781)) (node (lf 106115557105825) (lf 1153042459476590643) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742765) (lf 8707908119275567382548) (lf 7315742765) (lf 7315742765)) (node (lf 3293511) (lf 129757942218856) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 89070240841860) (lf 3424599) (lf 9445795942803289505896) (lf 89070240841860)) (node (lf 15503581351) (lf 1117009269243183188) (lf 15503581351) (lf 15503581351)) (node (lf 116561655931012) (lf 7231763262812585050120) (lf 116561655931012) (lf 116561655931012)) (node (lf 17114718439) (lf 7305757414586021543962) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944596496403) (lf 117658213859356) (lf 15944596496403) (lf 15944596496403)) (node (lf 131403519221927) (lf 936830091722645524) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330785941) (lf 8117504215927661133832) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040503) (lf 8117504229121800667168) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426501148690) (lf 123158187999296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023575) (lf 11812134960) (lf 2023575) (lf 2023575)) (node (lf 17114603743) (lf 7305757407988951777294) (lf 17114603743) (lf 17114603743)) (node (lf 141304358756543) (lf 8560172059089269456956) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 8191210140627843072142) (lf 8412553052910864777244) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7084401006900703232156) (lf 13959299123) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777123) (lf 8191147083631627206676) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473689) (lf 127556637229126) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3457381) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 720650710592782344) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 8559955857719852957704) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315529777) (lf 108861986488346) (lf 7315529777) (lf 7315529777))) (node (node (lf 117110136316053) (lf 125354929586206) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477613) (lf 1112485875318915098) (lf 4362477613) (lf 4362477613)) (node (lf 1108003719927611542) (lf 9445723832432693313544) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284664) (lf 9445723845626832846880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129505521685) (lf 125359358771296) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 16577429564) (lf 12416524441) (lf 12416524441)) (node (lf 12987084341976316379168) (lf 108861181181966) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 8658067577) (lf 8707854098070271393852) (lf 8658067577) (lf 8658067577))) (node (node (lf 123705863954585) (lf 8412724189696705167388) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 1153035862407045200) (lf 12953575611) (lf 12953575611)) (node (lf 66527500754985) (lf 8560172037099036901396) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506473) (lf 122059750096976) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110511187370117) (lf 3473779) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959808035) (lf 1062947927477813256) (lf 3959808035) (lf 3959808035)) (node (lf 181426532859970) (lf 8191075019440519381000) (lf 181426532859970) (lf 181426532859970)) (node (lf 2056439) (lf 8191345245313766752282) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 98967589650476) (lf 10671546503) (lf 10671546503)) (node (lf 1482931) (lf 846775146974248992) (lf 1482931) (lf 1482931)) (node (lf 51133398294557) (lf 8559955861018387841038) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 8560172052492199690288) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719763613) (lf 8412426952121298173980) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126003273486450842) (lf 1112503470323793988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7181475939) (lf 140747018862606) (lf 7181475939) (lf 7181475939)) (node (lf 1157564759124410560) (lf 8560226106682844512324) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1859747) (lf 7822257249148155150376) (lf 1859747) (lf 1859747)) (node (lf 70922862567457) (lf 15972884590) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117020816129196200) (lf 122055723565076) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375425) (lf 9445777915210640457808) (lf 3375425) (lf 3375425)))) (node (node (node (lf 148437157003279) (lf 3359103) (lf 148437157003279) (lf 148437157003279)) (node (lf 12685025453) (lf 9530433550) (lf 12685025453) (lf 12685025453)) (node (lf 5839167571) (lf 8707709954294892953608) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 103364830920736) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954912905) (lf 102266661453876) (lf 88520954912905) (lf 88520954912905)) (node (lf 466983) (lf 1112516662047604768) (lf 466983) (lf 466983)) (node (lf 1135030266232471708) (lf 87970459942926) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664395965) (lf 122057602613296) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282395) (lf 8412490002516081475612) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221912093) (lf 1153057307447263300) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789637) (lf 84672327663636) (lf 15369789637) (lf 15369789637)) (node (lf 3326217) (lf 8707863109667572662340) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682631073954) (lf 1035937877001551916) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197695665) (lf 1071978769118249054) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788191944845590572) (lf 9445804903823055896596) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3244363) (lf 140753327095916) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 8707908158857985982556) (lf 548871)) (node (lf 1368103) (lf 8412670162993851039802) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 1071984266676387944) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16913375404) (lf 8560009910810986151962) (lf 16913375404) (lf 16913375404))) (node (node (lf 1204243) (lf 1008911876090257472) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1112516660839645198) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8117450172732132589576) (lf 14295916691) (lf 14295916691)) (node (lf 16712114405) (lf 7674728328156437577760) (lf 16712114405) (lf 16712114405))) (node (node (lf 828750302635278484) (lf 138550545711156) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515687) (lf 1071944679626792992) (lf 1515687) (lf 1515687)) (node (lf 69825498701915) (lf 9445453619753585475598) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513899808129212) (lf 8191345257408394657840) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 87421577519247) (lf 6862972507520915324956) (lf 87421577519247) (lf 87421577519247)) (node (lf 95509714816837451367415836) (lf 13288128563) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16443580645) (lf 7674566191972782178324) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 9445777908613570691140) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3195229) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 9371981940512506298464) (lf 31339370061833) (lf 31339370061833)) (node (lf 1468229559387742274) (lf 8559928836122088685576) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7449976913) (lf 8781496940485470027802) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176731410598) (lf 1044916484390150164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134704470204565) (lf 9445669789237164769288) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023655) (lf 9445669802431304302624) (lf 2023655) (lf 2023655))) (node (node (lf 102265051635858) (lf 139650862661696) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120639541) (lf 1112510066051481648) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 8781496933888400261134) (lf 70925010329693) (lf 70925010329693)) (node (lf 9408965512754617893054) (lf 8560181066288524214332) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 35736342749209) (lf 954873082634993692) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 990906275217506384) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076870068535266394310) (lf 7305757411287486660628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277083) (lf 8560280150977884684358) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 15637881001) (lf 936823494652878856) (lf 15637881001) (lf 15637881001)) (node (lf 128106595131529) (lf 7231817306008113594376) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380159482921549872) (lf 8191291202118238208026) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 7822230220957683957892) (lf 95668786282536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 864788446912544936) (lf 10335182874) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255152219) (lf 8781695088973470040072) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 9445777888822361391136) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361941) (lf 126459138850916) (lf 6241361941) (lf 6241361941)) (node (lf 4228358203) (lf 1044938475629772860) (lf 4228358203) (lf 4228358203)) (node (lf 141302345474257) (lf 114358739402766) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034785) (lf 7674737355146901635140) (lf 8658034785) (lf 8658034785))) (node (node (lf 123708011454617) (lf 9298185919634883772444) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 16577708126) (lf 12819325087) (lf 12819325087)) (node (lf 136904835916005) (lf 108861583835156) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457327) (lf 8191345275000580702288) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7379454317793297612932) (lf 3424633) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130966965370914) (lf 1112485874513608718) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1827015) (lf 7674638242969750470664) (lf 1827015) (lf 1827015)) (node (lf 2056371) (lf 8781695098869074690074) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768341) (lf 123156845821996) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286613) (lf 1112497970349654048) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839492374438441861204) (lf 7231817309306648477710) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768221) (lf 8117459201921619902512) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 990895282651873428) (lf 900812294920142876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738222026781) (lf 990899682174271556) (lf 35738222026781) (lf 35738222026781)) (node (lf 126459139874978) (lf 8560289127390813863950) (lf 126459139874978) (lf 126459139874978)) (node (lf 3195139) (lf 122058944790596) (lf 3195139) (lf 3195139))) (node (node (lf 15369412771) (lf 8486529186987256873000) (lf 15369412771) (lf 15369412771)) (node (lf 106115691421857) (lf 1044956066809086003) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449960547) (lf 8191345242015231868948) (lf 7449960547) (lf 7449960547)) (node (lf 3227973) (lf 129757136912476) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1161964990027153414) (lf 3375445) (lf 9445795936206219739228) (lf 1161964990027153414)) (node (lf 11342766243) (lf 954873085050912832) (lf 11342766243) (lf 11342766243)) (node (lf 581699) (lf 1153057309863182440) (lf 581699) (lf 581699)) (node (lf 7449960551) (lf 96767358402586) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (node (lf 3154436111) (lf 806229005626982420) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 9445615746041636225032) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549845) (lf 8707745996286051516448) (lf 16980549845) (lf 16980549845))) (node (node (lf 17044376608787) (lf 123157785346106) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466535) (lf 891811144321777712) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 96766553096206) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634747966) (lf 8560289146082511536176) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122608365592731) (lf 6862999529118679597084) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021045) (lf 999907980940656710) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547845) (lf 8781370836397368541204) (lf 16443547845) (lf 16443547845)) (node (lf 3244303) (lf 8117504250012521594950) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3162463) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826477860678582280) (lf 9150621013826612281444) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007083520135) (lf 5903624711100845686792) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449944113) (lf 8117450182627737239578) (lf 7449944113) (lf 7449944113))) (node (node (lf 10182981059645553180693) (lf 95668115193886) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1450033) (lf 1062930883168067604) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 129751499767816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955258445950943288) (lf 129753110380576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521691) (lf 16644636792) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 882808885621522483) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329633) (lf 8117450176030667472910) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841377) (lf 122058407919676) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625612834976808796184) (lf 1135017067730141212) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 1062963868517138483) (lf 4362592287) (lf 4362592287)) (node (lf 9076870067985174806694) (lf 8707709960891962720276) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 8707863110767084290118) (lf 3178785) (lf 3178785)))) (node (node (node (lf 145137145552902) (lf 3309935) (lf 145137145552902) (lf 145137145552902)) (node (lf 128104984289417) (lf 9127223304) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 8559982879317617229832) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 811059) (lf 9445669799132769419290) (lf 811059) (lf 811059))) (node (node (lf 5838725143) (lf 123156577386536) (lf 5838725143) (lf 5838725143)) (node (lf 105564995961000) (lf 999897533902471194) (lf 105564995961000) (lf 105564995961000)) (node (lf 6376087579) (lf 9445804897225986129928) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 103365904662576) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638235) (lf 138555109113976) (lf 103914654638235) (lf 103914654638235)) (node (lf 8254873627) (lf 1112518862949941308) (lf 8254873627) (lf 8254873627)) (node (lf 1153045214564942032) (lf 8781587005880947834894) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304359002305) (lf 8560181070686570725444) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1008911880453079196) (lf 9372062967922403770396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 16577790056) (lf 17114325151) (lf 17114325151)) (node (lf 128108608430249) (lf 8117504222524730900500) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408183) (lf 9445723872015111913552) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2195500) (lf 3187075) (lf 2195500) (lf 2195500)) (node (lf 7315267629) (lf 1112496869630050318) (lf 7315267629) (lf 7315267629)) (node (lf 1826959) (lf 8707655911099364409352) (lf 1826959) (lf 1826959)) (node (lf 9224480056518695862450) (lf 7674638256163890004000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 31338296188949) (lf 139649520484396) (lf 31338296188949) (lf 31338296188949)) (node (lf 103916265447573) (lf 12013797408) (lf 103916265447573) (lf 103916265447573)) (node (lf 12839492374438441811996) (lf 8707556835206096961550) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719085) (lf 8781541988576371720240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52229017165851) (lf 6420241642551826022428) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860085) (lf 1112516664463523908) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971973) (lf 9445777878926756741134) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326211) (lf 140750642741316) (lf 3326211) (lf 3326211))) (node (node (lf 15369412777) (lf 7084360466799689891884) (lf 15369412777) (lf 15369412777)) (node (lf 141300197744801) (lf 1062970466325332060) (lf 141300197744801) (lf 141300197744801)) (node (lf 1941613) (lf 9445723839029763080212) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 129757271130206) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 8781713150650979549278) (lf 1204359)) (node (lf 11745419427) (lf 9298276011418640646208) (lf 11745419427) (lf 11745419427)) (node (lf 1459221260487139394) (lf 5903597689503081414664) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 69826438324271) (lf 8707655920994969059354) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 61026049777679) (lf 882786895388893204) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 8707754990291166740488) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 8560181050895361425440) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404368998033204142098) (lf 138550948364346) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023615) (lf 936845487502917680) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 8707655914397899292686) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985919) (lf 8781713125362212110384) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8191075032088930599054) (lf 900822190524940316) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138589) (lf 1044943973187911750) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808365639) (lf 7674638249566820237332) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227925) (lf 9445669823322025230406) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 15637749927) (lf 114361222750288) (lf 15637749927) (lf 15637749927)) (node (lf 114912455614661) (lf 7674512142180183867400) (lf 114912455614661) (lf 114912455614661)) (node (lf 8657936489) (lf 8781532969282489057306) (lf 8657936489) (lf 8657936489))) (node (node (lf 99516339658901) (lf 116558836432926) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719401) (lf 1071955127537877012) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856248672278) (lf 8560280116893024223240) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185273) (lf 8560280130087163756576) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6241361947) (lf 138552693194836) (lf 6241361947) (lf 6241361947)) (node (lf 12953526441) (lf 12616958003) (lf 12953526441) (lf 12953526441)) (node (lf 70925010214945) (lf 8781532962685419290638) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023808577) (lf 140750105870396) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10625756967207516209176) (lf 9298113862040845713436) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228243487) (lf 1071971072536854608) (lf 4228243487) (lf 4228243487)) (node (lf 57731273498665) (lf 107762072190996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408169) (lf 9445777909713082318918) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110511187370119) (lf 3359091) (lf 110511187370119) (lf 110511187370119)) (node (lf 3959808045) (lf 999897532694511624) (lf 3959808045) (lf 3959808045)) (node (lf 745539) (lf 7674566185375712411656) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 129752707727386) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 138549740404776) (lf 14429659287) (lf 14429659287)) (node (lf 483379) (lf 1071955127940530202) (lf 483379) (lf 483379)) (node (lf 1810525) (lf 7674512145478718750734) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 107763951239216) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730843) (lf 900818891721572376) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 891820490371940420) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564843680) (lf 127552879132686) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304224555201) (lf 114362363281476) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 319523) (lf 9150539910550412492830) (lf 319523) (lf 319523)) (node (lf 35738222010401) (lf 16577822828) (lf 35738222010401) (lf 35738222010401)) (node (lf 1117020816129425608) (lf 8781587009179482718228) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277117) (lf 9445732879214366670928) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1215997190170861574) (lf 3416479) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094042157) (lf 936847138313863182) (lf 4094042157) (lf 4094042157)) (node (lf 22549364817) (lf 103363220307976) (lf 22549364817) (lf 22549364817)) (node (lf 8121131093) (lf 8560081971703559094304) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954929301) (lf 116559910174766) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759956) (lf 1044923081459916832) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053717661) (lf 7231844330904412749838) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 8560226095687728234544) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86441664369572614550798358) (lf 900814493943431196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221977645) (lf 1071964471440556100) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108474425541) (lf 7231817312605183361044) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178761) (lf 8781641078763290329156) (lf 3178761) (lf 3178761))) (node (node (lf 15369347205) (lf 900825490133614636) (lf 15369347205) (lf 15369347205)) (node (lf 141300197728433) (lf 1044957166320730163) (lf 141300197728433) (lf 141300197728433)) (node (lf 8389501029) (lf 9445777882225291624468) (lf 8389501029) (lf 8389501029)) (node (lf 3342663) (lf 130857453863016) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 10000343173) (lf 3473751) (lf 9445804950002544263272) (lf 10000343173)) (node (lf 15503515783) (lf 1144030867007455316) (lf 15503515783) (lf 15503515783)) (node (lf 125357748953220) (lf 7674485120582419595272) (lf 125357748953220) (lf 125357748953220)) (node (lf 140203773452463) (lf 103364428267546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29138736029715) (lf 123155772080156) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015240155279) (lf 936830094340128788) (lf 105015240155279) (lf 105015240155279)) (node (lf 117112149942421) (lf 8191291192222633558024) (lf 117112149942421) (lf 117112149942421)) (node (lf 974951) (lf 8191291205416773091360) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361316282518) (lf 16577331248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321375) (lf 103363622961166) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099734106334) (lf 8707746011679214305340) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140077751713934) (lf 9150422815860589019164) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 13960110160) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608643271) (lf 8560081965106489327636) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490073) (lf 129755660517446) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3359079) (lf 11208302727) (lf 11208302727)) (node (lf 12416589993) (lf 792708304630841352) (lf 12416589993) (lf 12416589993)) (node (lf 114912455614601) (lf 8707529810309797806088) (lf 114912455614601) (lf 114912455614601)) (node (lf 8657903697) (lf 8560181047596826542106) (lf 8657903697) (lf 8657903697))) (node (node (lf 117110136348821) (lf 136350046027806) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477609) (lf 846775146571595802) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568553853078) (lf 8560289124092278980616) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 8781650066171335786528) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093911069) (lf 126458870415456) (lf 4093911069) (lf 4093911069)) (node (lf 16711622825) (lf 990895284127760444) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212113) (lf 8191246159524894654478) (lf 123710025212113) (lf 123710025212113)) (node (lf 70926889590881) (lf 8781641074365243818044) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123708011454623) (lf 9150593952646429409308) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 1153057308252569680) (lf 12953575599) (lf 12953575599)) (node (lf 8121032805) (lf 8707745989688981749780) (lf 8121032805) (lf 8121032805)) (node (lf 3162411) (lf 127557308317776) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261243017) (lf 3506547) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342104577880981538) (lf 1112518859460280328) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712327) (lf 8560009900915381501960) (lf 1712327) (lf 1712327)) (node (lf 2023635) (lf 8560280126788628873242) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 102266124582956) (lf 14429708439) (lf 14429708439)) (node (lf 1532083) (lf 846764698862321696) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 8707529813608332689422) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 8707746005082144538672) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730837) (lf 9297870667660967264284) (lf 121508719730837) (lf 121508719730837)) (node (lf 1126004372998078618) (lf 13153894451) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6778806307) (lf 8560280120191559106574) (lf 6778806307) (lf 6778806307)) (node (lf 1157564759124213952) (lf 8707800059272789360708) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11611218083) (lf 954873083440300072) (lf 11611218083) (lf 11611218083)) (node (lf 70922862469153) (lf 16577839214) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117020815994978472) (lf 127553281785876) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3440961) (lf 8781713142954398154832) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1215997190170861574) (lf 3383707) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 15906250925) (lf 16577052686) (lf 15906250925) (lf 15906250925)) (node (lf 6107603027) (lf 8781496930589865377800) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 8117414157129253093408) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349909) (lf 105565196386356) (lf 101715631349909) (lf 101715631349909)) (node (lf 417831) (lf 1062937480237834272) (lf 417831) (lf 417831)) (node (lf 138553499295900) (lf 8117288046444081840142) (lf 138553499295900) (lf 138553499295900)) (node (lf 139104127525053) (lf 127555160834096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 122606352326811) (lf 8486276978811053899804) (lf 122606352326811) (lf 122606352326811)) (node (lf 33538661785629) (lf 936857579513495603) (lf 33538661785629) (lf 33538661785629)) (node (lf 134706081112293) (lf 8117261028144852451348) (lf 134706081112293) (lf 134706081112293)) (node (lf 3178765) (lf 8781650085962545086532) (lf 3178765) (lf 3178765))) (node (node (lf 1026915284316078212) (lf 1144024268058640428) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 141300197695649) (lf 1153057309192093790) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104127590573) (lf 6936696432321592819738) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260747) (lf 140753461313646) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286739) (lf 3244369) (lf 8781695135152958406748) (lf 286739)) (node (lf 3154452519) (lf 8486457139288823463994) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595480224) (lf 1071984262649856104) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 138554371768492) (lf 8707583863400931000346) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1812111379) (lf 1144037459110920259) (lf 1812111379) (lf 1812111379)) (node (lf 3288719375) (lf 1062947927880466446) (lf 3288719375) (lf 3288719375)) (node (lf 14430134419) (lf 8560172030501967134728) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 107762877497376) (lf 16712114389) (lf 16712114389))) (node (node (lf 828746454143238280) (lf 105565599039546) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515671) (lf 1153057305031344160) (lf 1515671) (lf 1515671)) (node (lf 53332690034719) (lf 7231916388498450808846) (lf 53332690034719) (lf 53332690034719)) (node (lf 9335178535360133824700) (lf 8560280138883256778800) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606218076311) (lf 900815593455075356) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 16577511494) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15638241477) (lf 87970862596116) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 8781713136357328388164) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3244381) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 9298276029010826690656) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468220762288046086) (lf 8707502788712033533960) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7449976881) (lf 7305793443383040573466) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071953480082833550) (lf 1044933529773604884) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269653364932) (lf 120955406614536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023639) (lf 120957017227296) (lf 2023639) (lf 2023639))) (node (node (lf 102265185853586) (lf 15034024032) (lf 102265185853586) (lf 102265185853586)) (node (lf 4362543145) (lf 1044933531652653104) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051105) (lf 7305793436785970806798) (lf 53332690051105) (lf 53332690051105)) (node (lf 2105473) (lf 8781541995173441486908) (lf 2105473) (lf 2105473))) (node (node (lf 53328528793625) (lf 1008916278163537948) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 999913478498795600) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394278) (lf 103364025614356) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293467) (lf 8781641079862801956934) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 15637749897) (lf 936847137911209992) (lf 15637749897) (lf 15637749897)) (node (lf 128107132035209) (lf 7674539163777948139528) (lf 128107132035209) (lf 128107132035209)) (node (lf 958515) (lf 8560226083593100328986) (lf 958515) (lf 958515))) (node (node (lf 1677910035) (lf 102265856147496) (lf 1677910035) (lf 1677910035)) (node (lf 864788446912544936) (lf 12013748250) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241869851) (lf 9445777875628221857800) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 8781713116566119088160) (lf 8523833403) (lf 8523833403))) (node (node (lf 51131384569877) (lf 136354743648356) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124059) (lf 1112516663926652988) (lf 4094124059) (lf 4094124059)) (node (lf 123709890896033) (lf 8117504219226196017166) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034753) (lf 108864805060676) (lf 8658034753) (lf 8658034753))) (node (node (lf 864779649745649816) (lf 9371972895929856196636) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 15570108467) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659625) (lf 8707754996888236507156) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391797) (lf 8560280156475442823248) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294652502150) (lf 3449251) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1417261) (lf 846775145766289422) (lf 1417261) (lf 1417261)) (node (lf 1958087) (lf 96766150443016) (lf 1958087) (lf 1958087)) (node (lf 1859795) (lf 9445777885523826507802) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 126455380754476) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363716799950966136882) (lf 936836688792412192) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 84671925010446) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 8191246178216592326704) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282853224596) (lf 8486258964412544385052) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723839311931) (lf 1112510067393658948) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 8781650056275731136526) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907))) (node (node (lf 12148121769) (lf 9150611973642008690728) (lf 12148121769) (lf 12148121769)) (node (lf 141300197744829) (lf 1044956071842349148) (lf 141300197744829) (lf 141300197744829)) (node (lf 8255299691) (lf 8560280123490093989908) (lf 8255299691) (lf 8255299691)) (node (lf 3260741) (lf 130856648556636) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 9445804943405474496604) (lf 1106053)) (node (lf 11745435815) (lf 9150593972437638709312) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 1153057310131617900) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 8117360110635189665818) (lf 7449960495) (lf 7449960495))) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 4228243471) (lf 720657307662549012) (lf 4228243471) (lf 4228243471)) (node (lf 46734814781461) (lf 7674737322161552801800) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 8781532972581023940640) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673631771) (lf 125356808634426) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 891809491229130800) (lf 1466519) (lf 1466519)) (node (lf 69825364451415) (lf 8117360104038119899150) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457138711704186634616894) (lf 8781650074967428808752) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218043535) (lf 7084360458003596869660) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 1112511167039520838) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 9445453623052120358932) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326223) (lf 8191291226307494019142) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3211615) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786848227336) (lf 9298276031209849946212) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 15503909063) (lf 6493920521460625080328) (lf 15503909063) (lf 15503909063)) (node (lf 8657952849) (lf 8191237158922709663770) (lf 8657952849) (lf 8657952849))) (node (node (lf 99516071190675) (lf 98966650126366) (lf 99516071190675) (lf 99516071190675)) (node (lf 26941189365801) (lf 1062947928283119636) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653250196) (lf 130851011411976) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259515448) (lf 130852622024736) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378261) (lf 16913072252) (lf 1946378261) (lf 1946378261)) (node (lf 12416622761) (lf 882808889044140092) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 8191237152325639897102) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 127555966140476) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756950164884652056) (lf 1144024266984898588) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 1062963873282097232) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 8781496937186935144468) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 9445732873716808532038) (lf 3211553) (lf 3211553)))) (node (node (node (lf 145138219294726) (lf 3441009) (lf 145138219294726) (lf 145138219294726)) (node (lf 128105521160329) (lf 12013600776) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044945627757707400) (lf 8707556831907562078216) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 111830139851395718072385586) (lf 120956614574106) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 125355600674856) (lf 10268893331) (lf 10268893331)) (node (lf 105564995944616) (lf 1112511164086730778) (lf 105564995944616) (lf 105564995944616)) (node (lf 6107586587) (lf 6493920524759159963662) (lf 6107586587) (lf 6107586587)) (node (lf 17114816699) (lf 8707709976285125509168) (lf 17114816699) (lf 17114816699))) (node (node (lf 121506840682651) (lf 139654620758136) (lf 121506840682651) (lf 121506840682651)) (node (lf 94905178124558541550665754) (lf 1071960072789655603) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714698912) (lf 9445669792535699652622) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304358969537) (lf 8707755023276515573828) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1008911880453079192) (lf 9372080982320913285148) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9371810785588751483038) (lf 15838576691) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904835899593) (lf 8191291198819703324692) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424567) (lf 8560289163674697580624) (lf 3424567) (lf 3424567)))) (node (node (node (lf 17985536028) (lf 3219847) (lf 17985536028) (lf 17985536028)) (node (lf 499757) (lf 891790796242968590) (lf 499757) (lf 499757)) (node (lf 1958031) (lf 8781442887394336833544) (lf 1958031) (lf 1958031)) (node (lf 2007157) (lf 96767761055776) (lf 2007157) (lf 2007157))) (node (node (lf 31337759285257) (lf 102266258800686) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622741) (lf 16577200160) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218709) (lf 8781343811501069385742) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 114361021104176) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 18144022421519) (lf 6641602571436743295004) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 1112518863486812228) (lf 33539064438813) (lf 33539064438813)) (node (lf 64328745918533) (lf 9445795893325266255886) (lf 64328745918533) (lf 64328745918533)) (node (lf 3514795) (lf 8191345268403510935620) (lf 3514795) (lf 3514795))) (node (node (lf 15369314437) (lf 900818893063749676) (lf 15369314437) (lf 15369314437)) (node (lf 106115557171377) (lf 1112518865097424988) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742821) (lf 8560289130689348747284) (lf 7315742821) (lf 7315742821)) (node (lf 3211591) (lf 130856782774366) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 9445804944504986124382) (lf 1335431)) (node (lf 15503515811) (lf 9372062987713613070400) (lf 15503515811) (lf 15503515811)) (node (lf 125908377215173) (lf 6493893499862860808200) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438291503) (lf 8781442897289941483546) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7748434236364146507923) (lf 13423050780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 882786898811584532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308438262509879316) (lf 9445624753240890982408) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 9445624766435030515744) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426501156891) (lf 139650460008506) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1368215) (lf 11811577904) (lf 1368215) (lf 1368215)) (node (lf 12913288357932669026390) (lf 8781442890692871716878) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 141304358887647) (lf 7305793462074738245692) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140627843104918) (lf 7822257242551085383708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472885) (lf 1112516664597741638) (lf 139101174472885) (lf 139101174472885)) (node (lf 61029808136231) (lf 96766955749396) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277077) (lf 120959567364166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3375461) (lf 4765048839) (lf 4765048839)) (node (lf 97318121824393) (lf 135805256138803) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 81372987424776) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726417) (lf 9445615755937240875034) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525703317) (lf 117658348077086) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477615) (lf 720660606197432346) (lf 4362477615) (lf 4362477615)) (node (lf 1108007568553951430) (lf 8707854069482969071624) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284712) (lf 8707854082677108604960) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569883) (lf 123159664394326) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 12617932860) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695200) (lf 9445615749340171108366) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658083937) (lf 8191345264005464424508) (lf 8658083937) (lf 8658083937))) (node (node (lf 123705863954589) (lf 8265105201110486532124) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341871) (lf 1112519963803762768) (lf 8523341871) (lf 8523341871)) (node (lf 8121032807) (lf 8117450179329202356244) (lf 8121032807) (lf 8121032807)) (node (lf 3424553) (lf 9445804931310846591046) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261111943) (lf 3391859) (lf 110512261111943) (lf 110512261111943)) (node (lf 7181033517) (lf 1044933528968298504) (lf 7181033517) (lf 7181033517)) (node (lf 876611) (lf 87970057289736) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 130852219371546) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 139649252048936) (lf 10671546515) (lf 10671546515)) (node (lf 417827) (lf 1112519960179884058) (lf 417827) (lf 417827)) (node (lf 53332555817045) (lf 81373390077966) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889492541) (lf 8117450194722365145136) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914654638229) (lf 7895918118056491204636) (lf 103914654638229) (lf 103914654638229)) (node (lf 855787295844221082) (lf 1112497972765573188) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214430625952) (lf 129751902421006) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141303956119745) (lf 8117504248913009967172) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 811043) (lf 900814494748737576) (lf 811043) (lf 811043)) (node (lf 35738221944865) (lf 15972810803) (lf 35738221944865) (lf 35738221944865)) (node (lf 1117020816129425576) (lf 9445669795834234535956) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309885) (lf 8707908152260916215888) (lf 3309885) (lf 3309885)))) (node (node (node (lf 148436083138566) (lf 3441021) (lf 148436083138566) (lf 148436083138566)) (node (lf 7315267629) (lf 9529876494) (lf 7315267629) (lf 7315267629)) (node (lf 15101206729) (lf 8117414143935113560072) (lf 15101206729) (lf 15101206729)) (node (lf 8121131061) (lf 8781442900588476366880) (lf 8121131061) (lf 8121131061))) (node (node (lf 84122774184073) (lf 123156980039726) (lf 84122774184073) (lf 84122774184073)) (node (lf 466995) (lf 1044933530578911264) (lf 466995) (lf 466995)) (node (lf 138553499295956) (lf 7305631307199385174030) (lf 138553499295956) (lf 138553499295956)) (node (lf 139104664527069) (lf 8781587024572645507120) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88521357615255) (lf 7822194192156302082076) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 1112519962998456388) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241507) (lf 7305604288900155785236) (lf 15638241507) (lf 15638241507)) (node (lf 3211529) (lf 9445723865418042146884) (lf 3211529) (lf 3211529))) (node (node (lf 15369412741) (lf 9371810775139363586092) (lf 15369412741) (lf 15369412741)) (node (lf 141300197728417) (lf 1044957171353976926) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315693613) (lf 8781713109969049321492) (lf 7315693613) (lf 7315693613)) (node (lf 3162443) (lf 140753058660456) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1122437) (lf 3359067) (lf 9445804952201567518828) (lf 1122437)) (node (lf 8486285992611741450374) (lf 1117018065336205412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276696404100) (lf 78074452492296) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139654017630382) (lf 8117414153830718210074) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46730922074131) (lf 125354795368476) (lf 46730922074131) (lf 46730922074131)) (node (lf 131404458762415) (lf 1112503467102568468) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206597) (lf 8560226073697495678984) (lf 134705007206597) (lf 134705007206597)) (node (lf 974935) (lf 8560226086891635212320) (lf 974935) (lf 974935))) (node (node (lf 837756402579759250) (lf 126456722931776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 990888681219186736) (lf 1515577) (lf 1515577)) (node (lf 1144037465621446814) (lf 8117414147233648443406) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881521099734106302) (lf 8781532987974186729532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1318945) (lf 9297996768450533867548) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 13959618640) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407277777095) (lf 8707655917696434176020) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162395) (lf 130855172161606) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355786375) (lf 3408231) (lf 13355786375) (lf 13355786375)) (node (lf 11879653513) (lf 806241099449761800) (lf 11879653513) (lf 11879653513)) (node (lf 128106595147913) (lf 8781316786604770230280) (lf 128106595147913) (lf 128106595147913)) (node (lf 8657903665) (lf 9445624763136495632410) (lf 8657903665) (lf 8657903665))) (node (node (lf 6641530511650192507012) (lf 138549069316126) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 1112492472388780058) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 8781650052977196253192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 9445732852826087604256) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241394717) (lf 136354475212896) (lf 6241394717) (lf 6241394717)) (node (lf 16711622809) (lf 1112510066856788028) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 8560181040999756775438) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590849) (lf 8560289152679581302844) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 106113677893785) (lf 9298167905236374257692) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 14765416540) (lf 12953575583) (lf 12953575583)) (node (lf 7047258153) (lf 8781532965983954173972) (lf 7047258153) (lf 7047258153)) (node (lf 3195179) (lf 129756331606096) (lf 3195179) (lf 3195179)))) (node (node (node (lf 756688309476966532) (lf 3252619) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342130966160048162) (lf 1071955126732570632) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1827025) (lf 8707583853505326350344) (lf 1827025) (lf 1827025)) (node (lf 2023603) (lf 8707854079378573721626) (lf 2023603) (lf 2023603))) (node (node (lf 14429642887) (lf 105564659515436) (lf 14429642887) (lf 14429642887)) (node (lf 1466531) (lf 1112492472791433248) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 9445399576558056931342) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 8781532981377116962864) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 846764701413228692) (lf 9371657643955939688476) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548349) (lf 13154803780) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 8707854072781503954958) (lf 15504023779) (lf 15504023779)) (node (lf 1157564758855778496) (lf 8781587035567761784900) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 12148088995) (lf 1026930677478359080) (lf 12148088995) (lf 12148088995)) (node (lf 96718788228421268288241712) (lf 17180917811) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 129752305074196) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 9445804936808404729936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 130304812916909) (lf 1112510063769780238) (lf 130304812916909) (lf 130304812916909)) (node (lf 5704933395) (lf 7305793433487435923464) (lf 5704933395) (lf 5704933395)) (node (lf 7852564565) (lf 8560136014899087638560) (lf 7852564565) (lf 7852564565))) (node (node (lf 101715094446217) (lf 13423247412) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 1062947929088426016) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 138553297895580) (lf 8560009904213916385294) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445872513900345131228) (lf 129754184122416) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357582479) (lf 9150359765465805717532) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 936857586157355078) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132933) (lf 8559982885914686996500) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 9445732872617296904260) (lf 3195149) (lf 3195149))) (node (node (lf 1026919682362589316) (lf 9371954890327439704108) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 141300197630113) (lf 1062977062656868403) (lf 141300197630113) (lf 141300197630113)) (node (lf 16913375460) (lf 7674566195271317061658) (lf 16913375460) (lf 16913375460)) (node (lf 3293515) (lf 8560289170271767347292) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p35954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169635285a4a04b1a9481245a78d4a169a2d5c6a50b55092e353824a896f1a9c25b44bf8d4e12fa25ec6a7097917462e89086a2e3122c27c50c7825e021c8638070a2df0c7407e82ef017d45b63f18776893f009c24f858d084145ae14c908ca2d305e409081cd002a02441f483f901060a6418e484d906221328b3c5750b0619b28b2c4510839458e18e80410105453e07d914ea2c30fe48a9515f804607f28aec033081a1ddc3c587ef009a013c03b8079084e032c1da915b840e41028acc7770f16013403b80e302d207228a9c03b22a5455e1f4829f059945562c885d8a2a700f418e514fa29e03028a8c0e303914106027804d065241028a7c01500bd424e84982288ef71f643bd514d900a452e3bf806a80d30934033c067001e01a28a4c6db09d1080e122831c83f7080c00981faa28f061418e424f849e0c728a2c13d026637fa88cc75d22321d7a3d0c86f0f41450e00c80c2a28317742ed855f0b5944fe3598760a27b112c2ec513b803e091c1014dfd9bfa04ac09f8e1e9bfb39f409a8dfc967f1ddc3bfc86f0efd2cf659e8b3f063944e6013841c90970f7479a48299052212c3f34e5b8266052472d512382f244223ded1230f7944de01c801d00bd44d688b84fc9c0704f40a481331c0544ce008801903f921064338840a26304640038262a25f089c827485790ae193a896c01703f944ae00b81f8a0b715b482d50f581a243d2894c8251009449e07181cea0fb034483e512581561e5642f8794a24721b43f0481b90ce206a890c20f05490d6616e8358a23f0bbc18e511d82b213e288dc01f0202090c03451198d061c1a88bc6cd06b1445619b8400a2271494274511181f60182887c44321f11f5642587d48f0f1f643c347b190961ec2412c86f104912ee35384baa21b0504274510b827a01ba884c08d0241441e0ad81d08f4b212c3d2510580420192881c27b058944061f683fd063943fe17082df003543f67f085311d5143ee2978f6ca1f30094250841aa1ef04e403550f580c6018419d8104a1e705fc0c0831ca1e30824810484990622122877c027083d43b619d81088973036425c509d8d460f1c84e47218d461c82875c08d003543a619e8250a1cf1b0434d872b0c261c32872c2db016a0cc417a50e3809a1e263c4886d0ee9438618383030339437e2a084fc9003200422d50dd8fc6201286dc06d21b311d486bc7870fb2202a86ac3c108051aee35086baa15301b43c0804f0ef3217c3bc487ba15221ea825c6a12095434e19f904a869f0b54087834ea1a30b541a747db8fb621f443d50cf8d420cf435c50cd899a05cc08a50cb810e0452864c78b0fc721bc3f150c7822a43163cf877ca18701ac20890c18f0e1f643f550bf8fe2217c3c647d190fa1f4285ec1351ae942ee10985a8a1730ef485c45738ae619b284bc6a1067a425a85cc20f05820a8a85bc6a1212d42d610782a2a167083c15550b18cc61c0a820c22905fe41043d950af8b0a07fa3e7c17505fe1f3c3d547c9829236aa3b8c7710f9142b635186cb0e39203e43a880ea1570b6c1cb832d0d1e0bd2854c87d10c14296195869921491ee642987b890cb219c43247c786ea1f1a853c68b0e05429611686b110d31ee44298868a1470b6c19682f48f8f0cac34c82d30cee1ac417381998f8e218a0cac195062606623d7c77f10de1eba6b9cd73026a36a2421c68f0e05207640e8853108542863508685213e0c1435c48558d421a2419986b88ee71dcc42a864ea13f157c2d447c790ea1f1a84ec6cf0e411f2e3b987cb05fd426e3ee87b790ce1eda41ec87d1079426607982ff20821e6284bc6830d7121464298850a12b199418e479d85360c723b7c76f0f39424e41e887d0f65205e43e881685531b2c38f42a7854e0c44154509182b20742847c0cf020d42360ec821e8f2f212c3cb508b82f605dc092870985ba0d6432d831c8e0b1c24329870486b70b74366835aa1131a9c06a84830971421e350868520e50d5e16e8356a0df1a8483750858d4a085c2b185a68813194c33184aa880f10241818406a107056425084f8a1031a442c7507f8676094283ec3370372042283dc3fb07d60c72423c8470fcb217c3f25079866a094483bc31108051afe19c86be8f9f219c3e744af8d420cf435f44a98952195c25747c58ca6198c25342978d360edc38882971102214c3e25075842616aa839c33d0d7941c619f86bea0df0cfc35e506d8436157c2d3506b8d0a1ada834c86d0f79419e1968404a0cb052436d806f09d2418e3c19061909620a282fc16b0f8300cc03b476b8ed61f0282ec0fb017d416e20987698ed21f9282cc46108c60aaa3dfc86f0f7d415e0199055851601e2829c45f0aa1414636d85faa09f00bc027504d8bd20a2412f504b8d061aea824c0170026411e1268062a08b12d4327881910ea215a3b4c7690f0201b23f6c86d0fd9410e00b801300c5410643e87caa07f0ef4155503d847e018a81dc7bd10da1df281cc03300f140de1238062a06b1df4819c86d0f1140c607c831c8f3f21b43cf502f8f4221bc3c54833906a20ca816c47b096940ae3528213063940a60f081ef0035409e19b81bf020927a62d885bf13d1409610985a6a04716c42ac85708497035425c4239849608e418e43df86420d841ef50218ab216620f4c1dd03d2006a355c6990d55) (ReplayFast.packedGroup 6 0x114487c52ab851601ea954c5e304bd4a9e092925902414a9612381fea5470c9435652a1852640e23dec7bd08254a7e3b687eb08251b3e2458410878f1b3c1e3871ea53b20cc327529b87a20b3294cc3c502494a5e0179135235e492a87ad0f500c14a562c381fe8f471fc43d1529382d24422948c78700e14a3e18e80ff226d037606e84bc849f08ec127528d8efe43da945c4cd0f214a26046801b03b20c740c4829d01054a1e244866ca50b0cc417a5283a46201c2940c77d0fda1e143b59135000641320c8c039222d063e0c78191063949fe00f8039207946f629391bca4fb054c0468124a4f7079400d527982da133408a5277827247fc92551478312451a92dc08d24b64422268c12503121f7a267c4cf09a249d624b88139026193a939c27d03f5496e092818924b549c623d8559092e424e2b888311021206610490931071203e23d84b5092e203c40c526f893a1632936c0ff22a549ae00b81fea4d3178c1398263207601ba436c15310d9499e023831ca4cb05c403b5263878a0d62930c03302d604ac92fc07724bb40d4035525b8fbe13fa92cc3c50fbd495e2c591fca4ab162c873525384e620ea928c3310211493e015804ca49b48c4035524b81d60132924c429217e01da923d0c122f549163cb8782a4871bc482552158d124852863c173218d49062bf90d2a47f48bc81c51ab803e46aa91ec017244d48ee0b9807aa473077c00d52378a9213f291ac593084948ce0369231a182104a917c78b245b1dfc036522b82fa0482914c087025e4332913c1f903fa162417a52258de21812911c0210b1609f411f842103f607f434a801700be03ec08082f4a44309ac2f4806d0f0e200290fc26b00d948762f48790a43717a43e652198ace104a90bc221009d16760ed859d0ac9485619986baa427023c24452118b1644e28afd15f05e9483e133806ca41b1b9c336520b8ab208242cc867f241320fc40f8570a40f09f41209205804607f400c80c0a4070f0c3ef5201a3f644ba865c12f2195470613e91c0a3ff2cfc03551fd84fa180a8fdcb3f00d947e60a28493218547de0b98076a3eb1df481991d0a3e705a48cd51f1a06a40e28d4c021235147be11b805ea3db1bb433651eb8de217fa42bc7850efa1dac8198856a3d3000c03c51e78872162c86951e5a07641328f1c4930821478613e902ca3bf47648e851dd8efe01ba8e5d1cb0bfd476e013858b0841476681a8070a3af1d843af86cb0e4915f61e386cf0e4915ce2be8572a3ab157c2d351d38ae220c43fd51d1850e40e28e7c74b0e0547361498872a3971b4c27551c98f4a116a8e3c5670c054716113804f238745b420851c18482160430482cf03f61bdc85151bf898e0462816c01f047e0b248ab82cf053640c481651bd8982139a818c101206146ee3c3806aa3731fb43f051b783b20aaa8dac5810c0546ce8a587eea3631a3438151af8fda1dd28d6c57f0c0546ae123805ea35310e401f8060a34f035c06d801aa34b40cc03b51a382f604941ac87df0cc6468632984ad09fd467e01f801aa33b45b4209519b850a020a8ccd15300bd465e12082ce8fb31c3c3ec887ea32b00ac82a487583b621d28c9c015002e454c17781ff082e030a8c8c3ff039d463e2df804ea31b052c884518b849a0b328c4c77d00dd461e2608800a30b076400d5183893a19b28c0c3ff059945fe0a28070a2fb052c436458d8af61634336517b892610528bcc0f9046d45be011916ea2ef008401f843900c545863cf84c722c204528bac4c10f2145ce3cf84c7023245860048790a26b164c2145117803e08fc02f50f187d24582873c0250942108282dc02b00ed40b68b0805ea04309dc036487d81ea03f418e48758aee166e2cd856490e700ac03c486f8a221e42436c08d0181219e143826090bf1b3c1e3835890bb05cc866885b800201da124c019017d08de11b824906392166015877d206601e242bc0790006097a429c2dd226920ee205905a90731a7487848358d3a40822ccc69d0b3110462058410882b102c20a44138816104a25ac69f09691abe34f902c8d331a6435746ad8d321ab2358c6990d611c3e34d870e8e231a6c388470d8d361c32212c40d084910a6206842885cf0b4c17342e985a60ba2213c40d084d0f7e1d483de8ffb052c89147df85ba445a3e9c7df0fa51f6643387fc8edb1f643b647c38fb21f0a3d4c7d90f511e3e3ec878e8f9b21bc3e6400d90de00323fcc8350ff1204e41a88129063214c41d482d90ea215a3b2c8750ec9208643a8872903f21d441c44d390fa134a3ebc8310fad1d9e42f87668fe3217c3f8479190da1e423b1c86d0ec51ffe436882c8c9f217432747fd90b2193a3fdc85b0c9d134e40f84d28ff32084269445b8ffa116a3fbc7fb08b51f363fc845a8f271ffc22d47918fee116a17fc7cd05fd02263c980888ecb1e44044400d8eca00323b6c76d00191d9e3b3800c8ec71d8c00650d38042107285dc6a121a542861db90e6a13f1a9485d44b9890e12e2154c6a3055117162e290a0a10f1a9484f50718d4241c2835c6a120d51afe35086bea0e71a84839506d8d4a41b283ac6a520e91c76351871c86bb0b741ae47258d461c9238fc6a30e3d1af635086bc8d731a8435c46b78d421ada391c6a30e45025e170809685eb0b6c17a45a98d4a16a22d6c6a50b59)) (q (ReplayFast.packedGroup 6 0x131c0968114a293050429384c122914e7e22290d2a60b4c1441a539d805e10a29cdc411273304a48b853978b0218029cac43508354e4e09f91bb89d246ec41553918d1a12aa9c7c6f30c014e361f7823d059d4b4629f92d0a7174cdc0375267819a1aba022c04524cd4e2642e877ca70f11ac2d65385836a1ebc87b538380561df43c090330ef24e0603c8077009e013406483b5040e0ca484c537f826621729bec02b25af4b5c02651438046450c100537b84521ac643486b088f711ec24b537986b20492404c80908e9436686c806aa6ef00ac871d0e320b54dd6095806aa6e703344075371866e10129b7c0d509754db6189830302114dae007926aa4c704949318120a6d3008c0619367803207fa959c01d2566017a510c36311f928060b9905a93db050c03549e38cea1a624b9c58d12df009c210437d86f60df41b78a0086ef0ddc1b2896f06c225ca1b2c37706ca0dac4f649e19442278c2db89e0a6cb09f430252f780564bdc02749f184e609bc7a049d382e60d1c4e949eb810e0eac08c437792e227ac1bb89f0873f0b7416d839ea27f1bbc89f536382b60e820cec0d103394d868ce804c81a7034c067801aa6bf0564250802501894d7620990dd08e94d6e01590e300f14d662e188cea6af056c37a84fa873f056c1fb86f5073d21763cf903310b94d562b6841281b3036400d53538b7624b29a8c1ff0caa0bd21d5c7a50f0601c2159c02b00e908b61d582b3040e08b203ec03300f94a8e33b92a2a69f1dc443c534d8fa221c2510c5c30b7228829a5c76908214d26015804ea68f008c05f5345809243fa9a1d03320714d0691d902f21994cfe41d8fbc943f454c03249df93be16fc2e18a1e93bf278c2de89dea67b177c3c8533b805646968d2877c85d30e141c1832105d14ce60a2931f266f418c27353358f021dfc3f28805082211d4245852109f54cce0198428a663036c0688060a65f4184276532d87e60b2a995c14f02414ca60198426a64f40c48f74829905213aa992c82909cd468e8d18120a2b700ac4398077009e01341da80c9055e456a176c0ff05da02fa991c26b04b94c862f18262a63f0514035531d805e109a98dc13500d54c66030806301a208da116c32704591fee3dc87faa62f19cc3555315862e16a2989c01b21fe085418e422d845a426e84d83e0a623003c00b8200a61f0a24130530d8d961c82889c4c122254af60b984cd257a01da40cc7810efe1f9440c8412a59b009c96652d9881a4b62985d14d25b54c261e68724909f0b6400648418c8a213c40dc84110364c1e2cc864b09694c160ea820b04bd4c0e0eb81d5103d206601787770fde0134027842906522062262c02f0982131294cd2992211207e114881f0ae14c06017927708161ddc3f78805009a109c23a80e90a5606a403590c30f02203c3f2867f082545a60a79168a5ff053c27c52f9850a40e2811d023103f207c3da51838bee104a3e7c7cf18e9212625291828f9f112c79487cf08a24be44248f2b25fb4b6c402877f25f704fc0354849a1ce12842b3857f1e62178c139806d0f0a1dfc42488050bf611d4369852109ed4be6790802f25f14b5e96b8474a5f349dc6d352f7a34a1dd23e7c7cf18e94bb63bf912784e601b23e7cf210f9e449a974c14b02fa44223e7cf2908a21f3c22552078b02481a3e7c7cf1cf5454635085d6a247161c87347cf8b5e2cd459c92f71c3a052c3e792ed224634723e7ce1d029611d43e7806d04ce09cc97447cf8a42387459c8b35005e1e043e787791a3a01340bc9150a5ef00bc04c85af25ee1df43c087ed0ef2109c214904f009a032c104832901e61e6c3dc8228a5ef01ac036813504e63cac79892f58afe439a893d12718e94bce12092f184fa0b3a977c7670f01449e7908451224e3b32972c183039947063789236a24f3ca489391c125c9182637886088f9f00bc3be878120661fb43bc887300ee109c026804f051a0a3c066850b06521f3a8e0ce7b1e5200bc9788b3b166e369c0a28f2b238201b43bf880508ea14848ac92eea38309cc8e052f1805e453403584750efe14848ac8b3b166e4bbe8b48d1ca5db00bc401880720661fb43bc887300ee109c146828f019a4102972d12725da4b9473d52ed9c3a04bc6d352e580d600bc8a684750a421e043bc92e5009a18bc0718f3507fe0742975c4990cd94b9e81a91cca24f00bc9738e1d0252453423a8e7b0252053c2908f2b00d6148c29787811e5a3cd43bc817d07fe449c02652e78252042c0b292e72383470479852e9a35a3cc2973c62525cb452c01785af0fde10a434e8b351e6645742378d1ca5c70ffc16752e18a6205ac96ed2dd08e94b7e3c7880aa5bb200c819905aa5b714c423a52d9a26a177c3fb52d78ef6202a3b2c76505fd4b5638b851ea58f4b1c21452d3805e49da968c6f109ed49ce2c59272a59b162c8b2522da45a4b32967c7f1100d4b3601787770fde4b22894d12909d94b2e017806b0efa1e043f68779259310a42dc904ea58f16d482752c582e201ea961c33102094b0600a8064a57f1f8c20852bd8f1e200295dd0c908254ae60c59108a56f090c11981e901160c728e4d1c902314ad611082c8a567005406152b18fc6104a957c5e30f211fde3f887f6898b13142618427009a032c2088413084e10a42488559208949062229240a55b) (q (ReplayFast.packedGroup 6 0x7c9d743b387661c3a521c54926ad20e62da8838947b1d4485d44b98d4e12e23b3ca4308160b6416b876714a2099c13f806d147a1df4015876294a3290c5288aea947b2a8451e4a518ece293430185671746102c16c82d7253e29423b3ca430502290c3b38aeba78e2baa3b3c7671747290c5c4c6fd04fe18123b3ca4d047e457c5f28a4304fe102c30294670de62bc45f98b8917ae18ac149876700664c8a5c4ca4d08ce11845c48ba30a6a50f2a38c27f0c05457e20582d905ae518ca38826700da1e143be876b0ec600cc8af846728eb2f5ca39c2d505ae17a41315471a8c616045218aeb28df1bf4303543d88160b6416b8033287a11d294fc02b253d51b64a789250e7e2542a33c3f3059d290e521946722be51b459a5037803e40da8afcaa1161540b68af81fa948740b4a338b3508160b6416b826f00da1e143be876b0ec651bc0158bd708ce290a816c27d205951be2f4945ea05b2cd4a33902d28db51b42338bd6a8db0b5416b826f0bd201b481d8262a8d700fc21e903ca05b0b4416a82d705a628cc137806d0f0a1dac3eb825d05262f5c816936515c21b4c09e8384a8d34374209476785b20b5c3b3878d00f14eee3c285e92775519e59a840b05b20b5c01987630efa5196137806ca8c716048fe5461a42a175aa2fc2d505ae09bc1315453849a111c03382c9059e11e49f383bd26e21d54302544781a2066a991cb8908ba2e8a8dfc5670c0d2bae5268aa1163d2b160a784fc95434c8c81d921e949b2b1452687e70f2e511c5504ac5949a1f843cf91bf158a29343f5878725f61f84819945317ae2bac8c68169289b0a4c03d4b85848e019a526ca4d289e51845c28411091651325c2c40b027e4bbc0198b8508ba517a30ac6150a31517ea2f9461a24a2a82a2fcb9b289e293456292fd15d61b3ca25545d900a11d2a23c493288d2936526945317ae102c16c82d700561d9c3c691cca37f04d48df545b8502180aa29c46128a5516624580c505e22cd2a29cb9b28a6102c16c82d700661d8c97794578fc25156401841109be11d2a29c467170951460b4918ca89f04d498d90c5237d51365628aeb2897007407d917ca37f0b6416a91bea5df0b6416b92ef00d54fa600f93e8a7cf111c034824d27ce11e2a24c17b07d20732812c55f2049511e16c82d3028a02aa812c5c7204951162a084f8a3df02340929109078a007407d93b723dd449616c82d3263e124c89253b580464ed2a21d247263d510643e9346a6470b5416b8287264544960a291250f014e66208939900d550fe20590c2a87b1db4405543b85b20b4c07580a8a873054c88450d38872434aa1bc44321a5491692280a8a86b00bc026543382aa13faa18c14d06a205ec08f5179a86201848bc8062a86300f401d9031046e019a1c8c38b0722071aa17c17d029a0482a16c4c12671214e29e8852a2230074888542b81f6445a9e0c0332782415a81ec01f207950a6860917e8d0b1aec32a86850b5a1762a13d0d7277950960108445208d508e8ab9152a84300748a7541f8bde1e429a0c08705164d02a0ec02b22b1506e0649040a83302bc00d54178a4611d2a0ac48b2695447e9fa911ea82700ac9325411a42a1772a07c4c109d1255613b883a814f029c4aa540d8d0e1adaa05c44128114ad614292b4a813161c89c5407a25e2cfc8105405881a45d2a01c4370f9d50063e79210a2cb00948b253ff888215fc20e480989ce418440453fd804210e420d53fb8fc21fac819877b27f301e415a804ea54714ac23a44b7a432180a241c483096d433604390cca40706e49b8438f871e480a33bc46508d616920ccc67703324a8a8e4c3470bd247229fbc08d023d4fd60239184a7e71c8c84e83c107411b8636186e0a7e3380c6fe52678a16499a942c69501764a129f7c32b0d591f6e3ed87108d3321dc43286988cef19dc17353ed8ea60ce482553eb816a04120afc0b502bd4fa611f81fca7cf071416753e587961c8a9f1c3c306b941a699d806a875741a43cf826104ba11640038118822b131c1d58114a7c31bd427e53df862e0aaa387c6c70e1d4f760b88e50a7b700ac8ff804ea7b309ac9ebc26f1d994f562b3924ca7a316fc926509b8d124f42193c327213608a29e9c33305e94f4619986bc8fab04cc1a38071070a1f543c153cf850a0b329e6d2e700d54f2e3798604a7934f2467d816d1aa54f260b9816b1d514f1e37e8604a78b09cc03851df84d6477a86ac3390e9e43529e1c68720dd4f0685f9134a77f41c42578066a19b05cc866902f00f94ef609f806e8b47168c84646fb8df619b2987c5e9261d46be01f806282df00cc89a4031806205bc03b50e38056038c0b490e2a25b05a407181ca9e3b09bc78e400f801e44b2883c55f0b491e9e017904f235e44d222bc78b0efe4c7a22ac3f3220d002622a800908ae4ee41a387a727771dac13153b9868e04dc08c47ad82d606cc3d6903300f54ede048817702414ed617881f8a767054495c53b182ae0fdc1d253af846607640fc4115826a04529d6c28700f14eae11f82cea75316242bc866ca74f008420f53a588a6117422753a3866202ec08352c782e24bda3ecc8051006201c3f187ed0ef24b1c20947a58dfa151c0ad84fc8a27177c2f391d287731b141dc85130fb11e4e2f18271068e116c3c987a50ed604640039320a743) (ReplayFast.packedGroup 6 0x53ce61f8493197151a61789468a4b7054c92d54f182a613faa71c12f00d5525ea718eff29c63bbc3129496a953104c2088567295148c60388567246153be0e99162a9db04bc9459188a9d7119c7e054e188da13e4a7084fea9d350e471c54e3a9c611bc7e086271f7d503e293940ea89f1bd4a2754e7807240daa72c3470755538e31d863308de3fe295cc1532571538637a8554a9bf0b8c0fd44cf898e133aa6ecdcf251635e2a6dc14f02450e2e1dd838b0fbd53660ac84faa4f349e46e854d7829e3982a4fd49f009949e67c88e9f25a6327a41fc1db0035030e16d80c28bcf04e40958dcf031635e2265c5e709961e422f2c12b24f100de31b8625081648cc036934b21b615bc2b585ef0efa1e443f6847d0996140c4168427084a20fc01b85988a27179428954d5865a0c72a69c5672465534600192a8a99f0d1c98754cd88da32a2a65c4690891093e818824f00bd532635386a30a3d531e127903100cd20e6017804f263a10a4a1a80cb107153161a38970a98705e499554c1a50a0bd434784fa85ef007c08082f6a97f0ef42014847899a4b622fdc413108e17eaa5ec5df22e952ee2348f8aa9730d4418e54b7a496372aa5ac40b0fda13143c854b380324d1a822c491091a4112a58c3c10e4552be026804f01c608849b454ad804606223fcc6251e01193e3fc864ea60b14c477c46af8d5e2074982532fa65e1f9aa55c16d099a1462905c02f100a200c40387d90fc61fb43bc841108264e74905804e90731abc40e88388acb076c2b254a989164da2a53c223241152967f6928b1ca9528e96d8cb6a943031400c8200a93f027c3b152098ab248242cc549da59e4a8aa4dc7070eb552666e591e31f71520e07f9482a39313348e4549788de3c02a4ac7170a7e1d7aa49c1d32551524616d82df03fd523e2988f04a91b4b6c7f246698c663fe22c7c2db05be1964334858f03fd022e00e80f701160302a45c24304660c72a44c34304c9460e001918304bd521e0a88124a90b034418e548385de4d1a070c0f701160382a40c4c7026e1e4a789c6370c723c4aa3fc6330c824062a3ec6411fe551ee29590fca37b0f0c152511f803e090c8de418982a650e404680c5030a062488f409181a20244090547987ba14b40d94203846a080aa3bc091024d51d62d0908ca37b0bbc0fc413b827646f2a34c08d02a24d1a8dec493237951661788104a89f055427d543d827a06caa14c3db03654fce09e81431b094eee01c93b9803e43fa93dc1f724f54ebe0fd90ab059d485e0149217001d4d5e4a285b7128d4c9609e81491d3502060b3808102c54a7e09a929f2647418c038529f898e04d42744f3785e2055c1f983a49cc305e40914dfd9bfa04cc0a48e609bfb389409a8f3c9b5304a409e81391bfa3cdc95c8da8a43b3a0c0a48eb8a407124c99291e2a34305e43fe814f0242048c00a809503020d643ef91a0a3f301c48608410a2c704cc1a393bb00e1060614e818101054546315862f2011450e291852f1981400e5df849315453afe07d91369d7b09fca374bf3a852478a5a7cecb0a523af2582c5230a5e3afa579ceb5028a3622578c039003a2b9e224806295c318bc6584ab7827e46f23ecc02f0fb12a3e1378c7889a302342689108947751a49514a3985e2450c0fd8a3781c608840284a3389824872518c0eb249622be00080a8911300bc89a40cf847a033a3dec4c7098239123b3c2e105ba049206bc0d701a24d1a326c02303f608041108019268e0314071848b23860142323c52b0a6a400a03fc76714ee01fc133806d08de1e143b594748723159c2ff42f78486017a169c08d02a20b4a16ac08d05a7008c17880c480ff180c2b3807f162e0b46918921e834b05ec9fa916e80ff1d9c03f8a76819f0bac0fd4081811a049a03fc647034a11bc17b91f900fe11a416482cb04420fcc5828af514761e9c570407f88c622248fc82f705a211bc0d2860305320a7416a82d3044207b411e88fb010211a43de807f063a4f1c30290290c9a033c1c8464d8c9a2b9a0d2c1a50c8f0b4423782f723f20b5416986030ace191c142846905920b2c110823103da08f43de88fb077628c48b141a585a211bc17b91f9146611a40d282c90596020c110823d04620f8c02087bd06390696519860308de0bdc8fc81a511132fcc30241a5853a0a6423482d105a6088416081ed047a1ef447e88af063a06940208889019e40a2519c60308de0bdc8fc808108d20b241658221066a0f8c3de8a3185a208c418e80db01ae40a23deca31146e28e43d38a328c9b0d7c5788a8f289e008c55b808d02a2516495c841120922bca323c2d505ae2d3c2f487bd04c904761ce811d07490bf6352915085ef480c2d782ad05ee0bf4323864d05aa17b42c082410c020b2414e87df118e207c48752038b024bcc1208601072e07ea892c7630ee9437e37e815b21bd2a3e5789125151d40ee07b9136969f0b5416b8b4f04de01b481d825ca3f31d9c53b840f08c611a4a31844924fd457ea028802a18f104c824d0dd282d411e17881fa97e70b5416982cf07160e5c47d47d584de1f521bed0ad27e5045609a811486cb0df41b24be5899a431a4f5c12f13d50c96223904683330c940cc4ba3898e4ee2004c00b00110bb600e82ec95d7102c8fc408985b20222550c447209129461df92028e1f)))) (q (q (ReplayFast.packedGroup 6 0x3f412091570b3e1e7443e8045211901d6207844b016201d4071861d00da1e0431c8779249e32c212dc3f317b501d612080b10816187403687850efa1e0431292332696436c2fa86390fae40cc3bc87e50ace14843f49215295207ec13d8f351962378c015807510e6527c0a183d104b60e0a3f4c5d70b3e3ff230ec0b10a7318e46ad4349807e40f2058c34901621874a85827329fe10f42a583ff047e4eac166827b050a14e45f987e90ada104c3f087eb20661e1c0388129029207440e680fb02d201f46d247e9850a3cbc5f9814900e21e043f28411091637741d5944b1ca514e61ff823f059a0a149d5827b29fe10f42a58461252215b420987e90fc21fac3b590330f0e01c409481cd0a7205a403e85e304c22f5c7915291850a152c7f18539025201c49488f2e8a73152c0e881cd079214e2948c7810fca104424584f9029e0eac7294c07a1fe40c229cc53908be1bbc372872520de1d7a5d4c7eb02524a4230ec34907fe08fc9d582cd04ce53f41ff8349047e0b3414293ab04f6099c0588ba91e52352c2b685e3082617ec3f487eb0ed61e1c30e4ba987fe0d2411f82cd050a4eac13d826701622ea420987e90fd61dac3c380710c6e34842f1826117af0dcc2fd4ba9869202c42b6950d07fe2a14541823f059a007c2079157053645e48189117149b00fc2244761a066473214ac02b0efa1e04819877900ee01e414a804c8d8b301c0e8434981622f5ca859253069114e63b084fa869309cc36283ff0e4e0d242a5807519550d265f98a4d033e327c5d48dd100da00ac01187850efa1e049a592330fae1de42458491091a159c2b5804d295e038c17182f122fa3ca472381490db60e1494f885d06924a7429c479da2ae1e72362c40f0d8a54469d294fe8d8b0ffc64f86c51f8d301e06881cc8ec34f0c3b04bf984f63cda5ebc2730162542c5fc8637055a01b43c087790efa40cc3128bd7198a301ca884bf984e60ab4205806d0efa48cc3bf8805283e11d43c08779206618dc8f4828d051e32ac5fac02b00ee013428380c908d62fd45fc9040aa2300aca0dc87300ee0134146828f283549a60a180a506c201340019268aa1702c4a8587eb0f0e449aa87c83b2a1b18946b5550ba6aa3552a84cfb90926372aa83c6f50eb95416149950390ae01b2a80c3ab1c8153fe2a58478a9fb0a148f4c06d0f0a1df43b5903323d102c612083ff0162099c16743df888e11e2058c3df016147a68f492a8a927189465752bb8fbe217c3ae43df84820f7c8c05191889632442ec859126650f7e14283de94fb10fc8d743df80da48cc3c2877d0f0217bc3b590330fca460c03c40b181620f7c2a58479088e307a1efc27307be29f46a2854907fe44fc12080b12576007c8c593ab21220a1413d919106060f2417a81cd025201c43c287810ed61f942098567292607fa8c8c3ff275609ec2a490912316007c89f824105560c64186830503b245e417a81ff0ace173c3b086d30bc617ea53ec3df016229f42a4824107fe0b3c166915704f60a6c60c8a6914ce40c400f81d1232246640a786b5292a438253ec549048202c41ff8c1f14fa29e48c59157050a0a6c1d5903119ce053c0e8509181f64242a11d03123310f7e1398d4507be4e6295dc62518512f6e13d82ce8c3b09841b9807087bf02c412092332696159c24582fd1aa22bac66b8c1f14f203ec011936900be0bbca1140b187be02c430e8bdb04e600ac03687810ef20134071877f100a1f949a5848b2466159c3be840b2576526401194af22fa0b8c1788f291f721b6c3ea8e40a57740cc23a80770bde1e4426b850708d63f825edc2730c3a0f7c0588d4500da1dfc4028d51282e2df62358d528c3b09cca7e802b016216bc156806d0efa1e048198779009a013c28286250c39240e2c2868f03f50f7e13983de8fbb21cc2fb92ba8f6f0a7c38c861e87bf0f7c1ff86c58a9201d603a806c856705a414282b2839705a40e5464f80561e043bc877d20662df45c08f9300ee21cc14ac0c9076a0a54820461d80ee21cc5eb80c9076a081c5ed90408a0b47347e043dfa9fa182c9a5848b148648cc2b5856f0ace01b43be854909aa02c42d783ff055a102c12082cd050a0f7c49385d90bde18742cf8791103224c423e8a6f14e6346c36285050756193a1efd2330ace182c9a5848b148601b43c087790f0a1dac2a4913f009616bc393840f0896167c2eb86b50bc6097c130800303aa013402780e30652074411481590f661edc17a883d0fba20d448183df123d53f60588d45273318946ac43ab868e04cc1d5918881630ffc2a594fd016206748e4c77f0fc64e620cec02b0eee1e2c027887304424f3a058c3ff29fe53f422f84610a9611e402591f90dea02c40948159029e102c6ac8d531a3a335c6738087239102c637283ff039a074427c930901a21d7c35a85d3020e0b3416780b107920e3c092819ca7371dfc3f1939b00e153f623083ff29fa53fe1339196a9fb152c1ff806d29fa01d63be8781005640cc3bc804f009a088407182cd039e0a140b48074a9fb152c23c843b1a76102c6ac8d5117e6335ca7e877d0fc201c42088129026a05242458ce705aa3472a7ec5df280a4cf46a984c725d2339aa7dc219262551e6095816d28f153e65f98f96a3f313dc27e848b025247e2a7bc15509f953d66fd8493201d) (ReplayFast.packedGroup 6 0xa64a7391ab04b60e0c1ff84eb23ae15245de93bb20612ef6328865b0d46526a275c01f0d42173ca489030870705fc01b803923560e0c14c846303024eec8188bbd0072060423790310c4a30421d6c14d038d05fe01b846f006e118c2758fc104e613ac0bf803708d20eb41108637198a3ecc2fdc02f21510eb62fd817f09d60e0c8c083ac95af1fb498e45fb8bf609ec139817f081e114c47045fb870609cc275817f006e178c1d68285055a2b5c7ec8bb5176e3ca42b683ab0bf6392c36d95231f952b5e31b8cc500da1e4e40c84691f650eb680e86371fbd05fe2758273070600dc15685af02fe09048c0879282ff16bc2758273070600dc156840f053209043c9825b2a2e548401b827309d60a1414c829d02fe0ab41c1879307fe067c207844b00da22cc48c88cb0f0a0eb4193876b0f3b0754954417f82f205fc56b83ab16a62d448794793999a01b440c84691f6d13ae01b84631c9a1e7413984eb07fe1e4c13d82ca8f2700dc2368621081e102c3c991a10c4a540479447938c42102c3128fcf1e521e4c7234e4d806e118c3ce8273048254648c0803708da0e0c2078f351c9a46843fe952517e618946eb4e4d881618947ea87931c99549e0a481331c851e7601b84630f3a2ea2a80cfcf23123f1a5d4c6250c423ef2275c62509d51e7601b8463048200dc14c8273081e545c3ce825b0c4a3ca4a90950117521a94350844b0bb52ea601b8179081e46845d4949985c20b740934ba9806e1ff414e8299063a4edc5d49498aa030a14a805521861254823cec241006e0a141c1840f0816096c3ce8f3508da18947ea918923423f328c4ca3302924622a92c6251f991e7679a86250f39548e2a49168aa431ad42259140aa3f0ffc1654bdb82962f6a3c9c4cd02661e4aa8ed4cb24fd033e13d80ceaa37159c30e537b86564dea1c1c03708de00dc2318382aa330fcc881551788d200daa8ac6211fed491e923917e95af2b5456b831caa270a14a81550f88ce3e823cbc7e70f2e02b2275c6210c463f6a22dc45b20c213aaa59c241003e29f2219c03f08650f3e0bd83ce8163198c37f403784e620eca878461006e02c4a598ff6aa1f00dc0588ff70c723ef2a86d50f1a99542e13d94fd87e64eaaa7cd3db29eb088412d4a5980da1df43c090330ef20aca52bca5914ae0c72a59c6231fe951868789116a257008c07d823f2256445aa20c54709f906760ce8f34a823050c79c47c98f92379a9cdcf290286374295fcf35028637d2159c02b249e013c0718221038e0acc16251598d46187a272c4c109c942be0b4811280eb0bc403a4be3871a04925efc019002603125ddc7770f16456a5dcc52108e9291e015804f10e601dc10383b501922f7c5f19040806f09cc01b47e989164afc8ac476185b60b741cd419d828605246f640fd80da1dfc0ce4037948e16bc0588241006e1fa423090af0ec232c403692910efa038c3f68bbb01fa164421d93331f411d86658806d26961df45dc876129e92ee665882ad0a8e11749cd94110f1647323f4c241006e096c05882ad0bda11848578bb90fd21c143118f330b5e1b5c657806d125e206421d8f9e8fd350543f44bb988c2090412d82ad0bda51043828623177142be12084471542007ca35903708f2446c033803d038a0b3415583152282485485786baa88316bc2a3847908ba111c3119411995e01b48f7c8191f3d2f6e046916e977316bc5dc8bdb00da206491985f51e4210ec4974bdb98ee2fcc6184bb98b5e1b5c5dc806d103224bc21d94f91b892ee661b8bf3194d01d6a5993b4806f291c0588075006e0e0c7e186251ff91e761d58e4c870718e45ed40378482096c8ab8bb9006e18e479486d717422e742f185fb0ace0e0c09481430266372c720808d23de4edc01e916e8707090400f8a7d1f162e745d0825b1e5201c41c1877d1c821fb40a793b726661e742c8805f0bae005c90a81fea6d305648a7479d803e09048ab917902020154818879d28e900de120801f14fa3f0c5f18bdf1f4200dc2358ff097732ee431c8f290dae3ee45f9814900e21e0c83091131f76372c1c192e91c812ee62058f351fd20524038877d0f021dfc3f28805082610447e1847509ae507a523cbb9148d4a6e07d8068870701c43c287d707560d1c142929b07054a7687893aaa11b45bc0bd9438977302c46ad84610c4635623f4c547223901d61398074870b0f0ca204075816201d43f48a4704820e14036877f246618e42fa8567125e177465893ed0339292e0a18070948f02c429c8d448fd3291c52587e901c64a4464c47e980ea1fa2525cd45148f01d412080b10bda436c919934b11c217d42908567091609ec49785dd0e0a42ec0ac908c8fd3090405880fd8ed2104ca548567282101d6058840f089601d43f483851772038c9488ca51496291c07e862319454a460368b3f249d0e167e18c9900da1e043bc924f0f0a1f5c3b5877d269600ac120825b1e521b5c2d782ad0816178ca2f8b9f1b96050ca4f80e7014a0e140ea838707524102846c1d127da13ea0d2d3b703492f5e14a806c9773103c2258241055a2ee45eb859f17b7188c7e04bd784822eee919934b0ace122c5eb4bb98b5e32945dc8bbb00da0a54919934b1fbe159c245859f17af51849b447e980ea351230ec27b208d06960ac8023231a02340d240fd81ea)) (q (ReplayFast.packedGroup 6 0x15bc53b8d3b14f6178c017804d01d2132440c4505848248cc2b385a30bb201b401b850500da1df4819859f19f6473475745a380da10ec282c77d206600dc1568cfb1d26473440c44c98fda102c99e931d0f6a52d423e847b0996204a191c2db29a9063e30e82f1276a159c00c8413268e1fac071877b249d00b6929818f005a3ef2172c27b1471063e016818f04e620ec655418f805a09cc0c7846f00da0ab4312883b0f2506b641d81ab806e3aaa0c7c02d04e601b43bf88050c4a20ec0c792a303163594235950c831f01b43bf88050f021de43be9033107648cc3128037055a102c7618cff0fba11d4a0f828d051e2fd20c5c06d0efe20143be90332522416c0d384748313008c178861d276a00640ed9081018903b613d815522660482072c0e501da0d1417f40fd8c3a49f424d84a30aee01461aa866c805b193c64c864f01fa09cc01682ad0b5e01b440c846908de3e4a016c0fd14de09cc919806d0f021de432781890b5e09040c584690f2a1e143b5877d0ad615bc9a582ad0816177c3c8847d031e04e40759277287628c40288003005e00b41918263170208a436487fa831f4d2c205806d0efa177c3c8847d0f021f943ca87790f0a1dac919856b0ade159ca39818f22ea132c0d58a9d24e906ae94591750fda0ab430e8f2903564e7434e82e4835753a47c6418f9f1e00bc3da80e90099062e23680fc83130904036878320c21ec43c087950ef24d2c24592330ace16bc15681690316063c0d58f290992182c17e81ad0a0a3eec8a488191b96008ca488f8b03123ee2282c13d00da1df43cf87850ed630a2264c16900da1e0c83087b10f021e543bc87850ed61df49a5848b246615ac2b782ad081613242f1945f035a14145db8bb51fa637548a488191f9652b47c945058fda122c156840b1f7645241728ba50d2e1a7451a8a9d295a4e745c041ab84821e043ca87790b5e0ab413d861d052e07ec17185051bae188c40c8dd51b86167c49e85d6831f01b43c087790f0a1dac9198567055a102c142818f1e52178ca2f92a904c2000c0ea8345009a03a40d544c9827a01b43c087950ef21df43cf87850ed6178ca2f83a91c962b0c1728e44831f0a64142806d0f0a1dac3be827b0c3a033c0fd85e325520b6c0019277153e451ca6e418b82d2090403687810f2a1de43be879f0f0a1dac91985670316063c150874f19a5063e9198567269601b43be879f0f021de43ca818b02d21e143b5856b0ade102c67b8c8f03161404120827b0c3a063c90b81fb0bce168c1718a3115362a746bc8dd50992370a67bd2330ace01b43be879f0f021de43ca8241031605a43c2876b0532334e0c78c8f9e5204f461447b58fda4e7434e87b498530ea4720418f8a0209ec30e80cf03f6179c16d82e3031e28c454f47b58fda177c98e94b5101d1326017933d24ee133a172c13d22ea1e4426584c9105a1dcc3da880d092e03ac93b8a3100a200b4172822898471fb43be4a7384f64ed2537c64f148f00dc74c491fa9a61872327c64f01fa11bca49464f81fa09cc327846f123d252e93b8dc4835b04e40758a3124d206b249ec27b03f60b1c1fa9214923f01b415685af0c4a47ba3a7c04328e91b5e09983a88c9f11a407e4505827228c2202c625006e3aba1d4c3472642001c089429787ea0b1a07ec29719320a5c2d782ad1a8a09cc03680fd075220647c543a98efa1fb48199291055a182c327939d0c2221ca07ec297006e03f46a28273005601b43c08779009e08843be90332466159c282859f05920b3430f85d704f60ea41e08339080914e630e85378fc6486214bc0fd081e14dc14b8273246601b42b3877d0fda090416691912466159c31282410c7232c41d48cae852f00dc29b80fd055a103c60a824104e61894919806d1852159c3bf8805059a18e49518c2b18460ea414b45378b5e0ab4205853900561f741399233252201b49a5863921b642a4194877d0f0e17bc1038229206620043dd807709ae20cc28381a70a6d06864028803100e1dfc819877900d6416c0d0924e8a7303f401b85af055a103c139862500da1dfc40c88050a7233dc6a08241254618e469e8d43052f1c5c22588cb11e624c410382968a7309cc91985670c4a090429c82cd1ab20ea62cf861f0e9e175a193c3f5059503f614280fd064e540460e8c8f006601e4976878a87071b5c1ed8386864f0a1452380fd050a00dc2d782ad0fba09cc312923300da159c3c2878110321dac3bc8cf714e629bc12085e32552098400181d524ee013466980e90c3a41041a28d1a81fb03f464c80fd2a0106ae5cf904081fb03f40d58285070506ae3128467185103f607e8241050a1c9c2d782ad04e61894919806d0ace1e143c0876b0ef2539c2cf85d70bc64aa4130800303aa0134854832904521ecc41e883511ce17d415f894b123e1d441d48327035624f2a73c6251ab21f763ee94e681fb03f464c9501850a09cc6a294e790b201b207ec28501fa291e13991e9183d03f61208285148e167c13992330ace175c90a81fb057e03f429c4a478b5e0ab4139862500da1df43c090330ef218e46b88a4726b50e0e2f182732a0505fe11f801f15cd00de1c1803702fe526e207927f08d239362318448870700dc0bf80390706020c8d581b9231513ae1ff918a870705fc126803700720604237846d0bda) (q (ReplayFast.packedGroup 6 0x40cc48f41ad8362179c01b8273035a11bc1e98f2907aa2a721e9c505035b09cc0d885e7035a0f4c79483d5827a01c43c087e5082615b47de43d384e606c4036877f100a1df43f690330c4a4d2c919883b1fea119c6aa8475080a3e6a174c01d00c649b403341ad84e606b40d8c5e7005a00dc126801f05d206c4223832500ce29dc01e803b05fe099c1d494d30bb90ea619f810485ff252c16482cf077a41ec9b841b185d200b400f824d0bce00dc20583a908de064453e80e30a0a1f74794827900e21e143be87810f061dac3f287b1082610442b7856b1f823e2c2f1945f267a11f474c8b9f08da3eec265882d0bde144425982ff0a0606c217fc3d107aa0f4c16682ff050a1e722f7c27900e21df43f68427102a1092282c46f04e6141403686250efe201495186c88a0b00dc61443a98bce00dc1d48f290a0a3a6413c8af08a0b35141d4c273075214142f7923300da1df43bf88050b5e182c9a590330fda11d420292a308ce168a2f7c27307521414036877f100a4a8c5be450584e600dc233860b0b5e01b4919934b0efa1dfc81987ed100a33ec23a8e93080b4ccc99487c12072082c41a881d24cd0ea6139840500da48cc312877f100a4a8c9cc85ef00da1df43f690330f0a1dac9a585af1fde1abc2328f9e85d300b400f824d0bce09cc17487710a0a00e40c8832501fe3ca409e80710f0a1e043c1876b0fca418420985672922291c1d482fd08da2bbc046801b03a60764954914723352bbe72191491c89291e016801f04e61dc42f382e90a0a00e41928f29027a01c43c087e50822122c92d83a91c8120562f187810fca1e143b5861123050ea6038877d0f3e1e143b583ab23e60ea2282c50508c21414233877105d209cc2d785e71e5204f403887850efa1e043b590330fda1f9420984110bc635143578f8a8a0b09cc016801f049a29f440a844708f20c9453b8067007a450451e8504902b0ba47e082730bbe54141748d448ee30ba4016801f006e1dc401c83251d311dc63b8846105d2291a3b8c27329a600dc757802d003e0934a488bf505d209cc2f3803719f63a64577844715420c942ee829300ce07fc00a803d00760eac07f82f321ca485483d8e0122a60b341e1812485d309cc2f38bd700da18943bf880525460ba423786c988da3fba174c06d0efe2014951877d0f0a1f5c919856f269602642058bb7027a4b6c2f785f50f2211f424b880d102a1dc417486c9068e134a5dbc06d0efe20143be87ed206648cc2b786252696102c61884750bde1e445db8d1c98633ccc2338f2097af00dc5eb8c2988de18947574bf58bce00dc73d4bd7880a09cc919806d0efe20143be87ed206615bc9a58467013200dc2058cfb08ea507c7498bb789ae1f04994850726e52e9620984111703159c24592048fbb4fcc794479385361f72061c2e10185179e01687930bce526a54ece9f0c423a8a473c15d29c1179e016824d04e648cc2b3827b0c3a179a3c9c273005a012c156801f047e09ec3c9883b2466159c2b781fd03f607640ed8a9d267e51ac46185a911ce426c10490a511d12a76016823f04f609cc54e92330ace07ec036877f100a20ec3c992a30c724b6c312909b1fc63fac7fb8ff507ea5252561c27b081e062430e812924612a763c9827303591e4e13d802d047e007c1398a9d0f2648cc2b3800f064a2b0c578c06d0efa1fb481987850ed64d2c91985af0bc61abca8294eb1f152b0e016801f047e09ec13992330ace07f40e9806d0efa1fb481987850ed64d2c31c86250bde16bc35792a9050a0a5ca878ffc90271c5c1fa95068f2709cca69802d04f600dc3c988131a8a09cc016823f04f6007c0fe81d300da1e143b5863925520a1414b8d5a94df29bc66f4a9f827201c254ec2730f26534c01b802d04f6204c016801f047e09ec0fe81d304e600dc03687850ed64aa41428e99005a08fc13d8297006e18e47584793805a08fc3c94a9b82a2442253bc6a50d42176a282c505246529be1428296946b0fd41674a3188d22bc24a5c2db05be07e249ec3f5232d247ea1c81690f81206621e91ae902708fc00f8447064a4e34033803b02091fee18e835124f91f7614f831c8f6b035c0844543827204f4618402d805a118c2a14697882610442b3848b0d2d1e4e139891e8e9f40e430893328d5f00cc9999329254200c493286ae8d2f008c13d82f102ba52822a1c2730a85193e09e813f18ed150e01681ab183e47a41498461195d132604a866c8357494c0d54383a87249f492c94f0835700b423184c9070606ac6aa802b24ee37721c1c273099200b40d5806d0f021de49a5848b2466159c172877d20661e143eb82ad1e5e35545e58bc7027a00ac5eb9265295e3fd47f582e321360e0c7fb87170a861d7c3ac83d10da60e1a264c02d08c613222f3c567275e17d447545058bea24ba264c241005a09cc036877d0fda48cc2b385050c9e17642c884c90bce1a5c01593331295179e22e802c8993090413992330ace00b432785d90b221414036877d0fda40cc22e84c900564ccc932877d206647342f344c988ba141415684c88c9f1414036877d20660ab421d864f0d2e00ac93b91cd1032371234bccd725a634ea327c43b0a0a01b43be9033055a13240159265239a20642f3cf9f0b4711ac7cc44c9813201b43c087e50ef21df49a592330ad6) (ReplayFast.packedGroup 6 0xb24167870f07c6416216ac61d031f04a49ea4051821a102c028818f05aa0e34861924d00d6122c2b387810ef20b94655438d84ce04a4095813f00460bc41c687eb0ef61dc46268815196914f683e83a4871b104c1c685671d7a397216ac18f00a20434133840b184a0b54861924d00d6122c2b387810ef228e216ac2671069063e028810d01fa06c46618d69031e0884963934927b640443bb8129027e1f8c80284110a7a45c20c7c2d504ce04a40c7405184822074086826703621e7401182f112964ed430e80190ac2159c2c2924d025204ac09f818f018a313c65b8a5d0936014493e4a478256397a3cec1b11aad043607e8267021a291c3ce8e7f15be2b6c126844705920b3c1de82e88f3b007413380fb27ce2d1c5a1823f0f392a76046814b017d291e0868a469513471c9264a4784ce06c45238c791a423d042b684b6948f099c8da891e821b03f4086823f04ce519c00e8a4704ce2bdc57d82c9059e0f8c1f7919901ee0c7410a93b4948f099c1268aa1276904360868a890252055c62e8a4719fd2a2607e810d15122a74086826715b2088456e8c5d26921ddc3f184b695bb0fcc165820f05e20e6c1e1905895b3099ca33818f18b92a761338cff15062a141f994670596083c1788f3707361ba41e1835d10fa51a2544c10d0d9306c47f9410d8482207408681b10d9204a40ab8a4718bd293675b81351c0d1b26086824104ce06c4a33818f18bd04360d8810d030f090440e410d8bde340207ec10d01fa061c79786c9149a3ef2534c567147529365c487fba5fa3f8a364c1b11fae08fc0d892fd200a0574133840f0311061e0d8818728c63cc229cc7df0c01061e0c3824d10390e3604684130822159c2458601024a0bb61c680c4830f06c40c3812902ba01ac3bf8805031b52347df4187849a007413381b1030e2ebc5d982f10c3a4ed438785670032493417680bf025604fc07b8e490ff63f220c3c24d030e06c430e856708264374a464187849a061c09582d4830f093400e8267036214e495182f112964ed438780191caa3fb45ea82ed2872061c0c64539849a14e440240fd81fa043420786c914d2293473f4a878e9e1012526c23f01f600740338a4d00bd29a6755826729f91b26133824d0d9239ec00e80fb0592017c142802900f21e2c3bf87e300d61044094848b229d247e0d88f308d93093440e86c890771e2c81987e328a91b2612682670362519c75640fd821a099c36480fd1a9634845418a85047e0bc430e93b50e1e159c00c8a3b249a3594094812b027e0bb49a38ceb1aba03dca1c818d831a0c7207ecd1d049a03f440ec5810c3903f612681b101fa0b56a8d924c81fb2a245438129025604fc6768d5f01fa0b52364c10d04ce1b2467f8d2105e244aa364c01d04ce09343648cf314d2299c07d879d80be43c416746c98362099c126861d276a160400b942b1a01043608686c90f3a3ca463c8d2116822d1440e479d8d920434133883b0f3a327c48f8a47a49a4f6c2b382210c39247e64f819f025204ac0c78e4728d20244876479d84ce247c523812b027e1e746268cb505e22052523d24d00d6159c3be87810efe40cc3bc880525b63af42b58cb4923f06c46618bff1802207241dc6c9021a099c0d8840b184a35a441a924d00d6430c2b3878109161de4172483585e204ac09f8ceb1aba2056a3494390dfa41f408e46c9821a06c43648f29102a518c5a58c7b169220763ce914b17752056a318d228f3b06842f384748d93099c0d88241127a18742b3858108261f9440386c9249a04a40c78ca1199614d423a46c9848218742b384130fd61e1c2c0802305e207e400b801903622a24035812902564e3416782c9017e33b41f180912625179e0d1838583524dda086c26708160e142f38c791cfe2d1c5a18d2116822d145dd877f0fc601ac09486c90442043497b92931c411b26209856700462e940fe81d90d91179e1c28267036209042f38cf31d02314456c8add17760b242b6877f050a1044035935b091604a407192068bcf347413391b50bcd1b2643e83e9059d1abe26c87908bcf099c0118241129606c45a68b4b18f62d245dd877f0fc601ac20981290ace2e940fe913301c603d40ec935b22de0a141f482c68adb1f843f590330ef615aa1c2c26705e2179c1c28cff18ba2be457a8bbb0efe1f8c03584130252159c326438585e2099c0d881571e6e0fcc1cd87610d5e1bcc37e856d0d9a3094542864d27520b3c165808f04620e122b6c56d193e3f1c0c7877104421ddc9ed87e3026a1044723848b05a915b60ab82f10d92159c20987eb0fca1dec40384750ada1dc60c7822126911b263268caa8d5f099c6618bff180235a4326856725622eea2f3c2f104ce06c412081fb0ace160420987e10fd640cc3bd85e70bde2c0462f8afd22b517be120825a8bcf09040d8825b1a0115be01581cba49e11d403b80e30a42072a2b6ccb50a5e331a2b5c02b26924ad403c45058cba129a259c28504420b1a086c02b009e1dec97b810d0222096440043d58eea413a086c02b25ee013c0869124836306b42318273107600b40d6946b07aa09cc0d885e7096604f403887850efa1e043b590330fda1f9420984110a0a3e6c2f186ae8a0b06c46aa44b39a423c942f1806d24664d2c3c2877d0ed640cc3f686ae87ab00dc0d88eaa87a7))))) (q (q (q (ReplayFast.packedGroup 6 0x4a40cf81b10816072c20880a1155a2ac45218de91076137c23a937d100e0e347a1c7792691028601580a094870fcc0e584110916290c0d8863d1bf13d061828106847b08f4118831c9d0305ec1a894da8d9309bc74040ef806216bc0d886c9047e03bc92685670c3a334a077c40f04ce04a40778c008d931b243ce8267006216bc7a0485b82d6216c9d04f4185ca334a751cea3027a052475b4ea39d0204fc79d47b598be04f463d47719e5204f475042e58362102c3da8771249a01ac86185670f02122c3bc82e519591dc61788023036204a475187710eee1f8c79bc4130822159c24594a09d47317c09f8cb68f6b0bc40d8840f02ba1a5c0c487eb044208f43c3877b269201ac62f812b189e50e43da94688d9300c43ce826719a6193601185af0362103c0ab83f31e6e0bc407781890ec20e6c11082310d9a19343648fbf1d4632b47f2808d27b604d472a4ea3817e031434684a70dfe19742a5951f10fa0f240e646c982ae0fcc178839b0ec206c434b87eb0ef61dc452e8ca10a8e073422a83c510f9193620785af02ae03bc17883f3036232b40e592190c9912de87181cc81df08fc0c44031896e03bc0188ddd15d63f8a25bc6c901de00c425b8ea304ce3cfc2b3924d1e8204e47554f419b1204f49e38daa9e7f099c3014ea3896e34f41378f2e9c0f3d0c3178f349b5b09bc6d54d41a37e104a69ec15b07e609fc37e83a51d7a07b4a3346c981de1b22691c5ff147a177267fc6f1031d03be077803119ef09f46654ced8a86050c6284ccb848216049d7939698530b1c57ac30515e92f8e0fd913317c5063e300818f09f92abe1378f3488ff11d44028803100e1f8c3bc920b08261044a5a867f091a144a077c031036203bc126879d08fe2abc223806d0efa1e043f687e50826159c2ec8591266611747ce4aaf849a099c16482cf077a111c033833707a211e429080e314ee06c45578c2902724e12614c447049a0b2416783bd00ce0cdc9f38a7715fe30a2557caaf1853454c81e447f8f3a06c46148ccb1f7e06c486d85611d5a14ac23f4ccb83623efc0188b4103622bac6698ccb1fc9334e0d88c00999700c4077879d04ce30a412681b10816323c861806b09161df43bf9033100a11d42908ead0a6a3fec14b944f050a39540b5807a991f2d04626c1b102723ab2614c0ef0f3a06c46148fbf03621584a598f9c986306c47df4c2984ce09340d89467180309bc79840ef836232b401880ef0f3a2ffe01581b1168249dc7564bf5955a374c558818a81df00c4077879d033e06c41568cad00da4d2c3c087e5082619fc3bc877d08164a44015934906522fd4981949e97eb2ab4558938281df00c4077879c97af2d145758bb782863cea5a2cdad029237a257ccc3d15d632da077cb450362102c1568bb7249a430c035877d0f0240cc3bc8af901de2eee1378c7a81df01ac3c087790efa19fc0774bb783622edc63d814318792ede0d8840b00562e940a18b4916962edc20880a181460284927935b0eee094c0064bb78fc62eea5d2c1b116fb09bc6d64b4583622d145be40ef80564f6c927949f01de4c0a5bec06b0f021de43be9033195a2f4c5e7915a839700ac3f087eb0fca40cc3bd880703952d160d88cad07e6099c0d88b4117a62f3c5dd82410fc60b1c208828501464d6a5a0c1b11bbd2bee051841095f330f45568ab122b52bde01f843d2221014629090da806300c402884b780da1e043f2827d096d2bd618182aa95e347347f74aef8bd641121c6c329005621cc03b820707192b7e046814b02492b768a18cb30a5232ea56dd08b02412b6618c82aa9543093413f94669473151c42cd3a508f1214e29490da90730564a224835827e05246794819827e2056926856723f9203e0a493230f351ee60ab83f303a11e6e36c91128d0b4e7441c860d296914e693e9439078a14e22c2c44b0bb914e675e87df0bfd021613f938e806301440d880850f3a00c47f9418d81f65182018c01d036209340188447064a206494d8067007a3e7475680ff051a01b47f2877d027e1fb492693330ace4552018c1b100da4d2c3bf8031100a06340d885391f3a3efc2b0c06d0f021f94209877f100a1df43f6903326962a1c23a4539887e4a6c7564031849a06c424580891d5a3efc03687810fca104c33f877f100a1df43f6903309aa02640d892a30062203c994847f9f3a11947f6428f87760b32146c47914ee151423086852281031e2f49504811300749b4408580a206c420582ad010a2ffc6008d6919864a44036802b0efa1e049a587790fca4d2420983290cfe4c0c3b18859018e0a34147408580a21e740868241004602640d8840b055a4a44036802b01c61e143be878126961dac3bc87e509164d2420994a9065219fc17893030ec6021423f80c7018214e424b84d50b0a03cc0cf8163021615840444585855a1e6c2b0c7b90452081c42c453986524c0c40888310f7215c4114855b040e097a147c28f2081062e036818b27050e3606483b5213104360d88cac81fb0ffc163405184de099c07e810d00a20e342b08d210b0a31e4544801d16862d1c095813f0a72388479c8029006649f4a1c8f25078a10f498c458584ce00ac5448539825204ac09f8e211e7249f4a1c83c50a72214c2b38f3f082643249324561a8c60e3648f805181fa099c028823f05e2) (ReplayFast.packedGroup 6 0x2ede2f487850efa1dac3f6825f000644d206ac0d509792d3611f81910532332a4a5c01f12952d0667b951c95ff00e414e8083077e0b32523c12f1c3d03be23180ee8ec304fc523424f888e49fa077caff01de3afc234840f17ea49fa077d27f081e532c077826715fe2d341f98bff03620934162829917aa00e40c08191003e252c81840ef849e2ffc0d880ee849f49fc20794cb15fe2d341f9824f04ce0934162829902b61d845ff8039030206c40c88bd52061093e93f840f29962ffc0d8846f1ff22edc57f8b4d07e62ffc01c818124fe06c40bc83ad29862d04041805b05c20a645ea824e976f11b45ff81b11caa377c205812f00e21df42f494a4969b06c45ff8b4d180203ba5a2cb45028a2eda5a6cbff00722bfc0c0927f0362103c0c8801f047e03e423484491ae6099c4a58bd70532093c1378b4c9ae7103c57f91a117fe06c42378ff903622ffc01c8e551e6204cc1a39163075601c400382850efa020c3cf90ae875b05e41d64cfd8cae42c2603c05b180d332e01c808303720b32627c3ff0a9207425d9cd73026605246be4aff8362313c14c829d1996064400f823f176603dc07f8aff04ce252c5ea831c9767332c0d88fbf1766332c0d8846d1bbe43dc3bf8fed189b20149514bb399962ab2581d03b251d2bfe2348ccb189e0a7414c927f0362103c224824d207644dc07f8aff16062ebc5d9831c9607332c0d8846d18992bfe57f8b03063933b63f18d40999749fc2078ccb08d22fd2665cc4f24fe103c13e8ced1996532a676c27d003e252c0c8829d053228c481d80ff0b020bf418e4cd38a7e2d22647c27f1469313e93f840f08d22fd46278267059131ee09f8da8989f2ffc23681b11d5a3efc626d0db0a563fb25ffc46924fe103ca318448864f09fc1934bf5849a11225ebc039010606e41624ba5824e04840a6835896fb04e45444b4b8dfa53da5a4c6f123f11bee37a94f68dd71bac37d4b4182aa0242323c5310c8d2be62998fc4958704e4558c13f1b99297632d9094866f00e404182cd01a20cdc0824a5982ae0bc41cd45438a8633b46164835906a33f409e8d1e915f126c04780c090270bc40d347e9912a1ce4453453d825204e409f812b186a326c62382f10dfa50e429e94688f3b1e2c3c687e30ef215be8c7841288b3326c5758c34834f008c79b40a1806202843ce81a70fd215ba08bc113022e001c22c82628fd301b43c087e508261df43f681b128d61ed47ce456f806202843ce81a70362031c3f4856f00d91fa603687810fca104c2d7840f003e08fc2df85b111962344224842d05ee445c07c8567292216bc2df85b10b7a234446986a5213641c40ff83ff210a1e4c16647b58b624cca2b7cff90efe20147df8ead25460b962358fec834f1e7405081a7036211840638ff885670acc09981491cbd0ace71181351e75069e3ce81a7014200c40d8806d0f021de43f2841305662be401880a1034e1e740d882b300da1e043f284130efa40cc17280c70ade1ed46508ea11fba00ac932846b1fa11ed6036877f100a16fc9ed94a318bd15be0d882e5013201b43c087790efa40cc0cf856f19422ec45d69291071a4d22172c09900da1e043f2841305ca04f40a48cb717da2fac9c1464d8056492a159c1b105661fa403687810fca104c1728fbf028615be03687810fca104c3be87ed036218ac32642e580da1e043bc88af18f50ace0d8806d0f021f94209809905660b942b780c700da1e043f284130efa1fb4326c5bf0b624f6c9998cc908ce32522b7c06d0f021de445787b485cb06c42d7840f02b20b940998453112d0b9603687810fca104c3bc877d0fda16fc2d893492666297452d8c4f034a3252159cb49169631ec0c58f28834b05640d241a7814200c43ce82b305ca069ca3585af047e2b0c13d81b10c9a362c6e3803300da1df4819845f1561069e2d7823f158609ec0d881a71026362c2b7813f1bd1204e13d864d989a069a2b7c1b11b16374c03690d710250b96a8582b38f3a09ec01885af036215bc17282b28adf1e7405081b10ade19345f98cb7252253e4051934a8c9b02843ce864d168115be01880a10f3a15bc1f9827b0362056c2a3846114b2332427c848b08221f843f6816f08ba3252326c3f304f606c40ab8a59195915be13d81b100da19343c087790fca104c2b78af995f222be015918e8adf06c403687810efe20143bc877d20660fcc0ad8cad0ade3efa3f4cbf5187903be6ef8bf31fc902860778267006206c4050879d0fd2323c60081a783622d045758fe500d61df481981b1034e3ab40d88fbf28d63e74019845f24ca3fb20d3d24d0ace06c4035877d0efe201411f81fb05c6033c3c08795206616bc23a85bf0b7a3ab45be8395058e0a1403d8079034e22ba5bed33512d21bd485b4ab1a4ca37c2409c1b108ea18ac951863d0a4237dc6f888131bf12ab60d88eac8fd3028413381b129fa3002050c0ef006206c43ce80a105672ffc65640a1836232b405094f919a5028608681b1056602845eb802b02522e940a18f290a8e1fa427c40a183622df409481430142072c1ff883b8c7a3cd2050c40b01421042159c1b110760acc5a08aeb1fc90ace094826707e606c4556812f1caa2ac42b384130fc21fac819877b05652ac69db83f3019e3efc2a3810703a12ab66e98547148712dc0e8483b87e6)) (q (ReplayFast.packedGroup 6 0x3d649d98e2888b3108c22c912703563d7222cc15d04f61e043bc834585e2008c017904f009a0884071824984924ed2148c2410b0e1872130cf29055a03a20d5d0f921ce161c22840e98bd200bc137910b0f0a1df43c0876b0fda1de4a2f8889273a013434e859701d24104148834504c106160c285e9005a06ac13d8459005e4c043f1847a88b318ac1568625092106ae0c2802d01de11640d5827b005e125c97d90c108f5125e13d802f08f61f843f587ed0ef622240278fc70442207223dc2f1082610444098567091604a48ff94ae835717a40d581b1081a2eb45d884c525f506ae0d58fc888b309ec61886fd272e1a5c3f087ed11123ef20c2c185005a03bc23d862b25fa06ac22c930104ce09bc3bf8f3b1e7201ac9cb812909a24fc2248c02f081a4b6c4028803100e1f8c3f687790822104c9ce9435009e124434e80f1296a4c0c427447b830a17a4017802d013210340778f2903564c9497790c300d649343be87810cfe1fb43bc87e511124e7498e869d0b2a52d423d4185805a061431584d50bd2026420680ef03564c043bf87e30f9a01ac2088413025619fc23e8497101a204441885710c921564269949d273906160d88f29030a13540168099081a133c8a290c300d649343be867f0fda22249ce931d0b2a11ee849847a899f3ca4207842301de054c09e826f089625d20c2c18509aa099c22cc06d0efe4c020c2cf290362099c0168099030a451413e85e9081a2eb45d88e492216458c861924d0efa075c33f84cf0f2106160d885e9005a50e40c28423257249f41e283590cc612fc42f81531e52099c206827d1fa21dc488588a711361df42878790832f0cc4a60402d805a03bc5ff819718aa30d409c8ac3190206b4650845927aa09f430480ef193e18a46524ac381de327c21192cd0c4232820cbcbff005a108c077802f180e06ac93c8197111209f43f7877f0fc62b0c0358ced0dfa1f72561cd7d158601aa6becd8523c63a6a603c02f17fe00b40778cff180e374444487f50ef652da67fc4231d0a3a7c96686211d41301e94b8fbc898b1df43c087ed0f221de43f284c497ff00b41278bff005e00b46038cf71ba609cc03687810ef252da603d2d317ff00b474c4b5ba3f601322d2c581227900b62d280ef16b600b45ebc62b19552dbe97e862b196900b6077802d0c562dbc9698ddc976f1bf46764b6f8c563b046c4827d169a2bac23a862f1d6a148467f8ec496b716945ad80ef005a33dc6564b5b81de00b40178b5b24ee33dc6ef4b5b9b0e03bc0168ead0c5e2bac13e93971d4e1bc47584b4d900a201c3bf87e30ef201ac20880a328692a7e3788a2584fa162c30045a5944a2a7c2d24b418c4a18ac6614b0388464b322d2c0ef186e43dc3bf88050b492bfe3128cac953f4b4c3158ddd25a633dc3128dde927b09ec49e4a25944a18947564a258c56108c0778cf7259a3a2a473d2db194d169607792a3299910662bf8418863709fc2bf946e849f03bc64c41979d4249dc6e94191805e4b620c0c32b045103fe5198823281d03be237819717ba03fc0cb80ef08de06045b9824e81ff11b418d8039199616940cb8191047e11bc75780ff1fde4a8c402877f21ee37822d2c19708de118c7e0431b9afa065e0cb8a250b4a2f5411f831b007250ac0cb865d0cb6194418a91db04fa162c91184ab22660fcc37e94c306ba4d8a2d2c5a508e6065c234823f003e03bc01c8ae728c62dba2d2c19724fe16942218ba08b4b065c077846316b50c6e0c8823f0b4a065c184831b020a239c5ea8a25a4fe065c2d284430c4a2e822d2ce23032f065c5128181832211a401c942b05ee060411f801f24fe11bca128c0722d60a640ec91070b4a54649a84a25832e03bc5af824f832200e40c08b4d2061065e93f8a25007210e4a128197049e28c63158f9a944b065c12784730c4a2894315823f14622d045eb4a25a4fe03bc21f94631e9d065e1278039153e50940cb833788e62ffc755419780722a7c665823f0322289423680ff81ee03fc19b808315fe065a512c24f153e2894315846d007250947f54a25849e289454f840d08e61404951880510061dfc87b85e914664a2c3158039284a08fc0c88df31afe379c8ed827d0b1636a494281fa953f093c2398a25153e2c0c11f80ef08da28c4a318f7a9607108c239927f01de112467b8f68953f093c239823f01de2a7c7468b0328c628c2581c24f08e62d0254fc24f08e608fc0778a9f1462518c7b44a9f849e4a8c402877f21ee11cc0778b411b792896312824fa4fe093c512843908c63e2a512c24f08c603bc2348f4491cf476c13e858b017607ea127c24f08c611b47dd4337847e2c0a127c4631d3239342c9824f0072118ca128501047e007c0c8846f066e099c139826f1f7e3ca42c58c8f019e18740fe8fc30aaa0414842870b0a5a0c4c3918a24866f093c2318e4d066e239c3be80ff1c8204ac03840ff832203fc07b80391996007c94448e78bd2103494591751c82239c7dc4337847e06446e58a9f176e0a1419b4e4d849e00e423194251f79093e211927f049e16bc726424f81de3d541278f669e6f0d0ca6b4e2381de2d8a6d4c27f169648942aa4d7d81de35ce2378f6a9997008487f4bff8c563a62581c299053a2c0a473c4a111ce0e0a5fac12f1c812f5e2348fb0873b0e741cd86fd02c1) (q (ReplayFast.packedGroup 6 0x239e13f932c916305f4093485b85ba0b6c37e815b074515ae291942c835b009c87f410b821606b42b5481180b2014c00d46818dfa06ba1b5c129249906b61b58bbf092e06b2327d24d00da04a499a449785024f1a1b5c81115da509c96d8aec835f15fc2ff41ad82160ab4185830108022bb41868b3707ae06b40d78469054623c43198467050e2a2a0d7c10b15da0f5c408813d00de1dfc40281af2546193a0d7c2ad061a0c2c15181af14e106b60858aed166e0f5c156885b06160c04200830d05be0b6c1b5801f27760a8c0d688f10bfa07fc1238641050e2a0a1b5c10b15da2cdc1eb82ad10b60c2c180840105ba0b6c0d688fd120e17f448e868106d62044037877d0f021dfc3f68779100a042c320863315da17b415692a3092e413ca53939c892f125c2358a54915700ac9d6485b966e042c5768811055a0c2c180840107ae237a408c26b02151eb601382811061165e1408581227515ae31d8bd0873b00e487f41af850e23c20d6c2dd05b6044e47e890706da248a085cb19035e2bb40858a79073a044c095806f035a05ac3be903300ee00a49dc41ad822605ac0959069149d044e0d6839d00662b1c16e82e10ece04a4037877d2066044a1cec267073a09cc3e78a5a873b06842b584750bce01aa0d6cac7035a1d9c0948a4f05ba0b844089068835b06b43be839d0ece04a4427806e873b1f3c13d826722162af20d6d033035a239c03b41ad835a007c2ca41ad805211cc5cc8ccb035a2d52089c81100ed042e57681af1632165c53c812b02d6042c3e7826704fe01bc3be90330f3e01dc0008113068e2cda085c12b02d641a442d830b061e042c0c982dd05b6222c4588347148209fc0ae839d11560f441fa825514c214d43d6485b94f204ac035877d20661e7c42d8bbe91cf2b1c0b494988b2f06bc576859706160c3c16e82e1158e049c0b4819b08d643dc3be903314f201ec1498bd8913709bc063459785ba165c44d927d158d226e16e82e114c62a343b3812902aa049c549816904de01bc3be90330f8201ec54c829308ce2ad2427c2670f9d20c616f82db0b16080240ec27d0f9d20460b48126901b0b7c16d92948ad71df43c090330ef215aa3e7c23f129506be0d78aec8ee304a4097876715711b2621b8418835f2c640d7846f0d9211b45fd46c988d211cc01a864f88da2e320d7c1af158e04ac035877f189906be58c81af0b2f4bf45df41af81de0b74170927d0ece049c0b48aa3025214ac03587830f6206bc0758a4e8b2b0b7c170919e8a7b00e46654539921a24041b0891a892f28fc3198a5e8183030419880c488f709bc8c4445984fe09042c09397073207ea1a6c77d25f50cde0468355290d093e24582d28233189408c41a7886e502208cc02d297503a67e685271fa900b6077803518ae00d4016842301de03a408c81a70c5618942488ec0834f00d420780ef19fd04660748035005a026408c8185052209cc13391ad0d91046601a8e9881d300d4074833701d200d40168119034e0d341278459030e3a3222cc18704ce16bc017840d16022bf475b824108f617a423f861d0fc2159c3c884d92499069e08c80e9006a00b404c834d030a099c0ae946305e20d14746916d034d0d3608c80e9006a0d340164185805e06121a6c24f28c61b22127c02f0132061620690a900da1df43c0877f0fda1de4402939d263a013423a860d01960ca43c880f30902140c3cc88170969046631280e9806a00b420684230c1603bc74281ad1d42008c13e80e91d3e11341308593111227ec3f7826f0fc6486c79488130d2e054474d84c71bfd03a601a8e85035a518c7504035806a03a4016842301de04640c286250c561244661418581de448c312824f11ce20143bf818504ce46b2127ccb725b620143bf818505222eea0c2c06f0522193a08cc0e9049d00d622c818501d203bc5b7842301de1164226818501d200b4206860b1492291464d8c81193e04fc01181ad0b26328413e82610bd227ec4d4826f1e52054462384c724361e4440087ef0fc21ea489a92350822104c00080350ad2179408c834d208911660c280e9005a093c0778459190a04fc96d88050efe01bc1398c89030e09bc63844598482008c211860b01de4bf40d68cb704fa16040fe81db03b216b489e418581de11640c280e9092e00b413380e901de2d0429c853d02ba1bf417883a507ea18ac3178cc68a7b18ac63c453986be18ac547450f8fc6204a24bc49709a718ac6434497a1b614d4295862b1682331c6698cbc88b303a40c2946301de2bfa0c2c0e9005a108c30580ef1902008c0c2844d193e06b42c98ca104fa09844fd826f1e52057429e89a884c341d4883908503f9061601180ef048206c46508b8904fa1604794853903fa09bca778c4681d300b4130818525fa18ac07484591fc503a60168185004a108c07782ad092e15fc20e80e909a351c43e7449784c24bf424b86251fc9133ea318490892f0614891802c830b09840c28497098b18ac7b3449784c20614a3186251ed1116621180ef255909860c2802d01de098421182ad04fa03a4794818708b212462c5916488b33d6c44487ef0fea1dfc3bd92fb068a05747ab4261830a00b413080ef08b212447ae8fc905224bec7eb877d0fda2222248c5e9081a449c3be87ed0f22222424882911f7912467ab8a33098e) (ReplayFast.packedGroup 6 0x30162058a3292e7124c99c42018b1a25cc336869504012ffe21a8c908edb0b5c16c876c97f714c489492da97ef4f2470093dd19cd2f9e1a38e3093cf16e44f349e58b8622062db85bd13c910c625c801b0862037c25e485190a222025ddcf35068e399a147c35707860a3a415c34910552ec698d8a87a87e49343bf8a8728b92ebe1c6804c975b46cc999457f804a15fa5ccc12b10ba1df49ba4b93877e100a5bcd229205e280256bc14521b1254e01792d6814f01348e48776814b029405180a6814b254c0528990950f1df43f6903315722a1a560c48502492a6698d81352711298e9a690d0865f0b6c197831c88731d2c8564433807e10e401091a900c64224812843283474a8c96f926481fb03f43be8b9314c503f659c8b3500d601b41338ac10f1a201c5bc90390f8211d43fa8ad7050a068c3bd8ecd1cf6413c54c822101fa3cd2560c77915820ae48274b79805e109c9ce878d100e40e43e084750c222de25c9c77d0efe40cc40289930f8211d45bccf330a162dce2358f2c95831de482787f1273a012c59c8b3515821dfc5b7c5b922b92b0663a87f1273a1f94039847308463b34827806d04e63cc456094011e312b0620985b50061297e1378ac08e6b1cd452f4831804e20c201ac19f00692dae31d947e96d318ec7894b65833e51ea582c53116092d56206921a96a3023494c477182721dc2070c03b01c12d0e13e939695d3042c5744b41817e2eba593d2fd26011fde2f487f7111115be3bc87e50add2c86046929906ed1ebe3d7806a883f00842c38247083e07ec9429104961b122c5224b09804a1284a1c9083037645f2202d0330fda101257fc16926552b5e01587f50ef61e3c9fc4a41899a538c520877d0a162b5a579d0330f2200149324ad1881a4cf2561c13502d645841a64ac184e609ac7674abda5d2386255cc77d0f021fb43f29333156b16c42094aa7807e40da54cc63d22b52a4e0d894968d93122c3644a91851647c2547c6670caa12aa546c4a1004a4e52541c44121f129c622394fe94d7124c0a2933722fd299e85f932894c71fb49944a61802200540314a15a8da1cc439c872b1429297e39487331421296e76a8ef90926365a52bc2c1066a52fa52ac02b2701294e946878a9493054c27c4a45956e20ac3c392fa8ab7156c8e94a41a1964314a7142ed85da50ca51fc343261d28de13b828723d1263e20584c7131d285e336849d0911264e3c587ef0e9d263e3c8877d26350a563be9033232a0a524c6c349100124760be932a8d0f1a1c35e48c9842e158e2b185a885db057404682ed24f9022625080888f8b00748bc80fb285608fc8c9450581de00c21bbc4a9011a520c2538377003e454c28280f7230a0c72282c4a9011a1f14a349378894f194428243778cd6196425343658b1650da1b1c37706ca23244c68363131d23261ba83691325231646288c9141e1ce451448c98e6e1d2450b48c58e8e1d143988a129163008c1788200907720ec7f485231f8520ee29285291f7120367f88fbb0a5e3f823e7c3171e811f0e13980c68f6b3cd431e8e068f532bcc09f81391bcd1c5e00f926b00c91b5e099838584ea01c20d0d06903420e1423a439f8d0e1aea15bc8c9056e23121b5c26b27790d263d487c322610b7e21c8348822b042c05f8037022a02fc312863716e614f46024115821602fc01b8115017e18e431b8b790a7a302a08ac10b017e00dc08a8a6b0a7a18dc5414115821602fc01b82df022a0dac402853d15820e743da8b65282e2da208ac0bf021600dc16f827325da1e2c89387850efa1dac3cf871700ee01ec36b800100560a1408a84eb14a60e7c520471782e611ac5b4853d804e090440642df85be20141b5d2ed017d0b7e08583ff017e00dc2f68665061a0c2c18082df061e0b6c23a86370a422dac013827306d62f9ca0b8bf70f6a1c5c5689119026a09ec03787cf03f21e0452b82211e850dae05f827302160b6c170935f073a2a9c5688be508d62fda05fc53d017e2d7a0e5c01d20b902fe5e880bf23fa159c1b58bd1017e09f40858bd1017e0e6c0e583ff0b02159c20987eb0f0e01b4137883b1685072e0858bd1017e0e6c2b382dd05b620740618413249a0d945a18a410c56072c5a8846f14cd216e3a3819887370b7416d83f304fe0e6a3dac2dd05c222c2061c27d048216040fd40bf817e293c58c864317a2216c135806d26961e0424587790186400c8f58be08187008c3da8a370185216e2b382d08f6b0b7c16d802303fd165613580c6817f007c05f439d829e1d9a05fc0bf073a29e205fc53d0216196433582db05c2165407d80bf01860564253459597a2165408582df05b60a0442d82010ace104c3f58787243e2a445758b208b2b2f4448e85950f6a2a443208aa68f6b1ed451f89ed0efa40cc81c8b930c822c3251fcb090c822d0a3dac7b502860a1c58447b5a49a01ac3be87ed050e2c343da8b26923b0b7c16d858125492406077949691fb2434480836d128114f65e880270a7a24741868073061e484451f8831861a0c0441888fd04fa094251fc43726892476013891c9297242447f8361123123462db85c311a10b1615582c48a7b14f453c491da42223f402b8cca8a7b009c16f82e10a7a006c0148bd1149e2474854822111f92476133883091fb0b7c16d858b03fd15fe2bf84370839)))) (q (q (ReplayFast.packedGroup 6 0x4fc24dad0ab132f040c198842d19fd25de474836f12251ac6103937a8303223444c88911146081c0c0832b0cea1ac24abc02d18a5247e09981491cb91cae47b890d04aa2392384c1451b451c164bb899706e226d22eed1451e51176e7948fc7026e391a081c5dd0d12004c17981030bb6409c38281c512ad1c162ee86510d120bcc16d83310bb6040c00989e707d208f43828a61020d1c1616d928506ae004c2ee86510d1e1a2434982f30206176c4f381b907d20c8c021823d07fe409c877865301c6047c48f903d0e12297415f860113921cac3828bc4939300c44e44a5d83b20b24505c1f100351c2638f829b059209f4384491f85b61774328869305e61a2494280130206176c4f381b907d20c8c11e83ff08f21954071803d0432247c007827d0e1230224f3d02712af1ea444b47059bea3cd480d8d892011040e00983570662176c8138197038a040c077823f14c2064c0908e9e8bbb0cc42ee82f507fe485487281c503720fa405780b900260d5c9428705223a09f42ed82f527ee255c0ec823103fa49ec10c82c892af0cbc1918a5d181a2fa45698703026a1caa382c3310bba0bd41ff92150bb60d5c87281b927ee0fa405780b90026282c38289e7057e0b04726832317d22b4c09a89569c9b076410c927b03f9279e2ee83ff06620bd490a85db0372071423c80fb07d2004c94280e30e12302435289e68e130b6c351832f047a010c16482670e1130262ed861f05b627c4604823d06460b24021870983e643bc3844c09981a30243178baa8e1300c43848c869417177487281c5126f4a1427c45dd8662282c08445db848217742ed81f31d4114564a189370a2a22e2505c33105ea282c1ab927d21ca004c9428e4d1d3f381444b4e4d86623a7c11f8e4d0bb63a8610d82c89d3f1aec9f6875709f5393611f8a7705b607cc17485dd07d61aea702ce4d1c4204f47024e4d826604ac73f4be79c6204cc78d4a0b97ce282a724c5810bb9282e1ab90e526e20cc417a8a0b112d19e67248371133a261433c89629c9325844b6897f0cf3081c33c4e0793961cc44e7472b9c0e1d0439589c09c0f272c3a289be935b26944d684dd134d25c61a38970932b26544d589af0e622eea5f3c33117ce08fc0844be780262f9c53b8bcc9afb03bc0844be786620b6c1f582f505d249425e2cf1b17ce25c61378970939338c47b881371e35004e2d7909b002525a64d6899506e225d24b3c9690b8616dc4b3496992d216e44e44193877e064a517cfe904de35f2516c51f05323cb24f3c359064526a635394c905322f1248fc6a5043a0c8c2d483e9007e4db2468c9650b7626a2216c05513cd0cbe35183c106450bfe19882f50ca20b6c52881b920f6076448f4013885a0bfc164801303e64d64197442d865e0bfc10d88d0865f0bfc197821b085a256210dc3bd0d4a086c191442d865e0bfc2d7833105b610b446988f98b722522216c6a50f2641b2197c35712260cbc21688f911d1064e092819294170efc1f493f727e123e612a88f893cf0714084442d85fe004c2d781e303e609f44e189df12b2279c1ac8cff00aa10b42d5846f0091279e009835714160cc48558a2f06e63cc431a8f3507fe0412197c01321ca1a4c4a342ff847e49440f6801306620b6c1f4902b26ad004e2d78357250a0cc416d856700260b0c11f823105fe07141f481b9037e0ffc815832f14ba532439089e70d4e194460185bd1459300e4b7844e945b16bc22e84531c0e476c38042ff802608fc92840138ace4a144b78c030ace16bc00981e312b20bfc67f835900aa10b4024846308990bfe51692c2802728b417f80130046247a17fc56703fa07645168e4926e20c5417f4e498ace0b6c83d86a512b1388e0a18bb29c330cc416d82f5020e194481881d927d1381e4a68e07122624fc4a783730e5a3cd2703c51f053225fc4ce83711e59300e49685c1119528b60df81b907d2159c1ab833112b21a94191821b03b2087416481f106b2006c09189e985ea195c04b49e78b6224aa4d0c999133a1ccc4d049e5938a266c1b8897a86b3085c1ac495993ca27a44f38a2c8e134a440508d3086b3087467f435787760cc416d895906ae0d6432d870922a641f2434c4e309c224ca33cc1810ce221a230bc6790bea185c904470986620eec1ac865305ea1c2467f486990d21aaa1dbc32b076d26de10c8cfe92af2fa46018957168d256670390e492af09e436d898086af38641dd910906ad0a6614c8957136e14544e049578a1a142c4dc429992b2255c284895e8087010c14c808281fb347479080fd18e9386619883bb05ea381e32983589bff374c44e84dd1131374e452893509be25026d4cda91dbe18947694da98c76189c7af4d898db6051c24989b49afb25e44c084dd12ed247e19882f502061a4c9f4470983b21c2211bc91f1e31084619882db063a08dc3e7820d8422083467fc0b92831334e0a292ca999712bca0692b2976304d45d84cc38982148c4b9443388ca10ca36ac6d52225327e2f492bc993740d49324c55a45e4992626c60d273930c635b906b0d0617fa605c17125551f6e78c844518e91c463f087e520661fb440386ad8f824ca42858474871b40cc3bc838d009d12e6224806687c31f6c1f040dd81ba12e409343b78c261cc41db86ad10f61c42603c6f125a213f42458129287d) (ReplayFast.packedGroup 6 0x25741d9405584da064c27f815f04960acc1df832f06ae4a143228055134217d4396810313791916339867f13650e9e449872b1146021e1d988a680ab092c27f818103260e9c02a80868beb17d44e7408789fe057c942819309f60604133824b05660cc407182e3020a0fb404345f5926e26fc1d989ca810f39646f18fe9010e49148bf43a789fe057c94284fb04960acc198810907da37fc7f4405583c6057c67f8055112d09b60c98331030207cc27f815f04960acc1df8315065e4a1416d868905ea07c40f181e70d76440484d810914fa0e9c06a829904d90e9e1df851f19fe4dbc02a8667270e1762136c4fb1fc233fc02a89ac8327060427f815f04960acc152832f00260d5c0e284070e4e1d5c4489285074e07cc0c9826d138e26c44e190a112ba21ea136c3a703e6064c45390a110fe219498b88a28327267c4e7898b138a272c36386130e1a21fc4329316830313fc0af824b054a0cbc00983570302159c13689790d62064c0e284070c021c9c49c8a5f1306184c85085f510a219120c9d2850e0a25e427d8193127213744b88e0e9273267c12a89808d63092c27f815f0026060413682690d610ece39983b28d63092c27f815f111d19e61358ecc86e322944538729114509b67668567111e09b43008f30830313fc0af824b054a004c1ab81811d9a0dc40f6826b130a25b21b8c99b131209544bd418189fe057c12582b3065e0d5c942833113ca1c1434982f50cf207141f694d9032648541b88939030228ba33cc35703da092c27f815f0cf225a42e7c5cf213519e60098407250a0d5c12584ff02be1c14152895d0cf10dc64ce89cb06e225fa33cc9790cf2272c4b586b1130119e6393867912c6261615a896092c70dc4157896292f326144c5837112d9257633a867b139521ee43d86aa8d630abc35849518656278a1dbc891114e1cac446889f0b7a0eda49cc4dd1fd21cb639e872d139924de4df895d0a1a273a0c9c999032626fa468c8d11355230644f88a30b82223227fc33109fe06fc9f5488b8a4e148c736472b913a222c28688a687671aac43d83b289ff0d5c15983bf0245092e15983bf06ae0cc4094824b038a13fc9fb810489ff4a14009824b038a101c3aa812909fd092e09482b3077e0d5c942824b0e564fdc4e448b796ca3a9a434c1db0cd91cae961824b82520acc1df83570496065e09181968d5304a44348dd28a2b3b340a18d988a130524766424b86ae0cbc15282b3077e0fb4354921501f604a49fb9285049611b428f85150a121cac45a88430cc6119425d48b5825224546e9810f1c9d1cae270872b06e6244c41dc73d1fd11cae2708f351c3e1cf408789128a2b02bc05c84650092006c0f1872a849704a49fb880d057e092c32b86630e06145448689331172250408784e306e6387a28ac5090a1a245c4a8810f06e63872284c8b5117a230426f87331fd10afe28a82bf1182142445b480d9cb63cb2354c129126d0eae79a8f2d0a523ca217fc1331ca10afe285850d12710ace198801308020c8c32882f506ae06e40df93f7038a0cbc4d48b3b02662b22152c013077a0a8c23782a4843f09bc1d54219877a08641914211866202bc4f441e5907620320c9c37112f1060639989ce82071ca44e040b590b2114a04bc73b1c0d004e10f86a9012e02bc05c81930566040c00982ad250a0cc405a81e503e607b400d842d00aa042483e83e9030202bc05c821904220cbc4d440b5843e1aa404b80b9032602d4159810300260ab41ab928506620b6c15f89b513ce0bfc1de818085ff1c0419182ff1592531459d49e783be33fa4dac055001e04241f489b4857f1aa405780b906620b0c0f189e70036015408482bf07d20c8a15fc0af01724fd41ac85d71805087e04b82f30172040c19882db14a21a8484d85cf0ba61aec2e483ff20f604240ec870100aa0afc10f4a5183260acc45149e785fa2f324dac241179a08f217fc701064609bc59d40978662041c05a833105ea195c04b86930206016c02a810507d238640f1801a832702d40afc1bf02bd02d61ab833105fe02bc05a93f7037235f40c942ff86620bfc082499781de141469842ff86ae06e40df81228567004c1ab833105b604a44da82b3157e279c17a82ff14a21ea4328869307d208f44cb49e793ce2afe15989b5002638140e283e9032e02e40578211168e04cc569421186620c8c10894fb0591065e0948197148d29461988197038a04124cbd133023d1c060ec81fc85670904094810306ae0cc455f869303ca173c2c082f50b0e2b2c18a865b0d46265c38087070eb229449b893f714ba00dc1594a5d966205245b347018662090455f81e50d260bd456589970cb602bc2c0812902064a1427d870107fe297493d4acb8662090455f869305ea07944da82c9077a26dc1914abf936a0cc416d82fd157e175c344902d242a076483d4abf9d4226d60949285136a071427c89b506ae0fa40dc8bc5148e03ec13380e31596052409a8abf18860c8c021929119c52b2e4da835707d206e45e28a4701f6099c19880e3167a04cc5658c4b0646010c9488ce8967b2cf463b80432522347a523ce23176605145234bc58252048a52ec055021126d60949285136a297427fc4ff27e12976198810513cf04a41ab80af024926d60948357215602bc092812903c626d494289c989f2)) (q (ReplayFast.packedGroup 6 0x38c17182db1df2365c58e814522a604240318ed523b6110c77f86391ddd02e600980b900a6065c1fb8393072a0e5c13581de841b105c254420585723c1a0dcc9ab0b8625920c9ce73111639c20c0c7690829057e39488d6823f0f043904109a2f6124c3cb40b9808a173c0844045808a4e8c0098393008a02ec34a80b906620b6c043810502070f94818865d0955021e00f810280b301646db81391d11016609f81451b0501563b08a4c808b004c1cb83950726021c0c08059038a011402a811f02be225c09f81451b0209dc6c5418191d6223c27188e2823f071405c801307ea414c2ab410f877e0ef4041408780b20714022801307260e5447080870302227a043c0130726011402c88e1038a004c1ca8397125e225c2fc811e80b30114009839311c2004c1ca839700b2043c02280b900aa004c1ca8397124e225c497808703720606139811f817201540098eb702720bc46f44087872a0e241af80870bf2048c178811e810f251c48788bb0e7a19c43618181269a021a08fcde9025e397a087c04502131a24350801306620b6c84d86bb07ee0f9c0828109064608ec174405b88ca1132029c0130662043a022c01306620114009819707ca06e40e2819307260e541c4839700ba016c8998701023e0cbc029832283bf23ac4748059107623920cbc013066251620c9c01306620fdca2c415f85e2004a05cc331002602e4087c1c528b102e60098395072e13ec9d180130726007c05c810384661c0205cc013072a0e5c1c482db065e02e40dc83e520620fdca6d8053a992014a05cc013072a0e5c27d83310176041205ac01f001e018a02ac013072e0e4c30340538d421a9c15f8acf17fa015402940af9562361202cc6a91bfd015602a8059021e227439e88a480b3245439e890c80ab22e439e88be80a7228c489810f1179011e198804585e2041a009c33100a6004c1068233020d004e198801300a60c4420081bf037207142018357250a0b6c02a80590d1e42ac3a681d9017202bc9fb80451d9a02d4081815f008e006a081c1331c2102d676688390a1204cc05a40458622100407d81b9037e4fdc0ec84030ea61d340e283190206006c022821d0c3e057c0c9851f097620e4331870723b6117c2258e4913c2176c3198dfc83274fdc17f8f2c82bf140406a82be82070c4418c94fa80b30154198801300a60c4420081bf037207141ab928509f6016434490d505ea4fdc081815f032e1aa40c9419783b226da0c9c19306e6387c08788ad056a22a20c9c8c7056a23ba0afc3310026014c188840103b206fc0e2928509f60c641ab8ecd06e633fc10c821d0c3e1aa448b88ef0c263c2a02cc3310026014c1888401037e071494284fb06ae01640af891506ae244c02a8357118e0cc40098053062210040e28357121a004c19880530622100c200819f09c619ec393895110c2218c435883d104220cc29d8ef90662004c029831108061c9c10283570b8618ec15a86330dba23bc324821b0b3224420afc0590662004c02983110802015420187270372040c271867b06e61b0c043887710e221943e8818102be004c1988053062210040dc88bc83030ec41a7415f92a2278c17c90d1021e22a2081c3310026014c1888401037222fc02a835700260cc40298311080206e40df81c5250a13ec08193f71169040e1ab80130662014c1888401037206fc0e28196816b048c7074059a50a24d4198801300a60c4420081bf038a4a1427d893300aa0cc400980530622100c3938401037e06e41ab928509c201644ea8a090762043c1b986c321a2387c3e993f710f20bd4337808680b3015427083310026014c18884030e4e10040dc8357250a19c402c832b016a17042dd81030d32021a081d28506622814503869306b20bd205ac72709c219c49f788631042242c043c3730dc101664e889db0762043c1b986c314c61b8202ac3310026014c1888401037e4a1444c83310026014c1888401037e071494280870da613ec02c805508061c9c0cf835712ba227445184dd0d56218c4358821106614ec44986c30dba18ec77c408780b20154009805306ae0cc418884010372100c0df81c5250a22943a6889d03260e9a02cc0550662004c0298311080610040df820506320d5c34490d50ea60bd40ec909b06b233fc10c80590b9e229444888a7113e185c45040598bb207cc02c40558b5e426c02a83310026014c1888401037e230202ac3310026014c1888401037e1a4c17a85af21360d644b3405380aa16bc84d805509fe08440098053010d01664b28969130e25d41578ecc80a716bc83f805900a648e2043c05509fe057c1258087049613fc0af805513be259c2d79285066225bc05a82f50caa169c23385a8816b040c02a85af065e004c19880b5085a33fc21588c8816b1d6420380fb0169040e00980552156040c2d781df20fe014c67f4103854a0acc12584ff02be01540098181010e09b41df832f076e228a043c5af03da259c843855f08ce169a02ac33100aa1a3c081808704db13fc0af824b250a064e44c86751145040e3a986ba810700e40414087802601540c0810309fe057c12582b3077e0cbc1ab889d0e56021c4494181838a1d542034103849613fc0af88a280ab4a141ab832f05660efc12584ff02be06040f9819304da01544cd895b138e26c44e189bb0a1a) (q (ReplayFast.packedGroup 6 0x4a427686fd09fa152470686431cb113c686d880504ce33b2276c42d025e395431d8e0c885b04bc21644e3a25a01da216cb89085a38aa26ec2a1059510b60d88e54885728a4515873f1425100609781451c9d0bb601284a105d90fde14088b087cf1a3c17a43e586220c0c12843cb80ee4b7c96d43b78926139c41387e5238e45ea1cdc02f2591085629184c11011069610a8f2901fa0694797839b1e321f6ca044061849a455c030439b842a3ca407e8c7501de0eda10ac39b08c6347406387c304ce085479843c991121fd43c791cc869f4a843c687f102dd0856305834f042a31d21a7c34f236a3cba1a7d1cd0f1a1fc44448f2107120d3c78c4389a39a1e34015856e842b01cca29946b003e08fc16782c91e5e3c841de838905560c1410a9226876f069401843b3900a1dfc1b543b181f646aa1c4c3b101f639ec07b83891e5201cc1d98f1924c238741db8f2b08be054ca1c8b5103350ede55c92fa87670ec407d8e7b07123ca400e844321f2106c79580b7027e225a1d8c3891e520e6c1c48f29006601cc00e83b3088644d49e08f190fde3b341d887e30142017c209801704fa159c9f443b387123ca403383b18762091c79743b1847e3b349e0839b88c23cca032c03f087e01921c4c1a5054b190476642378c6e3cc20d2c6371e62069473d80fd18ea2cec59b91e10c563cca0d2c6371e624bf4795827d046d068604692a681fb012c0d08f2f034a03f431582a4834b0684797862b034908de31e86371e6a489479841a183423c640258473046e0e24156940328110e2602580fd1d9a18cc152c46f1e6508de0d081a71e3106962338f328343068468e81a507123caa0d2c1a11a3a069411b8f2d054a20143bf87e300da099c6a086f11e6a11bc3178f32854b11d429085291e6a1bc40c78267054a193a11bc1a108da34720d2c47315263cc20d0c1a10762069476683950822028c9ad82b1252106961cd8f2b0056068493b8e7b034a38740a7804b00e603f420782370062119c8e085af0f690ec61cd8f2b0056068493b8e7b034a38740a7806b21b21dfc1d3c521283906960158073025e538c9ed877d0f0240cc03c856f056a00c476641a1834238740d2816b025641a20d2cb39166a062c6d3839b1e5639ec0ac81a50f1a201c52a84750eee14848e441a584ce1de43f2924f2692104420980e304422e020d0cda707363cac025807301fa2cec59b943902d206840d28e7a87372ce459a839b25fa2bac70e8e7b1b4e4ba479694171006201c819877914a90e6e59c8b3507123474970931b15d64e0a1cac02b27f50e26234804b01fa0e541c48e1c872b012c07e8aeb25fa369c3fe8e7a87134c6c3bf8805282e11b47964373a82e1fb43424359811e008c0ae82f1093603121abc53f180d0d3e21a9210867346749a4432f8c660cae904939c864700ac9a4878920a9034e0698104861f1114a04430d88821072185c88d057a225217fc3cb261a11ac15442f986721ae2173c3c929090b7633e837905cd037e34493d281b3037c06c42dba0e241bc341875c847742b4302406180c200f401d94c680c30184031823b2061092e10d809716bd086e16d846305b6117c10d810305f22a8c3b8824b00d5086e16d8103012e2c6416e8031043616bc51c421b85f2400c16e8b1904360b6c04b8103006210442d787e70fd6216483087870a420bfc03882670c0a1b4c2768bbe85ff2c64094839b0ece291a10dc21b17a106062b3818085f3008c16d8103061a0c3c16e845d26890b7623182db84360b6a159c5e910010a962b391ea84db16f4496424b8efa40cc527826d15d9086e0d88b188397177c4004115848207ea081cb1901de04540e58b19103a2d0408180ef0f8629d20e5cb190206182c077830d0616197ca35823f054a111c8a082ab08f20b343ab81ca8207025c5af821b017e2e7422f81028437040c22f824b006e2c62081c10304360aca16dc0bf17390ace58c80ef103a2d0408a8097163200dc5ac421b88c22f62081c10b0206086c5d3845d1719086e081810b04362ed42338b7e854b025c58c881d047e007c2c7421b84362c6418780ef0616066c16e82e1024e11845458b9915a9086e0818ae908ba2b8a081caed17862c640778a790066213c62a40979632040c0108097054a110c22e90f90836117c24582af177e086c5c68a4515c5086e07782a5012e110c87c845f0042106c24582af177e0b8416e830f0616066c09384790a422bb410d882320662914540905f15990abe07d823f00cd025e04b82a5973a03bc08a409780421184221845d0836117c152866506161c9423c8659060219ac35e84ab0a8e151427884ef15461dc4451809717c10a9632c830d060219ac126828d0955040e58c81030a7a2f22136cbc3282629e210dc13f05ba0b8455b84e7098e049c56641ad8982148c8dd41039632086c081830d061e117402481ac8437118c10d8b9c8497042c5ce421b8c6e02fa108c7790ace122ca57420d881a1fda0efc0a11ed1072e32c83010d75065e16d82e10395040e08a8b9c81731ddc3bf921e808f22044694045920a0d8448a401380260114023405398d20514617404580a6004c1ca839709fa01140cb80fb03ee07b4349801305b602e4081820d021300f403140b98026065c1f280fb008a0fcc1fb80b91e060cc40fb81ed0ace) (ReplayFast.packedGroup 6 0xdd450640a58022117c22e84bd0911016e2c081b918621c9c34586bd063e016c9f680230b16059c254801f0da6159c10d84130fca201c1d78dd9003e008c0fb805b0b16059c25481b927da1a2c2c086bd063e30c439386d305b6086c2b384130fd61e1c3f28807075e0d8c052812900d50d8e0b3858b004612a40f789dd0b720d8a1d7c5db0926286450e8a0d0c5619042988523075e0f8210dcf631b6a320c0a28cd3035a3d1c2328f648373008c2c58167095207bc2c089e10b2213e410d81b9085e36d47b185790b1616043698145035a19dc7b2442f82ce008c2b384130fca201c2178dd90bb718aca0b8de1087311ac6ed442f89260d8e00f856708261f843f68167194e18ac9ce8fe708ce3e5a10dc4a91eaa3ee46e58493037327742e18a1a833310bc46541678af207bc21c819906c627842c085670b16007c27c867704361b9c37886fd004600440b3848b0bb606e42fa84150fc240cc30b8f290fba04cc0a18cd5186a35e40158aff00ed185e31e8f350286378a2fac5f50c7a3ca40a18db28beb3cd40a18dc089f31174230910686c706641b184390dce1bc437e805b0046162c2c085670c8a117c2358fbd09f2176c30b85f51e36050c6dd44f989f204a49268f850c5e3e0a322c19906c610e437886fd00b6162c2c08567004611e428e85f5a49a4afc49389310e6624b228ecf791eb63c6c2fa8f8486c71bc42c08c310b0215e40f786f108720d8c28e865909de1b9c0b389e0885f170c49641678d4a00442bc858b0b02159c217848902ce4ea2217c42f262a12f228ec67720d627821b1c4f308721bc437e805b002216041b1851d0a8241ac090864886c7196427784f3043610e437886fd00b607dc011801f0b0217f4345864506b6197c1b1866305f21922331c65f06c607143318c3b1552374466d8aa51b5a062a331c12f014a269232fcf2d1c42348463c8b791b55191600886448cb313cc21c86f10dfa016c0f780110b0211742a38461220e41ac4f086450c930d6c70289948c8b13cc37e92a68437118c378858120d610e437386fd00b6008c0f7801108de11b4234910713c2086c27785db0c2e377409781430272530c73f46179356269c4d787331fed059e2f680bf02cd146e79a82751e05086e2c0858b0046159c28d8f351f0a086c6fa451b8a363de47ad8f1b0beb36ec294814321b1146e20987e5100e4934094939b177213e221cc5810b16007c9d242d19a2600c4698421b828649320ccc6f10b0230c20bec8c3056a23620b3c2d104362d6202dc16703ee007c0f785790b1616042fe856700b605f42338461089905f63658023002210e485693090e4a15f437986f10e9a049c2fa8165148e0d8c4b3817d1e35016e22f805a82fb1bc437986cb00460044984857d024e291c926416782ce07dc0f785790b0217f40cc416788d607dc0f785790b0217f433b843913c2059c15483c102f910e63a590b706060aa20b3c71b0e9a1bc4379851b0d96008c2c585810ace10e495d816682fb232c47088ff125a1f1c48c416783ee008c00885fd06c605940b3817d174910e678d8f39288636aa0ccc6cb0046004430b8439215a4c24392857d0e4e1bcc378874d024e17d40b28a4713c2066230bc4670c2e1c9c37987190e96186c322419993560d8c0cc89908c8b27843ef88ff121224b447083690331185e3658617213a047c18883030b5242dc4f088ff121224b448c88e106d2216a30bd30d08d61c7a168c2d116b1184e84291d503fd17d618887190b4d13fe64d90f686770cec27f45db89ea46c21e8c3d1057a0ada2e7c303060a0c041848307264d16ee88f80192905163e121801f00ce410c19881f88adf3bf46aa80ef1955157e77f83939aae03bc65642c3866a0b0c201432d865a0e4c20140f581ea004a2abc58b0c0514fe464801a8a7b1b8c2ff453b8042106a286c6f305e20a049d844ff841e0b9a25bc28128dd0fde1788bdf07ed0c6e37486f923b6162c24e886907ed04be18d812f096e3122276c54927c112de25b8bf509da04e40978e010802050c27f8e2b028613b40d2812f159213b409c812f1c020ab4125853d02861004094853b0a7e143409785571ca9143601084450a1a13bc20d45578c7218dc733453f8dea069229ec129025e04e47008401246e04bc72c8143025e04e4700840109da14ec31c8e5489ff13fc29dcd3d1c3913fe01b8e5489db13b427f812f0c76395228fd06b281a1082286c021088a4e7c20d857509321bac27e44ff825e050c70e8497080113b60978e0c8303122c0c044b7825e0514727812f096e13b422e8e3b08c6339c23090211522395a276c4b7027204bc700831b028604a41258c491c1a00dc5648e1d1c56110c27644b7827204bc700814302523954a2086fd1c390c6e09784b70636118c673431b86362fd225bc31b025e390409781431c3a04a40a1812f0272380420084b7005638ac3d28e55006e3834810877d206641542308e56896f502c5648ac71c3a394c27684351c7612dc3d28e0d280e395225bc54707e612dc22a44ed804e44e420d857b09321baca20442da04240d482a431b8802050c07e8139025e3804094831b1ca618dc31e8e552382396218dc42d027204bc700812909da152418d8e5889db1a0472a863927c2396218dc6430c72395418d8e0c885b10b409c812f1c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436c75394170f8d209e41390da90773abc3198e6e907309f42c08b4322664a9a3b0c761233120ce11f80ef04fa160497982c9010e40fa413c62f0a421d4c7814821a916466208dc28702352026235871118b509763788f0282370d1c266817324761e2c3d087bf04ba046a3fbc85f0c3d1fc68e892df282d1f9e42e880284bb001c12e47b588de1d9a274c4c10a4613a23b4c00929011a962f484c7068e0d261a482b28cd71b949538499003219b48b3859a8beb1a948ac40598a164c72028c05100b218dc755405980a201640258473259a3ab2270d2571d59014602c8051055a3a4c2d784e124ae11bc7568273005e1034370806d0d3a1df43bf82d722ba33ea270c05100b23a4c025847309c23abc26786250b5e0ab45808afd1a0219ac137862f1e6224f476444cf899e33da270c0510ed23aba08ec52315ad01660288e93009611cc3da844d023a3a2c965922d0252099c139826f1d1a39e45c48e8900b204d41a28e010eea1de4a3482d30fda201c9e1939d08ea18f42db84e11d221bcc511411d8f6a0144749802f023a06c40508ec10ed248b431e85f504ce3b24150826f1e620a5c110804f0eee1dd43f187ed082616c49ce411d8f6a01447498473023a00b43edc62b0061047613e82ad023a1f6c8fe8567082611bc3f087eb0fda1dec2b6839b05a11f6e761863d0fb23b2c23a87d18a421d4a08ec02f023a1f4423780310b7216c48ce804e8fa300bc9ce86dd0fde1fd43bf87e30ef601ac2098411231e137c75a411d84fa3b0c75c92cb0c7a334c09a8129243a3b2c6c68e0107ea1bcc178808d023a04823dace870f6a2ab402847b5a8c601422facec70c6e3b0a028ce6f0c763ab40288e6e8217489478140519d2617d4028804b021611cc31986430b16476c908849f093211443da887523d617fc583920c8f6b47ac76540518c820144745826b2466190c2b391eb1d89014632085810c86014430191eb04ce3a442b087a988de3412028c6430c661f44765875304d601422fac5f51cde18ec75645f59cde17d475387a90f6a46b413390db0a461f1a3d4c6331d5d17d67378e930bda17d43d48e930fb6505c3e384748fb700bc3e9c805100e1dfc3bc804f057201b22fac02f1d1239c490f826b245a17d23d4ce930bda1ea42d78e6f005e1f4490f826b0beb48cc3be90a90bea4d2a197c223065d1f463198e8e8f8f11ac87e47b5809611cc96647a98f2e19043158e768f2f3b0c3198e748ee300ac401880720661de4a0d476988e600b4749476781de255c630476181ee004a2e3c1fd03f6076c34a866c85b30234012801a85af0b5c16c87628427084c2e390868eb3320c3abc0ef1a551d4e378818f04ce47e23a7c173026a497a39fc69521451cf607e8c748e67525c688421d87061bf4a784217842e087400d472d93c241b44ef471f93be421c4f0471b82561c368ec905e8e0f04bc6d047058b724cca16ec37905b91be63158f808dc34e74611806c8dbf04f413c806e8ccb04fc33246dd88ea4b3c214467d86120c54201453d8b0214f216ec67d05ba4d3c36f46c78bd2263a361c6cb0d06473a358c3471c151aae3f6939c84a30a241498d0a84570c1c18b8250832f408c115418d832e0632354c19f18f509a613494ce89db056c27646a784fe4f2a159c40d05651a2e2218bfe8b3b11cc34545778aee167234cc1a51d99029634180a48a77110c29d469388164bba347ca7722811a2e2f68a92883f111420f4689833e0462342c6a117791a0640e91e0873b0e748b4467b82e6380233bc76f01e519d60978da3026635d21cbc39720cd19c61de82a28ae709cc78e42fb84e63da2117c6d10ae508ae11782fb04550c86182907685bb0c8416e466f9f060a4c698466b80da1dfc8ae4667806619960b8925e8cbf09ac32f4663a81a1adc34184f68cbf47d4036465995d63aea324d0330fda1d3a2dad3db175a16d4926464588224d2c3f082b12685185e543806a8beb19fc11187ed065d176e32085318c664072191c227064513e6145923e8977303c375442f84ea469403643e183c6282a1d7c03f007612ea1b1c4a909110c0617092628493008c178828102ae0922170c2e1012a4ea217cc30505ea1c3a0bbc17728ed059e01591c480b7007c2c5858100b621640b341f78c7a3c0a0f7c401217a36da02dc05b08ee059e02d801f0b161604229405b83de059c02d81f70ea206620fbc58102ce07bc46585c3186224b20b3c05b0a42059c011858b0b021b4c2b382f9060207dc9ae8f708603059c01180110b1616042b3830085f3016c011858b0b021b4c2b382f906c6148422f8dd11eb60514249932f22f50d8e0b385811fc50be602d81670046162c2c086d30ace3f8c29082f91ef236ec260814523750be6a218ddc80b7059c011858b0b02159c02d82f908f20c7e7e38dd128863d6a17cc05b02ce008c008858b0b02159c17c830186023d9ca21924d0f5204d43e4942f1afd0c067b88de7249a04a43d4922b08010be636981f71ee2379c7ff8413249a1f940a188071e7211d43798529201107de17c8f7903ee36ea17cd443082641246f7421b8d4a1a844f041f7828a06b20dcc593175902963a982f880b7059c0fb80230b1616042fe868b095206e435086bd18624fb418383010de61b8c9d4805b014a3ca410d82dbaa123d5210dc9f91406) (ReplayFast.packedGroup 6 0x4934a1f806b0b62122c3be944b0f3e1fb4670883b08510d561aa87fa915b190476a4355a5fa22b2100c02704f605540768121024615ec00c809506aa0802303c4a105da0e0a2aad3b502ba0bc45ef40db8e4e1552068c153287202342378b510336036c06880d728d20f8493d92a70c0d265630e82d3066e49ba4c5c281271d19460a790e08a0f141c23a880320661fb43e085112651141e28385031315159613e8681047e194432d92e304b61c0c3024421893e009c210856525d5139629184e481a75094222801701a601a24a4c4e1259925162398423003e08fc94e8ae6808f164c02389450b8225221f3c48907ce264600893669317299c3e047f78b222a6c3fb81268d5b1e2c3f788050d59262665780ef1ab1261e63e80ef1a4926163158f00930715245a54981827e2fea4bcd38f12eb1c4490c4971a44a2e2479a496d8a46436a4b5d2fd1e1525a637392ea92cf19243ba466b8a92053c97f84fd09da19aa02cd0330fda01643e0481f8e6224c22acc77d0f021fb43bc87e5273a413ca1a84110826082419485590cfe207a4b2cdf30cb236aa053c129005e2d34097847502f214840e480e3014d03c6017877d0f021dfc3f68779100a4e7498e804d009e4a8c23a80cb01e2082429a822910821ecc48a8817090212d22f8c13f0efa1e0ca0290610be2503a4b1c7ed05ae4e7434e915c92bb136423a46e18066103403686e10efa1dfc34e82d722b9183e110903325f20b1a306c40d13261dfc03584d90f9a183c3069039217e4e724add1a70335142e86d806d0efa1fb499490330f82142c3bf89931fea11ac7f549578c5e404a4a9cd6d0c5e35aa030c2ad049609340108a7700c10e764ab8b7b073a254a4abc62f0a523df24a9cdc11efe290471b4915881a2452197c06d0f021de43be87ed269648cc33f863b065e413a4a8cd5d0a4611ac6b249399ad6401c2368523202522966a8846b114924de6ac846d1fce148c7f7493596963b32499c5030f2124563c887ed1899244e371875a9223435ca0b418383064b52487c2b523e1242e21192fd00a200cc48287d308ea1484a0e877f263601b446382b907a92416a0b85231006436c81982b100f10e9e1d3805091df18bc78148eb8c86356a2cdc0190b3523a6a4b8d5e801b026c00648e388de355a46bc78b0fde05d2463d0330fda05d2461cde9282e11ac6f848c188da3c3a45fc46f1a1922f6a4b8d148fcf1f9ca0b481b856a4d223d5cd5d01de32d23ccc46b1b35082e06580f30f3220f440b930682eb1f0481c933326520ed410580cd02ea206c3d5488b911634d245dcf7b08d63e1a45cc643199922d6235871118d522b63208ef89153495c2358e2e914b148c6a948a18bda11cca4b863b1a192266a4b8c16912b11bc6834893a76e2f6a352d15f282d107e71a92e91ef904de09b86a485074904141841e8bd70a0482345438bd6150a448cc712496368a446c46b1db1086600b803b043207e2445c46b1a5d22062378d3090ff3b642368d0690f711ac782487983a6522243bce350c663822438d4971aad171e2e38d9090d7525c6b44869805a525a1ebc3d71e060f6c76648659a5649046aa48638a6a14ac80b4861805e11d436e8953100a200c07587e30fda104420984270cfe49c21d4c3a90d1d1b6e151861e8d3f1b6c88644258d3a1a7c212485180224b022adc48b0ab5212e2358f78907700045d1479788d63bea1ebc3d71095171e3218dc08ab71b4c5fd45438826104433f848d0ab501460288e9289c3008411f8542892f09ec51a40518f2e3aac31b849709c201422a1c27d23b6162c24c86070dce171a198c1ad0be25012069c445049a00842c381fd274e07fc13d928480a339bc198849700a2034c41d431b85020c6c30340d381a6150c4288a371829150e92091ad182a0a0462891df0292150c97a8c5890a3034c62f433188de39bc31d83308f2f014424b830f18ad0cc624b805118ae39bc3cb8330901304d47004797a4823ab2198c6410f2d034e01084450b0e091c3b38b85274e410c9b580bb0662034a3b3c445206d125e24b876703623a1a3b3c4971d0e09cc31b85ed08e6525c2b0863b19e1193e9da84492085158e06f85d6892f014423984970ac6214474645639d0e158c32786598dfa063a327c4970ac6193c282827f0ece18f49e586591b1d1d9e11f85050b5e09fc23993b50c3a23242b38589249a04a42dd87668f8f2c1475d476788921af44f0464f84fe01443b38b8918b22bac616846f182a202430b81291025125e7568563092e1f1a0c7c18f04ce0e44327418f99da201423a8521031d216e14093969077190475547c78f8e20ea3d4c0932751158e743805108e61ea42b1885198be1ed648080a08ac71ed4428850504fa158c91291fd0ace104c3f5863d0f0e519479a45638a0a03bc13e8563106a2ae4036826f006639f42358f2d0a461c4455a86dc8ac714142d7823f01de185c92693d119e6159c2d8826f010e4fa42b189d890b34ac43f748518f6a03bc282885910a209f4315863d244a3b2a42cc6170c56340a428c62b24391ed6028827d0f6a4894a318c630c7a31723b3c05108e61d9c3ed8c608f6b0144628847318b2052430b87b518291ea6756883b0f521f1a427c285043d1ea6737826b0c82190c91985610ace47ac3d447c79cde487c3bf880504d6)) (q (ReplayFast.packedGroup 6 0x2b9c00b81f921464eaa41cc13d10e11c4610a83cb025208fc38888a9030e20e46fe48a9842a0f2c13e842311523dd45bb813f128a0142454c711025208fc23984231152219425c80509153141423984230fed1c4613e84230e2201443d588359eea05146df47ab847e141431e946725c60672388c13f027237aa1e5c27d047e11cc21183cb28c64f1c3d584b900a21c4409e8e050c7a25c23d5c27d278e518c23984230d02014409e813912e218f46d543cb825208fc23984230aca014409f813d02721eac41a83cb030e20e49f843cb8066108c2b2805108e60f2c28281a316e61fde13e85bb047e187417887f6906b108c239856500a204fc09c87ab0066068c2358de48f5704a413e80ef047e012c41a8cd9030e187417885bb0f561fde2c4870f08921af438f421581de08543fb9463115224e24a8d46304fa08fc32749399a6a35ac0c7863d0de235c23fbc21504fa1fdc454c6171ed51fde07784231a6a358497e85050c7a01446b883ff2755085613e823f08e6108c10a9463244a4f1c8fe85670fee22a425c893900a112e607d84b89273185c019819f03461c442358e2f1e5a09bc38648a9842a518c13e9225278e47f42b387f70c2e00cc23984230d02014445489388d0309f411f801f0d022b9c184923c915300cc0d186170c7a11ac7bf47f781de265c926863d1a6d085610a861712a20f2e01984230aca01440d1896b24c200cc96d81a30796200c0b490330fda22a481c9333011a0a143fb4951842a159430b8033084601444a88db709fe25ae2358f6e92a3108c9858050927336ec27f884a912b11ac6dc42158846159402880ef042a2254211856500a209f4077823f003e4bf46968d5d249a4f442b385b10c3a07f468f88c904de276210ac4230aca014413e80ef042922562d792fd0a0a34b210ad30b1a5a2df466c410f821e085444a8efe91d73cc40a48fe4912b197c44a48c1a06a487a44ac895021e08547fc4895821e0854471488185e24dac3b34597866e21241694215a482165c10a87f11e010856920858b03ee08548f588811e0618f477e48818b1647ac92a91df0f2e050c32086431be91e5e3218f34842b07dc4408ecd042a052477c421591023be48ed848b042a1e5a440c1f72482477c3208fe302923cba3e4c7c9028a5042438c1391b5d21ae2c584b68b2f165c45f8f008637162c18d4597a482165c3f84865827e04f479e47f18c823fd22cbc46f081e190443241f78502155a087c5971ed2165c0fb810f1daa197c3f847fb826638d23f8c7f1112a3b7a3f8cf6b0b0247ac23786431a6d165e2cb893908e621c42cbc1f7021e16bc32c818f0de222040c786f10cb2165c7668f03117e345c13790db0a5223022cbc18f0de2165c3218ffc8b2f063c378846f11d50d560a4813f028a04d479880511b7a21ac71941f786aa07dc7c38f731dba108c2378d330fe23dec8ef8399827e051409a80511b7a4ba471941f786aa3b54211810f06aa1fec02881f71ec61fc41cc91df076705240a281351e5a2af46d143998b02091c140859710b617ac1cc8be303de477a0fbc2470846254469a8f750766014475f846d03ee04747be49518b5e11bc43247fb9ec60ece1d992da86ab11cc2118355292e25447848d150ff64bf402849518cbe11cc4388355821e16bc2c08355115b3cfc2b04355821e091c2118355115a3c2c68b896b00a22bac75f8da0915b09ac49b90da86ab0d5445f480184de4c1486d4355821e01fc2d7840d06aa11bc9ec8d5114f6436c036934b09ae1e043c388010fca150a1aac2470b020a049c785eb06aa2bac3218fe886ab11bc3218cde821f043c7b3810f115907de6df846f19a1043e087835503ee24e632f8efe83ef19640c786f103ee22062b0883b8a36190c9eb41f7831e1bc432f81f686ab043c239883b06aa2204689846f1e2122060c786f11102190c2378d6c9103190c80e471188d603421aac18f0de208ce32081f6821f1c441aa8711084608cc028810f11023dc476d86431f0a24e46dd850d1e3605248ef4939828a477a440c6411dbe3b5c4408d910c7a3c0c235850d1db23b343568149111b09bc8ee4881828a4364291888c8e23108c1198051021e1c4432f87fb8c2e3c245d88aeb0292385443d8d9e8e23185c3fd87110cbe3c2c5d88aeb0292385c43d8da08ff7185c3fd8f0717622bac0a48e131b3a21ee766886b81f651a23fdc56104ce185c32282750c860ac481c878b20661f8c401841308ea159c26f86011e721bcc80447118cbe1c4431e8ab91e0601b4235826704de3c144bc8ecc8e2307dc30b81491d9a0a04575846b0a1a4e3c4ba8d9a86d71c442094233821e08cc32f896a86ab3b743208f808467043c11983551ee23b6c09f91de86ab0d543208ed686ab00cc0d192db100a1dfc1b5888c84674bf4119856104d63c1a119c03303464bf4320887a821f02fc211835500a21fec0878f830c823b7a087c10f1e2224e413590da821f043c3208d16821f007c239842300722b9c08786411e15043e119803905ee11b457586411b422cac78790f30a46020c86d9121237a09bc133810f14b23b323fdc4730ff620ee45e864110d51fee3fd88810ff611bc1688d5d0c862bac6b68cdb0a1a348413a895121b51fee3fd846f0c82341a3fdc46f0c8218f46878f0315d6333c2868ecd0292) (q (ReplayFast.packedGroup 6 0x42347154309802e011c0d88423015a0144007942b01f600541aa82f30506105c094803b007a0ab40818a5d022a45bc0998b511c590bce156810304ce09e4598929c85070bcc0ed800f008e108c056805128560ab40818017036201bc3be8639206640e414284eb23162dec8784115801e108c056805101f6011ca15801506aa0692056c017008e06c40568115027a3c6208ac0ad001e005c02381b1022a0bcc0d282790dbe1c343be83d31c55045600b804703620454139806f0be218941848f64822b005c02381b11ec502d6375866d063a0d4c1d140ad808e005c0d8804b0c721d64023823f04f6005c0d88f6d04e6178ca898296801f076c02380d3001e011c05a80ad02860692056c04703b6108c08a8051015a005c0d8806b0efa40cc81c828509d63db431c8016822b02b40198017008e06c405a84ff1eca11ac087c7c31ed502d600b8047036236d2056c1db008e034c179400f83b6011c11f827b015a011c13d823f08460a0c00b80470362043c023827b03b608fc00780ad888a161c05a400f801e011c13d8017036208fc139806f0efa40cc81c8639050a0a5c7b6400f808e09ec0ed80ef047e005c00f82f3088a161c9d3800f03fa0454245910503a60b8c071827300de1e143c0876b0f2a4aa4056863914dd0bce00b804703621d5a177c23f2a310a0ea33805083b7076c00b8273093e142a0c4c27b0311077e31b8dba808f0bcc02382ef088a161c9d3824703be0a0c9b580bb1709077e2c382471101076e0ed80170096077a24fc637002d105e0a48f1886ab0bc40ab9346861311ac7b542f599ca4ba469742f3808e0c3c0ed82f5002e108c1798145028604e47668051061213b45b443098c6e3c1a17ac04705de11142c393a70916091c00b93c505e61d9c5c2878126d6038c3ca82e301590bce0ed8d9685df076c00b82618c6e3bf20efc6370add011e02381db1da9011e02380170c6e09cc2b041db8c76005a087c1391b69011e4508017821e0c3c0238017032f18ac7f941378c5604da087c04703be011c0878efe826f40140a28df2811333740a28d5e808f011c0448137032e108c2399463047e495425c8051002e076c09e862b0a0a3c6a0edc047011204dc0cb946324aa005c315850503b5065e92a84730846254209bc089002e182c419808904fa08fc1568047002e182c00f804b0846098409b92730b16476c17882f305de122c05e86bd244601440cb813d027e18ac79c41978c560bd4137897b12fa25844bf8673032d0bd679c89810da617fa09bc08904fa011c00b8417026e076c31582159ee2052478d41db8112005c31589971e3622344c94137847e11cc211864e8113043c09b8247008e16042f58ecd0112495400b81db1da904de08781371d9a011c0449255002e076c3158eda83b709bc4134137821e011c04492550cb23b52044c0892482005c31582148113011c00b80890b02091c2f5813703b618cc2848ed683b7160412385eb0b5e108c3198ecd029204f4028826f1d7e158468741378b02091c2f5860b0846076c3198ed71d9a17a413786a500de04dc76c877f10ee201497492db00a1076e2c082470bd6108c30b86331d9a20040288ebf1a19022604480470846043c0ed8f07027e04d40a4805110f6384a0edc62b002d022600b862b011218cc76d40898c56185c03586330efe3c1c6898805282e11b47864047802e182c05f84730846011c044823f03b616b41aa92730b16252424f8309096e0bd21aac4230c16076c077823f003e11cc1aa8139025e01445738015123a11c22d6c423002e182c04481db008e02fc23984170aaa25243158aaa8aab18ac6dd44178c5614121aac60b0c560d52044c047002e0224087858b04b90226023801701121604087825da3d623ba044c017098a021e0c786330c5e0972023c0170c1602fc00f8423011204a420b823f04fa076c130855524e6162c8ed86952136003c04384ab0cba011c09c812f00a22b049db92230b9e52e2023c23f008e37722aac423002e182c20b81db04fa02242aa8139028a01443d5862b1ee1155621180170c16105c0ed862b0a0a36ea20bc089082e051400b86331df1105e00b86331b2d022600b860b084618ac04480ef03b601ac3be86491aa90d5621181db01de265c30b806b0efa40cc337903883b709f4077823f003e16040618b4303fa021c48190ab03b60b1c2d682ab0bae0c0c06f80850d75022600b862b0112490410ac6331df9022600b808900d61df410a86331dad08568198017081a043c51992a110fd043e3198016811350fc3198a5a80ab16049c74017817e108c08780ef002e028410a855500aa3da411f8089094201441c9813d1e61015609480ef014208fc05f842306aa015402880fb2842019c20b861d11d501560cf813f1d4601545f789948aab043c05f8017042a08fc211855500a21c440a1825b1e611c4605f810f002e377a2aac0bf021e005c10a81391bbd0f2e09f81391bd10d561aa8f72842b043c05f8017042a3fe21c9c27b0aa9077e07781de842b043c05f801700960e4c035877f08d61ab47f64017a4ae08fc2398423042a04a41e5871128c6005c25c8051027a04ac43889511e3d21c632c818f0342389200bc71128c608541e5827d0846005c5bb8dbf128a04e40284017a8c609f411f801f08e6108c32c818f0dee) (ReplayFast.packedGroup 6 0x320c039800f0c2e2bac5d88129029202b4624826728ae005c05080310c56010c63e82f3187d010e3f693330b2240cc3e0816920720a1430f86030c0a1a8c36582e10241005e30b80ad02922bac007801705e6197c766401580863d8c0218d2b002a0ab40298399028a04a40d4842325fa014401780430676201c1508779030a013c02682670442038c2b983f300ea0eb40f7433b826a04a423a94170a420ecc1f992e5039a05e471742a1802a108c02992fd00a20ab41cc8149035200bc0218805100e1dfc3bc806d009e099c110833b054254642b94399805e4b2c035877d0f021dfc3f68779100a4c749ce804f009a505c1048329019608a43d9883d102e12d432584c3122a16620d4c0431a560054211805325fa0144021946308de06a40948149073218ac41a82831e3d0e6600a804300a6108c97e805128c606a40a28129042a0a0c6dd433b8252014c0218835068a3c7a0d4d2cb1ecd014e02187590029010e00a82ad0362010c02981830352028419d83730ab24014036824108de099c80592e30c5e40321b9c62b08de402a19dc1290362108c0288ea307962c9c13d850e8353005415681b100a6060c094802f0086092c211827d067629fc018862b0c7a48b43ec8d611ac611d4290826f1a3e021437983f50ace0e943ae83a126c20bac0f687190e2606a4881835d00a24edc3c9433b84fa0ab40d88183025211cc125800f08460dcc028946308de1134470839908ea14841d18be9200e09bc8a88f3907fe4b8c19381cd067607421d1c62b0c7a403c5f883ff25c607340e8833b05950e664028b4d0fb21f8c6f3881304de3ce21b9c2ad0362060c09492d3164e1f8c20884130916159c1988475254614d435483f7010a37b2198c8070fb21de443081a92869060e03592cb0ab1014e0218015001e308400781b1196e518c2378cb50c5632e2021c01503620ab42068043005e011c23a83530eda202a023c04709b2137c297852308221f843f587ed122a1dec98e939d209e50d41cd80cb04122102021caeb002a06c400780530292060c0218c3d05e63cc20c1c14915d6003c60982f31831010e03f801500a6003c09a8c4908464bf4028847328c605e4237846d089a010c2d5892b0306505c34e840d100a200c3f18411082619fc26d848d0f220cc42c9851286630524007898705e653ca0c1c14915d6003c79682f31871014e0d8800f195a1034035877d287e1dfc402847509ae1e443f68425249a123433f800f00fe014c60f811588de2622029c62b0a2500560298f6300a6005420b805308e601ac3be81830bda18ec6d48115066211ac399418380a63d8c1b9806b0efe201423a8521005e1e043bc804f04421df43f6939d0b224c7425892cb00a6108c97e94170a5e01441cc818311750e66319887e8307003c23984231a5616947bc8f8503063e0a1b9c0530173003c6414053802a014c05c863b0b3a3b340a48d0e817302e4029801508e60dcc47481491e610dce211807f06e60e647668d0f028604f40998d9900a21ff470743998c820e8a1b9c149015a0d4c76682b909be470c82740b980a6005405c43098c76226205cc00f194e052433c80ac80a72284035800f0172014c65340b9801e11cc02382fb0172319a17dd497184d02e6320840d00d61df4a1f877f100a11d426b87910fda10943c087e500fe150a029d2cb03b60c2200ac01500a602e208ac63b1dad02e631d8ed480a700542f6800f08e6525c31d88991a1e2bac02382f3199d005600780150252014c02a81151ee63b5c642828101720d1208ac129001e108c09f813500a2045414183991ef60bec4b64283850214341a28779100e43ec23a411598361ff4622405580aa3dcc76b82810c823dc42c0938f0c863dda02ac1451b7a364414086411b7616049c785c680a70054094800f08e6014c17988e90502204c3f5877b068a045402a828285e704a4007842325fa04d4056805104ce204c3f587e50ef6201c1a2941718924ba46544053802a04a405f847308460bcc474828100a6081430086f306e616bc1d18d991a1e2c9409c812f00a22f8c9db8e6106a2080a1d1c26b065d0dce1b98f030c7a3c1a1b9c6410c864022102c02f0ace160420987e10fd61fb43c3877b073601b4102804e80a70a04007805304d648cc1418567271d0bce2398aeb05e6525c66e42f3801e2bac0568017005e099c03f835309be14bc20887eb05e61dec2c0938f009e0ae47814353805e11d436e87d90d3a11fa179c02f0fc21fac3f6877b0736013c15c8d9c815b4d2c26f90da802b003c00a8c8325963da476a8f670502190c2c0938f1ed9005600784730846112c035924d0efe159c4028475002a01440568157112d02b6007806b249a159c23982f3015a23a414086010de60a0c9168309865e1562056c00f15d6011c056828118790bce007924d0ace11cc13380ad11d2180437981db050731a43218cba83b701ac3c08779005e4b2c02782b90ab104566348641196902b6035877f100a11d49268567001e2bac2978047187a4e3c620404780d61df43f684250efe20143c087e50ef24934a1f802f0d260dca00bc26b185d005623992fd164e14d4474898b1975003e0ed800f01a6011a007c00f008e0ab408180170362108c056805101f650ac00a803d00760d54179828302520c2408a813316c6)))) (q (q (ReplayFast.packedGroup 6 0x4c42078c00f08e6108c2678b028197003c633800f0c6632bc2378c1e810f18ec6334055802a003c0fb8cac802f4f64036401580aa005c00a863b005e10343be87810efe1fb43bc8805263a4e74027804d0c4a18dc23a83290412032c11487b3107a205c2cc864b0bc224cc25a4055a24e005602a8017010e029c00a8f6881931dd412c800d009902b615c82b1209e1e2481c40a7805e10343be87810efe40cc3f682d70ef240e4212939d009e0ad45b74015802a021c02a8017084601ac036812904ce026c23a85e700a2470490f80ad014e0324094860326ca518c3738b6d06022f9a064c63d155d02b602a80ad236a3b6a056c0150c8218f4085409b80da01ac017840d100a200c40390330fda0b5c3bc90390f82109498e804f009a081c06483b50652095c12987cd0ec61204088809b0ec9021e02a8f69002a005c02a80870efa1fb498e939d005e1e043bc804f0b72013405680cb06520824110859108e6108c0788051021a0ab411487bb0ede03cc04c817505a216042b180c282eb09f4236946325c61472086c015002e0154043877d0fda4e7401787810ef2013c2dc810d1a0e34c4321858123d634da086c0170efa1fb49ce802f0f021de402785b90442164402a800f08e6108c23785a51db618cc7c140f1802e021c3bf88050efa1fb49ce802f0f021de402785b900aa03c495186331ae6222a056cf690dfa216c7b3408780aa01ac0368087015a15cc133812900aa005c00a8423021a11d40ba818300a247040d08d191a6e04cc29482f482eb148400a812900aa005c211867509fa1bc40ba81a900a2063c290846d073906a6969813d1b4504361338055002e108c4038779021a060c02881a104de34620d0c05508de518c3fe8be70c561fec78f4183827a03f2086c017005e0134071804f044204a402a8015084619d408680510306063e68c814319a1060ea618179002200640e383f9244d05d6237860326ca29b43738300821b015400b802f001e04f444840ad814e01547b440a780da099c9e38014810f015490f8ed480ab005c017840d00aa18dc31d80870ac217dc20987e10fc6258a043c0550362228202ac01700aa01cc05680550c2e04a400b8423010e201459383a708e9021e00b8055017205d477f4055802e00542118087055a060c02a87770fde2c9c827943507364c749ce80510652082401880cb0452029c086405580aa1dfc0368c0101731f8c20985670efe3cfc036408780aa005c23980b90efe01b4043801701721dfc0368015031e1bc441d40b98eee1fbc593904f286a0e6c98e939d01960ca410480b91d9a156411489ed021b19dc3dd40b98fde1ddc1cd904f05720cba043cf3104ea22f202ac0170846015404387eb0fc61dec593904f29ea0142043c087002e0ab40c1812904f6005432c80a1017e104c34b8567019e02e423a8521021a0fcc12d80a708aa0734165823115660b9a086c4730846014443492d31bed02e600b82ad030600541af84d508462d343ec833112ca17bc0284087802a196423780a080ab005432c8017005e11cca4b88bd0c820cbc32182b90fa6076c6b7904f08ea04a437a87770a4213ec3f186ce808f09ec12082c8802f02e4007801700e6011c0508055010e18cc3128c6c810f332431d8c6e80ab005c03980470142003c02a85610cbe31b42fb88b50825015600b8073008e028400786370cbe31b2023c0170c2e04a40398015001e19640c786f1008e00c4315805518fa050c0998c3f0342312202ac0730062003c8fe846b0ace18f41b58cc0808f005c007865f18cd005e0078017008e003c086404788e60c2417d4017802a003c0c786f1002e011c02a8caf0c5e518c6634055808e063c378800f0c5618f46664047831e1bc4007946308de30ac31e8c24802f00540078017008e021c6374047831e1bc400786331171005e00a800f002e11bc60b4017831e1bc4007864308de30aa00ac015002e011c7b1805502eb18cc0ba405580e601540508b231e122c7c31b856122ba17dc9584175806619041ca86450fa615842098475057210141ea405580e60154056c031015a413c19c87750b621aaa056c7050b7e216202ac07f040a015459180ad01323cfc0c540ad80aa185ca2d851480ab19044564047802e005497e804700a604a409a81a900aa02b413d82a105060d143ba877912ce40cc3f688071f0e505c31b8174854306a4056827b00aa005400b8053026a04a402392fd0c160a0c1a287750ef240cc3f68807282e05d423586371ef50a0e05682ad0352015400a801700a605140238dbd04e648b437040ad802a005c0298129008e02b476a41a9802a005c02981450292011c21192fd00a200cc1d98b2f165a148ca0b937d10060e34403405580aa0ab400a801700a60514094804708464bf40288283152e2a540d488350c56264c3b8895d16a906a600a801700a6011c0f7805504fa051409480431006505c44a4055802a005c02981490252015476680ad8c8218cc48540558bda005400b80530252011c21192fd00a20a0c02a405380d60e6448793da808f4bf4019840d0c2e2ec4056945720660b5c81c80470c6e18942fb836b118d011e1a982b1008d005e00a8073001e005c6428053014200c413e862b19722ae431e806d197609bc2358c7712f232ca029c00f0cbe31a200bc015001e) (ReplayFast.packedGroup 6 0x32a064c00d019211bc6a540c9801a032479481490196003479480cf08de34a460e924d04de16fc2fd40cf84fa00340778a891a51032e006809d1ddd0326064809d019609fc00682f1022211bc6948c1d005e033c0858cf88223003421180ef047e1fdc16a8d288217055c078c3450ef61fac40940cf827e4beca1f924d04221e02065c00d1ddd03260068dcb001a2bac2378d28815b3a149698c80814f00346ca8aeb1da5027632f808681372cfc03840898a9a249a043c00d08de351202cc1f72362476a02ad3cb244d014e2e188f8809b1134465403583fe23244ac4015919e16f4469400f892620a48f1400d80aa00340078015001a189402a840d04e6178c89390db0efa35643f6879108da4c742818fee802b11bc0068055081a09cc2f1912721b61df43f6879108d64c742818d52801f029c893400d80a6108c239800f002a015401a80a7001a06ac03682670aae3f92006c42300aa00d4053806b013611d42f380510a4201b40568267025202fc00a804d001a021c2c38059028604bc7988e8129ee4edc5f182411652080a043c04d1fe60054006804d00aa00d4053809b08ea148403580bf004e003c23984230c7a114420e841b0af6126402c8143025e3cc406594f680b301346ef400d809a108c02a8035014e01ac04d84750bce014403680ad04ce014c0178015004e10345f68beb1bd23c245a283f300b216bc2c3824122ba440c0fe828503a600349ad405980aa00d4053806b00a60134036809b1bd211d4017840d026e402c23590010d5a141c02c80c90f99013602a8035014e01b41338557002900d600a800f08e6108c01a81ab022200d405f8053002a003c239842324aa12440268089002a495402986331fcd01362118473001e0054248925523b6014c07888751782190c424853d1fd100d605f8055002a009c21180870b0e027401a92d300a20454085824105fa01340948143025e3cc4740827b019e4edc380831c809b015404e804d00d643643be87ed1aae3fe498e846d122a140c7f6410b813a042c77f4115813a04460298fe4806b0274043810b009a01542398df71b3e337401680350c5e06141208df904ce4b8a04ec015010e161c085804d001e11cc211809d021a0974780409d802a014c00784730113108c2678ef8810f013402a8423013a076c9698051010e02240a18f3109da044480c862f20350446315863d203d022604e8088810f014c0439004821701340858669002a161c02986330c863f9c8f58ffc82171904026809d0c66406204ec015001e0272026c04d11c603c600a9257117d02762398b02810f0dcc6af404d810e03c44718643002a161c0298055005e009c20691ad0bfe099c0c186d300da42a43c2877d0f02088415e87d70fda1de49ce804d0b22175c06f81ff03a61d8c0858143013a0e1a085cdd923d6378a078c01503ee238a065c6f50975021e3208015001e11cc21180ca80a7015400a800f08e6103421192fd00a2021c07880a700a601b404d931f2636052423a94170c1a02b429784d9021618dc2f9818e8217042c0ba81112422162c2684111a02a4ba4734410b9bee36846d78dfb0b160212078c055081a03c400a800f08e6108c0d081490216044408a81a90522500479841a9822a005408581a1029204d405f842325fa01447668eff063629943fe8aba822b021c3348015021606840a480bf010e18cc5ee831b1e65044608581a1029204d4043842325fa014400a800f08e612447988b6b1aae045413d83f317f2296408886cd0ffa0d72085c1a1028a021c00a81a9040a042c6fb8cdd0bd211b43528df0840b06840a28087084600540078473259a076e6fb862b1be506a60d08149028a021c00a81a91b42367c766858b05024e3c47741a98342051404386331bc10686043805509aa00bc1cc87d30c6624dc23a418f8f9a235a043c40d00aa021c078c63b073209cc2f1912721b61abc3be40878846015497e8051002a021c053805300da026c0a48475282e02b429780f102ea495c17241759d9a3c0c2868efe81e3015404380a70136505c98f84d5002a03c492b88c281e30154053806d015a1e62043c42300aa4bf40288015010e0ab492b839902923cc413d83f309ba355a043c087013202fc3058055005e005407885af10ea05d409a814903063cc40c787d3282e0b920c7cb290b2e38520c1c0150b0e0154a2d80fc82eb015497e802f00d60e643be87810fa61fb43bc9417263a4e74027804d0412089410540f1810e108c97e8051002a003c239849101e204d46ab947d022b12443fe8e1481e3021c2118473001e0054248808980aa4b2c7f94087810e2b5c26a846f1149021e044808701e200542c3805509aa00bc0a4811528b6369a08acd9f0fa6230a078c055005e0e643e994170871022602a84d5002a0ab492b839908de0222043c42300aa00540078473010e334c065d2cd1fe5021e00a8055010e155c133922d08de336a043cdf30c82367a02ac055010e003ca49408780aa449c065800f01e1015602a801524ae003c656405580aa003c043863318cd021e0078cae80ab003c043800f00aa4f64065806d01e311ac3bf86ad1951032e07880cb0c4a04540078c1e82230a74165410da59a042e13e91ac81e3032c156855f002a03c406540f3811a0ab404b802704f60bc42cb883f0af6)) (q (ReplayFast.packedGroup 6 0x1134465892f11fe10ac1c0924c857b24a448c88cb0b7e0af477440638892018a00dc01f0486078400d948a80c7007c031858f22a5135e268924d1e8a19047a644d1a49a3b42267c08f244d0cce06f8333011e454c93d44c9889a06641f844c39dc214a477344bf8b1617fa23fc04308ce4d9423f44bb8266050c6bb447f87ee11fc25ac63f0c863e4224fc5091dc9124686d8ee0891b05247a444018802364a105cf8f041634e2243c6710c3d120630f846f054511fe77082331dd111567d48f532886372206cc48701b110e67d28fab101e3c92215cc7f1e9a089c7684425854a3c9220ecf231e5a3b341738c7285bb24bc47f893112321b0439782dc871b0e34497441796ae2e0c5c590c7171d10167c88fa51f56431c7a643f79f2a3ed43208f0282ff09f492b846702fd0fd619c83ca81b3036425f43f180623d321e5cf291e463cb48638f16876b16042ff411b9ab6396408d8ff08683246c3a3893e81d303a41da83cb15f23a72175c9731ed9040612182eb07e204041a043dd85623c0a07cc0f900261c3c81843d587aa1d0c3a3894c87ab248439d892287a7215425781fa8563239415888f686631d243a2892081d30cc40748ea4879714b42928e9a876b14d458285291d650ece42a90cf03f50ae615c85250a5e3bca15ccf050a523bc20bec2b7057205f21d6d09b0eb5064e0c9852b291d0b461d182d0874f246c39c894287471d1439b894e873b24fc2e188cc85a30b444a0436193ea27bc1b089f286bb0d741b5439b8572232a089c1130e8e1ce44a7435f86be3ca21b3cf290f2e3b32179c36705e509b6136892887330e64513874714210e663a187410e76283a1cac1c9172607420afc8d502be234a1c6c92d0e5224c21c3c73d1e510de62158735144e1cbc5074375922647b43ad43698f2e3ca21b3c36706d228821b3c8fb06ea241a152c2a51e51044e49087311249005600a85c30b7e251a022c113008a0d9c1bc88fa84233c1c1088d1286ff247c7974377aa4e3ca21b9c1490266398a1b5cfcd1bae510c7b0435f8292050c6e6435da49a3dfc7bb811d1b810d160188f84867702340118b2101890ce647088ff06fe0da449787df12110cc632387c6826336540988e0a830b0614a0b432f8896252a194c54f05f6249a184cf030a5e3be217dd0fd0a4622da17ad45125ed0bce46d88dd06c2237a0bac171027a05d2173c02b12090b5e01592330b7e42a216ac8731a550b4639d893e828f051c3cd42cb8efa40cc45542a180561992141c1730a464b7212eced124823ba212dc0ef1dc5096600e90ea84a7323c2e8875a849f14d42958fae81c3007499880e08493349c7688f171c4e046c7a542319e063bc44078ef284533f1c7ed880f1f9d08662608972834305140d042119c262a64786420b9c722f946e142098c8638fc5f28dc8840f190c7d04205a10e187a0edc06d0efe2014a0b8f9883535394721417f847e007c10c817e834314942609202831f056407d801f011a4edc5a8948310410616402882509c9060e87081ce8037454c049801a8303053c8d14111a0c613a2068c14f014e166c95340cd896e029a065c1590bfe22bc90640a7829e04442ff4087a896052c8c6817b06ed010e06580871712518c0214087810e11ac0068f290196495c0c080cd28c6010c06891fd0fba159c92680a68303003479480cb24ae060402191fd26ca159c3738183029e2e841804183801a029c92681331c810606a3180ca819b0034066914524b903363e08137001a033474e41758a5a50a2067c4cd019d04de0b8867a82231bdc37384c9254d042e09781331af103c62ff818109ed038e181930c819f0d1c4f540c98b020a041aa8019116102be24784951059029e0068f54813b0f7429981b28087010c0068fb88087033c0648073001a027405380af015a00cc006810b00863204078804f249e088407182491e5205242dc8bac81e300343bb87750efe05d498d8e288087003409b800d04fe055c0888043026a03c4623404382ae010a0bad03328a21f02021c27f1026010c3f04111957201aa085c00d02223204742813f022902be04e800d0216029c04e80c90aca04440068e8524c238a401981751e52060c3be903324ca02ba0c1c26f277905d621181510fed04460068111026f3ca40a48814822309fc08890330f8211ac30181690ace2a6c92680cd101104463be87e125f64c6c208824f1c010336019800d24ca417c72240a7813a0324039800d014e02b60188f5a814f033404e80c9001a029c0568f29029204446408115975a16e49ed4111801a2bac2da8c34815b108c226800d04fe0fcc0568db31902051498f93db0c1e1df2056c033001a2bac61a85b5025204d46bc80430eea1f8402784130442159c0fd909b13bd029e00680a7015a36ca085c5051eb5033604e80c90aca00cc00680cd014f09f405340cd9b663a1427f80af88d63d62053c00d15d602bc544409d819202740068ef51da6033463280a70b6a04a40a48f29050203c2066c00d013a3b4c77a8b13162a032401980a702163ca40a4925f00d650fc926877d091615a481987ed265203340888e6d2896382c8fb8aef131d0446006817108d63bca085c00d0502042c736815701f6204ca3487eb1c161e1c98d410b801a498409f8e0b049e50fa053c09d014d032606480cfa4ae) (q (ReplayFast.packedGroup 6 0x9b47c88b91172a3d347748d3f1f4a324c57582bb031505f61f2822b0e960cf4874902b041e187a08fc11f006a01542f6804308ce137c1b686f10da611ac0be91db09160d820bec5ed0086119c26f836d009a00d402a811f0de61bc4369842500b211244ef411f88de015408f801f0bda010c23384df06da00d43a5804d0dda426c35e81ff060a0c0c46486da823f010c2338055009a114415e40e997f6014202ac46700aa084c0f6803508d617b402184df06da17f42c585670dc61bcc37884170796174402e801b0e32187c1e182f280bb162c202405588ce162c224804308ce17b426f836d0da600d4378858b08d6159c37983cb00b2016c2fe86e300c6010c23385ed09be0db436980350de2162c235804d0ace1bcc1e580590dc6105c9d480550bfa0174188908727b2275c2dc89fa80bb17f42f684df06661f7c1aa405588ce00d423585ed0086137c1b685fd0b16159c02686f30de2113408f83cb12320e6c1bd84d0809b09f43018035009a0ffc2f6804308ce137c1b6874d014a09f492b86e30de6159c02d846b058211bc0ec84eb006a17b4021846709be0db43a682c100b60fec1f5827d0dc64ea40bf91530c3e14fc464808f00a901368fe846b04fa4eac02640599f223eac7d284c10a4605248dd404d8bda010c23384df06da00d437992f104261edc0f69257089a159c13e86f107e900d6237804d2422162c01391db24ae17b4021846709be0db407480a500b24b3437e90e709ea13bc8558fa1006a101c19a805d072900d601a84fa80b3010c233804d01d217b426f836d24ae01640fb86610d960c842d48486809b11bc235804c823f1134470404d8bda010c23384df06da03a402691fd014a180c13383f7089209b40be404d8bda010c23384df06da013437380e9023e1bf410282170642135a10bc5ed0086119c26f836d009a1b9c074811f00b617f437e80a5058207641cb84b90d0107662f684df089a0fc4031c21b0e3e27849d4830503b2133c10b404d88de11ac2f6804308ce137c1b680e900c60134301828114ae0b0c1e083810c3d0136031804308ce17b426f836d01d2100402683f7003e0294301826705020c8421c8959006a16a4330884280c7010c23385ed09be0db40748401009a159c102841700c60cd400d86e90805018e2f6804308ce137c1b680e9040a10042b384170bfa018c026c0a50bda137c226892d080a24a422a804d066a08ac1f2902b125616cc28144558b823e446498fab1dd234fc1738fa4880b11342b3840509ca084c0cc440184fa10042b28603072f08fc00f827d01d217b4021846709be0db42b38205261a0e5c0fc88c90c3e13ac0bf440184fa180c07485ed0086119c26f836d040a4c3420082c184260b0430f440188ce17b402184df06da03a405284c881d311ac0744381a13e1954330870285c33e5c7c581851f3103a607491fd05c10d8600a82f99f4a3e440c28faa85c303a423380430c06099c1fb84b5092105f67c888531f5503a623585ed0086119c26f836d0bfa162c2b384d902fa425c0f680e909ba42741c040e985c2119c0be85ed0086137c1b6909709b203a2170c46702fa084c0f685ed0086137c1b684e909b217f42c5856705c20be437382ff00360d841c0c2f308490d8684e83c30c3d0d569ec836108490bfe5ab8b1107022cca17cc5fd0b12162c2b3870307961b3417942e18086119c2f684df06da1364274817d03c2162c2b386fd0dd2105c00d82e1102250c41aa82f885c317b426f85670b16105c9d482e1011e0be620084548037006c9d4417d88ce17b402184df06da136424082f901d217f42c5856709ba0bfc0be93d91e061246261849089bb044c7a98f3507023c0a074c6fd0aa603a41a083f685f3119c2c5844905f1135e84386da8803135c25a840085f3119c2f6804309be0db426c848105f20c4438f850285f3137423385ed0086137c1b685fd00b6136424084e90b120be4281cfb509f712d4774438184ea48ca17cc21b0e3e0c141c082f889bb010c23385ed09be0db426c84810dfa162c2b384dc89d3119c2f6804309be0db423784d909d20f94109930d216a187a274c58b08ce11342f6804309be0db426c8567090213ec0cc84e889f7119c2f6804309be0db426c848108de13ec2c5844d0a064274365930d079a429c18894db0e3e3eac69f8f2513a638f2281c44d0332044c7da44fb88ce17b402184df06da12042c5844d0ace1bf426ec1990809120685b85c5060a0c0c986848089b317b4021846709be0db42fe858b09ba08fc163829b08921362275cb5717062e3c51d8ae489b308fc077858b09b113a67c88fab1e9a28ec74a44dd89ba119c2f6804309be0db484b858b08de0fc422684670426139649685b71255137602184670b1611bc22685ed09be0db42fe84dc89bf02fc5bf42438486454c95b44dd858e0a6c26cd06b0e3e0fc21b6c36d0bfd11fe41f9286870303ec50f420586220f041de820486db162c233860504fa0a041c081f303d6010c21284d908fe1124033892f11fe44541b683bb121111fe23f86050702162c0f584d908ce1124233804309ba086c5cb44dd87fa0fb400f846722a62b9a26cc04308ce181413e82810b1610940f985ed008a217c22482dc870318141c0842b83d617fa1c0c5ff08ce1814140827d0086159c2c581f3084a) (ReplayFast.packedGroup 6 0x11bc23385ed0086137c00d8875006a476c92b81af0d1a02544b4846b0036015401ac46b08ce17b402184df00ba006c2c085ff0dee1b9c43a94630c06025433684b7006a47ac20380d104ce0c840b180bd048e42e416180630c3e0c4c2e585cd009201bc0f481c3011e225c25d81b6817b006c2c0805d0c06518c01a91eb0bfe119c2f6804309be1bdc3738875012a19b425b840701a2099c06e801f017a122c0658403065a0c1c9b58991097a11fa037c3a312861cc449f405d88d601bc00d858128b6119c021805c82cb207c496416387824c3206ec467003603742258e48824f207427041258b5e1cb2088c863169d0366432921c8023004406c40e3a0d60f4a06fc7ad06350186222806081bb00d49f6817c817b4d2c124406fa8c6006a01ac01b10ea17b4021846709be00d492b91db035e1a3403784990dce19b404ac319032501be235801b006a01560d786d323b6122c021846705c100d6235804308ce006c01a805528c6160425b93d923d6091c17e88750bda137c03785d70b420254066861b017902562f684df0bfe1bdc373866d096e4f6400f82492696122c0658721012a02f2065c313060612f490983e6817b044c7ca8e97049e077204ac5ff0dee17b426f90310196082c1038ee280df006c2c085ff23d6518c09280e324850156235801b006a1604123806f0bae186c02a405da7b23e5c0ed8f8a80ab010c233801b0b0200d4123806f0bae168402a805d13160bf443a85ed09be1d6c3af83750a42153c0ec80dd017a02540bd812681bb17b4021846709be02f406e817717b602541b140bda7b201b486d877d1f1e34e471c837710b901be00d8581006a017402a80bd0b9201bc3a585fe80df006c35986b50086119c2c0898b27b2091c17e88750bda137c30f85ff0a7a1b4c336806f02220c4c25e80df282a484a088c01f0546454c18b9313097a023c06f40bd80ba006c35986b50b0200d4123898b05fa21d42f6804308ce137c0f18313097a05f4371866d0222025406f8489254e02dc05e87168223010c233801b006a091c02a858100ba262c2f684df05fa1ad40f18719062612f40be875102c64f64369806f10ea1acc371866d022203ec06f4163a7e205940b181951459037e06f84a913221222088c467062612f400d8247038101be7a28f491e2e3d2c246811100dd078e8a9903683832144a0a848881030704033405d8086119c02a808100ba4f6423581e50a9a0d040eed0db1f29020600d85810102077436185fe83bb006c01a80550b0205f4092c683048e485435d90bb060a0c0c38b82a30b92187a040c5810502015c42d4055806a09f49d5403588d6006c01a804308ce1604092805523d6180c13380630226006c23385810896186c2ea40639a86325c78182cb00d9015602e80350086119c040805503ba119c03181e7065d064e18a82a30be905967018163061622740c98ee080ab059402a812500ba006c021846710ea16042f684df03ba08d43ef885f06b60c4c18a83750c06025402481e883bb049400d858108ce161202ac04308ce00d40928055066215341a041658086119c00d803500ba02040928581272e0f5402a875b10be01140f38584824b006c2c08125048a17fc9218164836f3ca468d8ecd04123cb20b2c01b0b02010c233803500ba018c09285cb0bfe079c2e986c30102187c1c7894a824b010c233801b006a017435088750b0217b426f844b0bb216840be8683024a47ac3739243242a19b41838303132212f498687df054612242778165065e3cd2092c17d0d06010c233801b006a017435088750bda137c3618081036e1b8c3a8866d03ba078c0f8832f01be023c0fd80dd024a02f490941fb9c0606540b1872a83e31f7c18983c5097a0afa0f1c44b06523e3a0eec01b10ea17b4021846709be1a840be8683006a017436181b70dc619b43a880810b02112c2ec85a100c6076419781f103c6037c047843107c2484c02480bd0d8907663ef835b062605ec04a84bd231a0d8a0dbc1e500aa05fe2a683a682fb0ed400d4165874e0eac26183d9056e047e15a88f081d3037c4c88093024a049c0db853901671d2439b89248127291c0b287e881033ca420e8d1a80c746d400d405d803601662c0945a80af4854825824503f501567ca8fa91a86325c78182e71f5d01360e38a3d039900d6979801b88de006c01a858b23b6122c2f6804308ce137c1b686f100aa1b4c235804d00b20be2026c0550bda010c23384df06da00d4378801b0e9a11ac8ed804d09060e2c908848b0aae1d5437686f30da642e402b85f501260efc1f682bf0102048c7c78fa3101a03a2026c467259a006e02184671f36010c23385ed09be0db402a80a5089209b40218467089200d42f684df06da0154052804d0dc61bcc37885fd00b611ac102805d0036018c7cd4059814a005200dc5670bda137c17f801a80ab17b4021846709be0db401a86f300aa047c0be817f009a1bb4378805923b648442ab805708d6122c36982f903ba07a424284ab05b202cc15281d9093e1904a9341d9914616f444f4093a91607a4121809309550166235804308ce17b426f836d006a1bcc02a804d02fe1bc4369842500b21124136417f823e17b4021846709be0db401a86ed20e505f623785ed0086119c26f836d006a013408f817d00aa1bc4966844d1232))))) (q (q (q (ReplayFast.packedGroup 6 0x10a026c045006a006c00a804d0a363c0c00f80ad008600341238a7d01f1013600d82a705023c0c0f2854d0561011600a801f003601141238a7d08e1011601a801b0092014c7ec8d4b0b2a3bd2013c6311fb1005601a801300360a9c02286fd004e00547818f350a3602b400680b300c617f40218577014e49f408d4015808a009c01180130dee1bf4373803500360a9c8568015009a015402e867d0cda15dc23840558126044a026d2550dee01540474015808a009c01180130dee1bf43738035003600542c0804d00ba19f433686030aee099c0af404d802600d40228027002a160400d90ad0226013402b40158dfa008c37b86e7003642b404780a500ba19f483c93a9002a3bf2047c6b70225009e01385810026011437e80350036023c7818f350a3602b40068063012a19f42bb80cd023502ce46c8633050e35c204acf030b020a9c04a82210aee18cc6b88c11199a37ec066812f27b5029e37e835b0fbe0c54053408f8026011437e8035003642b4047838b27da01bc27981bd036e536c05983870c86042a059cecd026218bc383408f811e009c009803500360a9c8568113009a024e04a82452095013600d8013215a00d408986a104ce1604022815f0aee033405983a709e6412c870804c811f009c2c08013008a1bf400d90ad024a0e2c02b806f09e60e1c0db89770e6223b41b78916804f004c02286fd0dce00d400d82a7215a023c013858b23b602f427a84ef00de3c0c04990ab064219f483c86130841024e04a81d10f9e41fa047c013006a006c0478f030bb60342047c01b215a03a402ac0a508a60592022c035002603d4140808f0036037400d90ad008a099c00d86d30d061c0c3668adf00aa4fb4049405580aa09447e58193253e392a049c01b215a190c15c817e811f004c07a828104ce023c2c0803500360374856809300de044c0e181b706be190c766862f023d024e15390ad0d061c0c36693ed0d42024c0bb83cf0406025406240f5811e00d400d82a701ea004a092c057022503d62c0801b215a15340f2805700de0f7206ecf0301ba02b67ef85951a9d023e01a801b002642b4056808f04ce0a042fe80f523b602f42a691b100de0794366893b127e243456f85bd177503d600d90ad01ea03a4052838b20f201bc00a81c3037a4fdc1088369009208a2074cc310225023e2ab80350036004c85680f5033a023a056c0350036004c05682810bfa33f4074939123b503a615390ad01ea06740898683212e1c0c04a86cd018b03a476640ad806a006c1538013215a02b405e854d00de3c0c0f282b0815b00d400d8013215a02b42b380c5008a03d678180dd01a1031634183b2815b42b407a80ad014a011406240f5863e014c1b540ad815a031606e8f02815b42b4047c0e3022501760ac88af011e126c07a80c480b705340914035a8c600d202acf292a4e01ac3be903300aa09bc0d440558f7a46ec2928193193a47346a4403584fa180c009805b24ae02b413e801b00aa029401a834508a6066481284e480ab004c02a805d0dfa495c0568f3504fa006c0ca8345024a07b4179412584fa4eac92b801b058e114c09240ad84fa180c009817d014a0fa402a86fd04fa006c02d8035037e3ca405681ed08a60ce2056c0ad08a6066201ac3e9047e00d456c82c8837f006c0b1417d802609f400d90ad032a044a02ec6fd0dce0d6c3ef814f062a0c0202ac27d0aae07040be827d00260174301827d0036016c853865b00aa00d61f483f90069017613e81be80ab034479a8567214e01743668adf06e601520e0c17d04fa0fcc0dfd3ab003603441a2862b202e35c48078ccd037e047414185bf1bf60bd473540d19fbe3f6c6a780d11ec106fe80b900f218e3e220cec54d014a01ba0bec01302fa006c0ce41b791461cc4453419d814a42b4022417d8026006c856827d02fa065684b8c29216d064e7e585251fa505f62a688c482c718f431780311f05057e0b1800d02bd058e68480c71dd9057e77b80c71a15047e785880f1e1d03e66a180c71f6d032e0658f9280270ed400940dd8c66405c6b8900f05ce333204ac2b707a2047a009c4bf003611c404a9365003652c400986bf0c0a099c07c80dd008503e601f801f0856017c0df81c509f90376229838c81a30e246524095812a4d9400d860504ce010e02182331fed025604a83d48197197c6a64035847e00d2022c54d00dd004e009804480a718a431f8ef68093190c119862f1e21011600d847080873f7c0638d4e8027010c0228049007e181413e82f703ca1534201836706260eec00981e711f9004e00f805f002623f2024c01b0086011435f860504fa41e4024805300290126a5880cb00de01241b881bd06fe46343e440538c0a09f4022804320f20c8400d82a70d7e52c42c581f303ea4754029845313c223cc49586112039014e037815f00920dc40e280530f922a741bf40458bfe006c3028045012a012c13e82a7033e07ac0f2854d073223dc48d88cd073a08b204ad06b0bfd0116302842b0c0a09f400d8045012a0f5400a80cb9e0614c47ed4095803617b405e80950e461c7418186530d7102f6a0691da812b215404a40458c0a09f400d80430bda162c0f98367008a0f1c04ac45305b901760ce835c80ab493469b8f7f1eee1f9c71b404983860b42021c2810c0900d607c91988037) (ReplayFast.packedGroup 6 0x1140ca81090036013408485ed017e006c00985490de24704562812902b2056c035877d0f3e06642ca8d1d04ea03c20cccde11ab248a472b41959a5605f62ca8f6a80cb15243a94045803201140be8efb1daa3be42608523023625cc6cb801d01f601920bec045003205ee084801b0193261477e40458212006c022804d9aa616547f740458032042400d80450c663daa022c0190212006c022817701f60074006806501924f6469d80c71f3d011600c81090036013402281778c6637846618fe6808b021c286863300890066777817702f604247e185490de22b1472091c102b60064794417b82f605dc0be8f591f8a05fc5758dce82fb3d540bd8177021205f47e1419384ce0eda0becfb902fe372c0be82751e521bcc42d417d898205f20bfc039076105f6249814500e2491c3c1856720c2472a0bdc109006b00d43168fbc82ef04247778d45003605d62ca8fc082db052438440459bfa01ac3be80450c82404a022c641008905968dc816e82bf1e3c03e408b82a6022a084c109013a3bfa0a0c469023504c6233811a824b119c780411f82ae074208dc00d1dc5045e2a48b09029e05e4a6181c9039a0ff4847410b801a023c7714109813a04240068ee308ce1fe2084c09d1ddd03fe260852320c903e61398071255e1df207ac4691ea503ae2348b5681b7055406d40e988d23d1a06cc0d92871027607494971aae027407480d108ce16547fc40cd819a0342074c63b0139037671d937f1e41036e06d9438813b02747df40db96a2511ca3440d98046054c5a8895a80cb091c032408ba2122d44045819a813b525c04e40d1801a3e72066c4671ff1031613a806c816737147cb8e3b05da3c82056cb511125016e0bd835100b5029e260813f0a4e4e2a052d0870426042204eca371a890256869843327f9018ea5883d480bb006c7fa405380a63eec029801b0c5e3fba029c09500c60174052852d00a6004439380350e16029c0568f29080e0f5c05982670e4e0f5c20380db00360272059c727003608ec13789f6815b036c5a540a780a60044052805d00c600d405382810bba099c385852d00e21df43ff94ab0c62382a053c0350e1614b4393801b04764f1c20383d70bba284c4d1801509e64e5a04eca13215a03c204ac06300a6006c0594063814a014c008805d04fa2e2400d8f2900c61c2c296872701b6006c794826f0129018e1ed852d027a018c6a680ef194601ac3c187b1287a06d40b4816d01d6392ca1c8dd480bb029c0528053013a3ca47dc805d0816050436c80fe80bb14b400d8fcb0982050402e409d80a6029400880ad003602cc3938553013a1c2c29686311de204fc062826700e230143be40c5898204fc00d82191b2a452c41785170a3212c40b4816d1c1605441be8298813b14b400d8fcb1dee130409f897325f637543c187b128f202747258169153502ce76986311ebd02b60538011014a014c0568629016600b405e84691f1902f6602834c8167102c0598d471a9604fc42d86d301fd02ce0b8829300f61e2c3bf90f725f637340c38fc6815b006c2968fcb098204fc97d897323761e0c6ea87430f6206cc0b4816d1536392a053c011014a014c00d8f570e4e154c09f84c11ebe1c2c29687270bd24bec8dd877d0e861e4444394b11109029600880531d31025611d89fe80a7190c029408388d20142029c08300a6004400d862f014a3c043178529003602540538529003602b409e90d8815b00342348f26814f29a475e4095a1b611d41338805012a33b2052c62f0106006c02b40958dfa024e1378e82810714a40088727003618bc0418d171cee005400681711dda4b74637808f887e2a9a041c62f00a6004400d8eaf1712356434c806382ea04f43d740538c5e004400d8f6b1e0214a400d805301b2436202ec6d92375014e31e85290036014c97e900708ea20143bf90f7030e37aa029cec3030e36346618eb8808b35ac42e8e64804f11a47cc4019826609bc1a3821f00e20a143c2877d01061dac3cf8169022d00460088fbb0c86004400d862f004e518c787401180a618c4022805300ba018c047846901263ca4205870b0e4e006c04a8ee10bd209bc052814f298605e43fe94d7003200446ca83c7028601c44dc895f10de1df2052c26f0bd2382c35884cd01490256022805d1e52014c385872728c60252052c1330691025613780ef0036113413e823b13f9024e5c48eee811f01740478f2900c6014c393809304de08c2049c40b1e52518c049408f808a092c02e8053011e518c777408f8c522eac04740938c5211ec7e3408f8e4e006c020801480c73d5402ec62f00a700d4321805280af00342348f5080a7006c0298fc08083239c14e827f07e60b3c11e80410c06181481486e90f51014e0228053003614a400690db08d209bc79340538036014c5c48f0080ab006c7804053808a006c0298f010a52006c31e807f01de17b4a318469198a401c1a98fb280a7006c76f94630c7a3e0a022c05300aa0114393859514ea004a022c72700890156029872700362ed400940538e4e01362f680bf0025012600d8d58808b092c0094043a67601b201ac01b1f81009e31e8956802b012402980271de9004e01a80450026013437e851b1e06005400f801b0086091c056800d01f210fc03290bb1c91010e01a80450026013437e851b0036)) (q (ReplayFast.packedGroup 6 0xe82096c4a10439049609b905a808f12845244005800a011c08d4057825a131c1388056808f011c0028ed4808f00142338046823f11cc0844047834e0322002c047000a03d2004c135098e002207ac00d19210016002804701e900262f4826f068e00244c6411da3b6156c51240f581ea119c65740ff84fe1bcc1d683a481eb03d43128cad08ca18ac07f81a7197903fe07f81a7187503fe2b586c9195503d63128cad0afe2f5a023c005008e03d4234862501fe03d408f811d0c56355208fc11d086e48446ab411d8bd20a4ca81826f0e7903fe31280ff032e18ac317858b010a3fda07fc1a701eb1894078946301a103ce3e18d3a81e300345184047808e11a4013846f008d035e23980d681d711a40134047800a03ac02380f101e618dc7fa40f3834e009a078d2571ff1011e0238473003611ac0158fed17aa148c3a7811d21b639546ef826f01e63cc2023c0f50c6e047c078846b001a178c1399503050a011c7cc80ff0e79047e2358feb0a46130408f802b0e9e178c13991272a061df414287910bea3cbc729827b01e6053444181451bb9047e13c906481eb03d497e8eae81eb03ac006846700a20a842d140f1886e167c2c382410bb1015e02b869e81d7356400684671a75035e00d8f9c819713045794057868e20aa027c2710ed1001600280cb19064bf402b804f1e320524061c12500d5020e3be9033023d013e02b8473009e020c00d80c316863a3c78f82e30da605240d687d5083d013e23980d70036013c26a8215029208da06bcf1f0292013a02bc00d00ae035ca3184690c4a3d3a06bc0d700ad032e00280e90196320c0b6806b0c5634ac5b08b5d0529032e23980cb010715cc7b58f191ed211ac07f8f64809f11cc0278f831e36006c4f88f8101fe212a027c06b0efa40cc239863d009e006c13e8d351d1e3e2443993db07fe12ca027c6371ed10016002824b25fa013c0418cf501d63a3c3e18e8d030e18ac74540eb99ea11cc00d8e8d0bc609cc31b950301e23a2a041c27b09aa11cc5fc83f30da6296436680eb27c603d40418c870c6e322400d850d191618bc646408389aa2fe413d83f314b21b349f180f5098a020a07ac27b01e903ae00684d525d20b4c0758f4b09160612041cbf904f60fcc52c86cd09aa4f8c04180f58482061c48182970dfd03ae01182d3011a51a41a893f5094e21f2041c27b07e629641a18157013211cc041801b031208840758e311f0204d498d85e322e61df2075c0eb27b604d431b8e3281d718dc699408396ea2dc469a8e35026a4c6c3be903322e6062c12b8872809f015c04184690bde00343158f4c800b4bf4002404188b205d2002c24b000a010402780eb001a18bc06b893d01e9035e315800d08d23d32027c04f00af11bc02b404f800a09ec26a816107e6013c6df8cd1186635d4015874f1129013e06b804e82c307bc746816104e6223a027cc83009e34cc31b8d30809f4c7c3c087790efa40cc027404184960014006827b008203ac743814d08d23d3c6d88273028a223a075c0eb02ee36f43e18cd082ef4c7c092c77d2066473469540eb98361f0c64440419d0e092c002800d01d601040a28dbd19a2178c13986372a0636ec078c285008d010600680eb0496001402040eb88d211bc7a84041829a09ec02080d71b7a33442f182732a26011a06bd31f0efa40cc3c2876b008e0a1416a8c1b191201e413994d0808301040ef8dbc8083010498f877d01d64c7c3bf880501ad03ae7c085e304e6220c235879109823de206bd4170c6e0b92020cf870c6e3e0a002c00501ae03c40a6804102ea03ac0a2855481d70494075417584f62d0c2c0824117c5049698f877d2066134c08fd1cd0c5634c206bc473003600346458e8f1b7e3d441f9931f08d21df43c08d3520661de4027c02b10e60a1402782212205001626a81ef01ae0014078c62f0c563a4474586f3168500162f48473003609ec02080eb263e1e143be876b206603c426380050f22002c441825f08b218ac33740f1988a473467240eb99a24f346194005898e17a498f877d206645cc3c88255000a01e46954041801a03ac02040d788e6032e00d8f6a80330544178833a802b0bc42dd8a9b16a21c3c06b831c8023004400a80f100360252008c01501e200642328010802b0054771800d1dde0056078801b00321c9c06592410029032e00c864301e20064008846d1a8a03c400c801108da165406540f1823e3bfc08f890101e234340068ee30f86049208fc0f10c860062078ceef1f7e28dc4808d44809b003469d4019823e01342328018809b0134078801b0c66009a078c11f009a00640788019009a11b4232800d146e34ea08fc019009a119408d40f1801a11947ce40cb8036032a026ceef003211b46a2817508d60062022c0fb023d00d60068f96804f00347cf4019821200648f38027006a3b8c0068026806b490400d91e70c8200343198fb2804f3bbc00c8109248200d200cc1090032011402680271e063b5407885492382056c9eb8b4881e33bec01c8ef919860ec46cb402780320114234800d1e8e00640848045009a009c006846900ca3e82013c00d004e006c0bf817681d30034074404d808a0064084801b019211a400686411f3501160848045009a3c0c8e081291df615243788ac500d61df4686885d1c19013600c81090036) (q (ReplayFast.packedGroup 6 0x276006803501ae00d42338005001a18dc1878f9a809f3cd40278e66811308fc187802105de13b414f829b0a3e0404a1140518a92028a01ac089004e0034207808900a2001404e8089006a2e1c093409d813a022420780508147053c56292ff189e4a9c3728499250a16344c8409d81123e74044800501de03ca01ac00d014600340448035000a103c07780518c66189405b8eea806b022401a80510139028e0448f9e80a3014400284730022028c064922300090326239800500a2004405180c184fe53f2028c0a301120144207800d016f0014319862b04b901460448051014604fc08e40a38112009c04480d1001a0224079409d8112009a04ac8572779022604a8004802f009405b841a800b005c04e800480a700ac4608078802f0274006801700a6022405180c8802f005c04ec0a3055a11cc04e409182a602340118b5127ea030443680910639028e07580a301e903ae239801b014632bc04480a308d2165460f40e38f1222aa051c017014618cc00684730167006c7cf40a3802e11a4135806d0efa40cc3c08779014618cc23980488147206c43940939fce2bac6f040898112028c0298017000a119405980930dfa09fc62b8473003633b440292a3197e18bc23a87d1198102ce00280530112119423484730a9e0bec2078031124e16bc2294089802e022407a408584fe04d43798253010902260518053002e001405980eb012609fc23480890dfa260c86f80f0811311a40a680e304fe0fcc09a80310b5e103c239845301fe2b7404440e3a5d2329c5758c36816711cc002801700a6028c07180b308d202840ad86fd21be09fc8e080f1806203c4676880481e318ac23a8cbf0a523332071c053000a038c075c46908e6006c05040e380a6001404980a300a6005c00284691892038c0ab827f0fb632e498d90c11025038e3ed8cb915d630fa051c00d00a6005c00284730146006c06484670147003400b8c91002e31d423480a281bb16bc01840c983623252051ccaf1136307a029cc67002f005c23980530211015614a806a80a7005c23980550146001420780dd00a63c0a02ac017019211cc02a40c98146005c002835711dd028e00b80a31df24bf473740a3802e047c00b8005019211cc0518f03081e014a064c01701460c240028ef915d611d44028d970efe4ba498d8e0c8147028c00b80050192038c7668ef9029201ac4888efa819311b40518017000a0324071cef915d614346cb40c988e6006c7808d0d11363b32051c11f002f028c00b8005019211b4071800d08d203741278475100a1dfc3f184110826122c2b3806b26ea43dc09e8ebd1b4a0e0c70d40e388e6006c2348051001a518c7cf8065001a18ac3178fb481bb1bc43a9852109e211d2064c0a3000a11a40d880d08147005c00284730496032405080310036037405180e30fb6340c951852b100a436c3bf826700d633b409e86fd1a49038e239801b0c56359a051c473003600ac16b879d04ce416c2b681690822104c2b3860901c6068c09294390c5604446c680a326f9038e239801b0c5618f480b40dd88e6028403280128193005c0028473014200c400d83570b5e05b401880a106ae0b5c133856d0826159c16b82670b5e103c239845301c609b202bc5e300ad005e2398017000a006c00681b11f3a11cc00280170167006c049c46901410136260820c802f024c00b8005016603240759463081611a423680dd100a1dfc3f1806b009a104206ec00d0c56505c7d540c9801a11a47ce40b388d200d2049c00501663f9c6ac80310b5e028420792fd00560b5c3ce8873050a058c0648ecb064e024a064c03115d60b5c0508de104de18f407e850d1ff9028e05190d881671f6c002404d89b6486a00bc1b1000b0134633804d1daa00140268140800b0134098804d1a1a001402680b3001a005a059c5ed023d005e06485af034e161c5878b0b1dda3bac25b8295002d001602680051df10136059804d190502ce02680f508ce013406e80b281d309e452540dd809a001465380dd195a32bc54f8ae081bb01343e18cae816711a460f408382564532026c04d08de020c0068f4708ce0132041c00d009a0014233808300a234ec006847300363e7406e806b0dbe43dc09580b281bb00343be90332826168a041c04d08ce020c239800d00363e7400686371f35020e0268467001a34ec026800508ce00d400684730036092c7ce827300da1df40068b8721b618e42908fa107fe11ac89f81611f3219ac0ad80dc809b013407480828187056c1f9854125c9020e026800501063dac69580c301da2e247b140c3834a3a1c09e80c2810701347b580f1000a01347b1824b02ea11cc0bf808300d604a48e0801282ff0034232862b07e105d631286f881e301347b594631a5603b63e18f68809b00140268175006a03b40788473021903c60288027001a11cc3448f9c81db11cc086800d1f3e03c4236800d08e606ac2c3824112de03b40c28187025e4364312817e830f00343128dc6830b00343128fac81db053ca618179276e03b44c893a30e7e071a0bac469009b05d40c2804d001a1f0c7cf418588e60434068417f8a523e7454f8fa082eb05d49cc87c30c6e069c7fa41778f863f9a0bad257034e3fcc3158ff882db254c315863d1ae105863c087790efa40cc01584e3249d04d62be837d0de6) (ReplayFast.packedGroup 6 0x4134082800703a6075c0ea825903fe07f407582e3050204e405580a9021602bc072418b802603c40c580d0833b11a4047418b81060034205826b243e48843c284cd0ed60414987904d0686000c93e927701d5061607980f1017a009a045c0f10026034423680f30116102c135921f24421e14266876b0303041479b930e811703c420580d108da03cc009802709824882044c051034d01860d78e6e80a30144230819c80a311840288027030a09cc036877d0bc650140c5405180a2022c23082730bc601b43c2877d0ed606143f69033010600ac82d8a0102d20414a6d834304c6119c005808f0f22144421340518116042423082df011e01440c2810908c2009c2f1827300c202442f694050c6a1df405f917f030203aa028c46100c2024407f823f055a025c044810b0c6a02fc0289181109e04120d7cef9148a3bea045c46101160034041802b04e601b43be903324ca0612045c273011600342f1802704e64ef43be80cb0309022e0068467011e00cc38d810508d60034084807301e613fc07584a1011506b620680f8835332a46248a99194d069e23081a3803603d20ceca370025042623381088337050475641878f1e065a084c461030e006c07a80f1006e04220c3c46b001a023c019801b01ea061c03980f324c23154332810504f2009c06d810a833300cc92441978816461a0c3c141030d06567cc8b991c75059e113816727b6122c97f812e831b47248ae418b88ce023a0c4cca909fe315a0c3c18708c203c20c3c46101d6119c0c380130cbe023a0c3c46701ea023c01b8033001a13fc0c2c46b01e502b613e81551a7a4eac11f80ad0591018603080108163195c058418187fe0ab4125823f092e455c34287c482bb40841138b3f269103de3e08fa6816b2c3429d407582ba0e4c178827b00ea128c2dd870f01ee02d20bfc23f0311049623081248223182c153811111e905ee01293fe82b30a2c02940d981b221e493e405f855a040c11f827d00460b2416780ad013a0f8c0ac805e807709341568103007645dc08f4175888616bc46593530091008e011823f059e0b241de8af505560c643b0870e815b0ef457a80ac823b51ac11f801f023905b65a882e880771104012841b093a0c342ba8583049a0c9422e847908be019c5308a77007a00ec1d78a170aa20ba4347871520f628f436883c305990476223811c82c701cc0b0c27d047e519c9d582c907f20fa4056942b02b300f41554155a8c628e20a9ca71088e1604123911b1c92412c2ff40ad847e09f400f91b7244d006606f80188103052c056404f81022b6c4f08a15009e406a090c05b276e08f410040d588860aba034c45d0246111c9f38a71154209340348a61095211e40408a77038a06ec69180d5231604842fe848927ca0a3c11740fd824e46b40d7840904fe46c2032c0650c4e03f209bc169287204da0a8c54708f1053622e80108283118400d413584fa4892098c5450df50496a35823f003e111c1928b85007a0492093c44108310496347833f0519048e223929a823b0474192411f88820934a12811d80ce00f401d83a882372b1497f86f7095a12140c04005800a0b6a088c00504a1042e0028f28820b00147204101800a2e7207fc005174103f60028ca081eb00147df40f3800a3eea078c0051ea903ae0028dca81a300147e040c9800a328a05fc0051f8502de0028b9a816700145cf4091800a3ef2047c0051f15020e0028c9880cb0014632405d800a3512024d4370886441c495403f807e50aa01ac15900b9009e0028fb880270014777400d9d3200160068469000a02ca006c4730092001600984690c660034002825b0027009c0028035011e003400986331a11009e01380dd006b019423480350165019623980350093004c02480b6806b18cc01a847302f500d60028013006a18ac4cb405d831a4242013c0d1002702dc0028013001a03ac239801b011e3e7a009c473016e006c07587f101d611cc05b801b00264bf47f380270026032423980b7003603ac02e8f0101d601cc05b85ed017e11cc00d803101e22014041877f0fc601ac2088697027a122c5a980911c49017602e80f1100a1dfc907806481e303ac23980b7003618f423a87d11ff901960758473016e006c3bf8ced00d61bf441c4013804e11cc05b801b01d600140648013002239da009c005007e03ac23980b70036004c03280b701d611cc00d809280cb50ac757401381d611cc05b801b1d5e02dc03985ed017e11cc03284650025009e23980b7003603ac013405d81d60172064c0b7019203ae2ca800501e203ac08540f18b2a18ac77e80eb816e09f48da80eb006a1312075c0730fb503362b394de80bb11cc02e80b6819311cc00d80c88167003423980b3016f001423980b71202355c0758595016e0332075c0b71dfe03ac00284730f6902d6178835902ba02d2075c0b7006a3da205bc005016e023c239800d000a24040758d3a816f03c405b8955000a11cc48080eb1aa903c605b800508e6240407581b11a1902de05b80eb08d20342075ca37000a03ac078808f04c103c60d880eb006a119c08740eb823606c405b40d782e2513200ac1510029034601a8d2a819300d47b540b7801a00d47a3405f847e007c02f810504f608fc077830506060fbc162409d86264f7a01ac09d08ce00d2051c1550245)))) (q (q (ReplayFast.packedGroup 6 0x4c7c3be903310e60a143c190610fda01ac02a8099055a53fc230809311ce1a6422e814701fa3ff47fb88891f41024e8e68ff880d7054402ac06b0126110402a8ff300a21f0c7fa409381260154084810f1ed101ae007847700d60c8c0ae8055016501ae0498055001e01ac0608eff00a23be478081450161030602a800f018211840668435019204547cf40cd812601547b586211ed10306007812902860332035c5af00aa003c0358129025e050c06080cd834a0fcc52140c1a5fe2b1477f8ecd00a23a0409882a91e065034037406b81821184007806b0efe117ca0e8fef029e2de472b40c180aa030421a80c98372030e3e18f9c8183024c02a80ec816301ac3be87ed11123b54056c4351dc5024e02a800f00e6103c08480a10126151c05680b10712494c78a40b182ce003a056c0730142103c08480ad1e0228dc7fc40ad812601cc050805b051602b403980a108763b8c58b8b1b0319024e03980a115d6103c0848fe700b60a2c77c406982860e1202ac5ed001e012c04c807300aa01a40848f6b012602ac78087a51e66050c4f693db287e49343be8227044612543f68ff5241210ec9998f9e8157037451c406980aa10d4220925700d2003a04dc8ab1e0101a603480ab1dc607dc1138f2127b24d240a1809a8157118478080e3225d01a62308ff480ab003c02a84350882495c0348f9b1dfa2f2c5e38295263e477c7f1812f0286151c5a58f2e80d30c8c1a78ee280b721cc9ad878b0efe1f8c57d806a80ab016c21d946300b616bc007806915d601fc2ca8ef91636151c055805480d316bc5b08b5d1daa3d1c13591df052a45fc0a185811ec612dc78c405b801e016c0348f67015f0c8c76a40698712165477e405b801e012c0399511016e00b61c48030802318a47b6400f80e6003c016801100b611840578069088e10f42218f471ece05bc3fa878f20ae058476a4069815e00b4008805b08c2003c22f94ff08f2151c058806906ca02da034c24b248201a476a40b79eda18a47b340b188ba53fc23080b1248218c47b640b1a77e18c47b68ff7286e441c27240af8022016c0168461001e0d947b5405b815e016c008802d24ae31d4633814323be1a2c90840af801e320a02dc00f190600b402d827f0aad016e0168c670b2a013e0a08cae8023020c008802d001e03c40609223002100b6007804f00b6182c01680af01e2020c0698ba8815f013c07a405b809e03d4027805101a1013e02d8051009e003c6578f6b088602da02dc0b3009f003c02d8cad1ed2110c22e804f1f3a3bfc0a8905708ae3f9202dc00f00b6320c05784410c4232aa02dc05b088e110c058405ba9fe016c3118f6c816318847b3405ba9fe502c3119514809f02dc7b4860b08ba3e7422f8fed01320a4c027812f219a3952027cbd5055a092c0109179009e151c0a79448809f14eca7f8bd5055a092c010917906060e7c1f4831108be3fb4a1b86911ff612ac54784091fca502c11f84850162169c38e852500b6013c1bc40b781660544028845d1f3e117c7f78fe7028a13040d640b388c23fe2057d4ff015e32b43118cb0815f32b401cc051195d003e01c800f0106117c654840f00e600c42d79511147232c40d08ca6801f003c01c8c66815704bc0a18934815301ac3c087950926510c06680aa801f16540074039801e00e400880a9015e29c422380b3016e18c47fd40b7885a00a481b40b3802202bc53880a91dfe188c78140af815202b40578eff0166053477140b382ca4d52057c0110c4e11749e08f9c815b3fcc3138efc8153004405485951df202b477e80af29fe117c78181a11df502be21e91e302ca3b8a056c153002102a6008840f013205342a383df0f4a117c08d812f01523b8c7cc93411c7502a6097803301523bf477d8e0d226a1e8c91440a9a4ba415a053c145032629aa01cc039011701cc0504039881e04240b1400f881e042401c8f01001e103c08480371ff2026403980ad01a1003e2078109006e3fe42078109001e2fcc7f3400f84ce103c08480d11fce117c30281451fde1b4c260800e8073103c08482ad00720196207810908ba197c7cf403980220322016c01100ca032200fc05d01a2007c01c802d01ea04642ef80ef020203fc045810b0186056c079803701e209cc234808f0356103407594ed020a05e4090408b81de020c01b80f108d2023c0d580eb01d2188c3be80bf0fda0ffc08b8889020a024410f8241279d00b600f80d1005a00e400f80d128c60244045815b238218a405f408ba8c609f4077808b08d20432045c10b04de03bc07891a108a604141a3813313e64a0c1ad91be8073007c0688039005b00b40ce4039803e009c077808301a2029c07a803701e200e4085808b08d2023c206819101f202440a2829101d500e62f48149278a1df4234808f280a00e2053c027003e03bc04180d128c60244045820d0339022e260803988da03ca00fc01301a2189c236801f01ea004c06880f3007200342c591db091609ac05380270c6247ac05f403981e6007c07a801301a2162c144826b0016009c92a84b701d6042c0a180710f0a1df43b594e50301002e13584c12442487c00591e4803f11b4009808b001a03c407a80d101e606140c58039003e18b4048401f803e102c05b80b30b02091c2f4826b243e1e143be87810ed6132c9458795261e) (q (ReplayFast.packedGroup 6 0x1e1c01b92fb18ad00860548021190600a43c5877f00da14dc133946f0057226c63a40298106000461b802900661174648402980ee47dc0b49439189100860008c3701062a0c655862124aa32b2002c041001e008400780050082026c014802b0002011c0768a83151a1f0c5e78bd31fe63e7444487a70b26010a023c041001e0014076800f0082026ca05845d0f863f947f9804d1f39010600780050052182c0398041008e05ec2bf8470808f00a47b2804728c63b52023d1950f161efc2c085e904d6002c4338f63068612dc93e8f1904d238aa020c00f000a01047b380af0082001400780b7008200147b280f12a2204d474382a11ec5010e0cc87f502e21dec3c78bae8083003c0028029004a00ac92a88312422010407980ff004e011c2288665011a4fd4040800c8083484400780050052495492b80411dfa3f8c0058fea80830d3c19180ac805300046da800101d600a46ef940b0c423772014c0011bb600a492b8d96805300040159195085a1e2c6ef877f001637640148d7b0dae21ac6d34029800203ac0148da7026218c46f14029a32a1e2c3bf80c4800b003c2ca800f0052010400280431df101062ca8efa80530014007808b005201241c4889b1fd6010479640499fc21b1c7284029800a102c015800f0052010c64f8e4e808f009c54c81048053022c002800f008600a201cd4310071010e2f48187239900e613f94672166239a014c38911363f8c0208f2a80431f0c7f64005801e01cc00285951df60284002800f0b2a3bec07980011bb6103c03980ab1d522e24796813d20d205a4a1c8bf6800b003c2ca800502d205cc0b88029026e50e401081048053103c000807301d6365c0558d86800b003c01486990086099c82d878b176e01cc05080048053226c0074021881e01cc0558e0c801f0004007802b011200840688de11fde3dac01c80291e66011c0219069085e09e47808ff902aa04f4757404782d205cca1c8e568053003c04480211ed600e42058fef0056011c72b8b99257a3abc06880290bc63c040aa8ff8808f003c04480211ed600e40008de101a201cca1c8169008600a41398f011ff2055406d40399fde2f645ee80011bc200ac0398fe700f62a647578e57011a052c01c8f3328620cdc39280291e0200dc1f98ff9010a09fc4738ffd28ce02740898239095d00e654c8e571d5e00046f0814928a241a2014c28700a500860078089005600040688de11fde2f7422e8f9f081a008472b80291fce01ec2608eaf231a05a482d90690f1605243e68f330bc6037c7fc4029a1f211dc023402181a211747cf8fef00023784500817315321e347f3877915063fd482785b90331003e01c804f1959000e97d80690ef90006001845d0001000e001800f004201440cd4021801e000c757800f00060124755802907920082024c02900aa056402440558b5e000c000800f281601cc0188e868093000c0078e6e8053003c0018c5700920004a1b81090006003c04c8e931d5e00a4737834f023a3aaa024c0030002003c04c8567004200cc32f8e6f08c23abc0248e8728863a9c0928eab10b244d2024ceaf023e3aac2c98048805309ac27c40218006003c74940038002003c04c800300aa01e402d802900661a2c7cc8c9102e2008487a88b281531f0c65640798056016e02d8a5300f1016e149805a80d31ffc81980688147177c13c905080f73f9c3328fee80b704e4000845f08c23fbc3338f9e8007000c02d8001006613fc22f8f6480b7000c7a340058f863bfa001c003000a3b8c002800321ee1df4819840f021200cc27f805525423c3a02ac45f0001001600290f70efa1fb420781090002016c01992d309fe015489a80c080ab00cc02a405ba1ee1df4819840f021200047cf845f01ae3e6202ac00108be00040078189024a3faa002c00521ee1df481992a115d63e5a002d0f70f0641843be9033081e04240028171027603da002c40f021203040004003850e43dc3be90332072103c08485951f3d0006007800d00aa03c487b877d2066016c0688139013201cc00180270952001408891cd0526031c041807904ce000411f80a88007003c00690f70efa40cc3c2876b00b6034444d82930bd2042c03c807b000605a40b58265020a0d0c0514055803601540418093a482024402d80d123ce0d3c04740698a4e13040b880cb0c2a4b1202ac00f00aa1e343bc864d0019015602d91cd01a1006e07a805b0f860342007c09300aa003c05880550126003c015801b00264154216878b01ea1dfc034810b02b6470431880be8037015400d80930f86495c07a401b8036015406680c9002503362ca8092819303c42d78073006102c601392e7263d006e02a805b01a20a4c049801b00aa026e3e180f481270154035c0d100b701440d1401b8036003c02d805501e2495c009401b80aa006c00780910646034202ac09300a201ac02a94ff0136051498f878320c202c47fe86d50183117c7f740b18f86024a04dc05102ed024e0358055013201cc0498fe508c23f9c04d94ff1fd218a47f180fd00623d8a04dc06b0126026c22e8f968137197c77c409388be003c98f877d2066024c2308af08127003c98f877d206621cc14284c10f06418402a809b055a53fc23080b10126239c34c8479028e1484175409b813622ac77f409b8282473404d40b1801e) (ReplayFast.packedGroup 6 0x1a1a01bc04f0022198c019c06f215a018a018c03700660054011807100ba00c4022c06b005900de011803300be00dc009403380460024019801300e2189c0164033801200cc00f803500fe17b42058043005e011403692010bf62d6c9a592330f0a1df4111822501ce027c24784950ed61fb43b1855d0ae220dc214869d24121f2c3b9834b261d011602f8039002a09d43d280288087012400a403380be0054019844702a200e2019c03300be00e2019c021001200542a38141006a013c3d2811b0c5a00cc021826b019e011202fc03500be007c00a92d30091017e02f807188c2005202fc4d5002a017c016800d001200b400a84470c5a008202fc023033e017c050402b8d061af2003c007005501ae314801080370014005c01b0016117c007400b805a002c0168055003e01ac00d84c1281611740108191007901ae01185df032e1e1c97d8009006f00dc01c405580d6008402d84c1003e00b4106805480d7006c009805b00d605ec093848b006a0004a16406b80b600b42d7800b001201a6018802280cb13042ef840b032e52f422d87870fc201c42fc841480bb15143a9401f803e118c04140558092006a029c46b0059006651988228003014c00c846308c2117402e800100aa00443538061855a00f40168699081a11ea02ac46308c200b40058008809b0024316802c8003014c00c846308c2117402a805d0002012e009804b0032118c31380088097013400c4001805a004426094ff014200040258021002600f40c8801e8097110401140018096110c000405d8032118c02dc051001d015600c846300a2003c00c84630a4e00e2029c0510a4a03cc2928463001d0146236804f88be0052026c46308c200b2024c45d007900060008758808f0004673404580023492021c00119dd01060008cea807f0004542403d800234ea01cc00119f500d60008cd6806700046b3402d80023562015c0011ac100a60008d1c804f00046904023800234aa010c0011aa9007e0008c1e803b11bc00dc001003d0066000801f08de0056000805c801f00046a9400d800e00340078478802700046ab40118002356a007c0010c6215146ad400d88c600260008d0c800f001423180010c16007a002c0011aa1000e0e88651039d00060048001002616540034001800a0024041800101d6003c0038073000604148e6878b0efe4c6c0139255005a03c2001c009000a000c00080eb25d20034041800f000e47343c5877f0fc64bec013821d025a122c20880f0801f001c04d8009800a117c0014007800a000c22f806a800b001c002806b08c201cc004805f000e0014035846100123abc039800f01420082007c00700d61184207801b01810026002800700d611840008de100e6048c7fa80091ff202847b5844329fe18d47fe4009800a001c035846100023784156810300e609f40114007800e002407887c3012603d2004c60b000a003c00e82930bd2002400894370a76110c887845d0076441c1b2823f00ce410c00b93c3017607e4133827b002a3aac04a8fe2802b23443108ea280230024003860b000a01cc3e1805f1ed100260078005000e048c00a8f6700222d8c07d854b07fe00d402281d11ec63c640a580091c55005600780d50009003e00080071b6a0014305845d088614ec11f940b00ce37749e18174800f01cc00280dd000a001ca3580070bd200141568103000203ac07f823f007e00343e1889b01ea042c2f5857900ea009c00c8ac30209001e0028007012200a40474007881e182c00282ad02060004039800f000e37145c3801500be030a00ac18f010d001e00280150052001c7554029806617a414980730142164c89a807f0fde1fcc3fa86290fc62d54426878f0826104430c807d0cfe15a423e869b07710056305800500e6067c02f808a801f003c00a9261069e394a00ac015000e380200ac00f08be01cc0038bf71d521334014400f88be0a4c207860b000a0ab40008e3b1b8a065410f8e930d32055c0b1817e800f182c002807302c60282002c005081e042400380d10b2a004a003c005081e0424003800f1e020054706845f1df62e640b984cd1cde2bdc77180298526057c1594015800a103c084800f1e022c7408180071136031c34c82670029003e2ca80650009001e002840f021200046f085951b2d0016003806b000a001c0078141018100860848f6a801f02cc02880c0800f00142ca8efb08be004a002c0010a0200140038ed51b2e110ca1b853b221e159c2458ef900c213040a691111dc6120c070803d001e0d9477f400f88c23c040008d97163a040c56888450c46028c78186990a9644040224007800a0004003800f088650dc2ca802106ca09ac0148de100a2377a014c0fb00ce07ac47040219d5e01441b28eac801f04240be4007800a001c00d805102120d94007401b80023dac6f0853b221e122c5228fe6801f00047b480b5001d001e002800704d6302c3c5877f00024ef4810800f9bbe3da48878fe4800f302c3c587bf0f421dfc145819f000a1404000807304d64ef41b28db51ec617a412f80d9000e1794715400581e2024c00d4003801e001401080050006320c00787c324ae32b2001c005001e000c010c59518cd000e002800f19520084653800318ae000461b81a9011a13040148cad0c1601cc01c802a8053102c31381cb18ce))) (q (ReplayFast.packedGroup 4 0x426c00190711995006600a800108f2151461840138002000c00992550045005e0198010802701c401180010bda0054002836500a9000600b8001000a004c02780190072000c00a8a8d007a10340078607008e04ac26680f88033000c00a8a830042443c00f8a8d007a00bc0288b0908c2003c02388470059005e01180170142002200bc0010026008c2058005000609dc81087850efa1dac038802d009e177c007928b008e28fc93e4001802a012c009801b00e200b40d8802308860004a7f86230021000601c813f002a50dc00180250886118422e84d50076029429d84a500020ab404b823f0032019c539801720de234401f802702da015c020401b802a1184005401983c2410a001c04f00e2000c002800f003200d401184c100360004053401b804600b40098493028a019200cc00f008601c400d848b081a000c002802d006a13040a280190002139a00dc015000614ec038801a800700542308037000600e4018801f005a00ac01e9297006900c60168031005600543108365002500de22e8014800700b401580030c5a0022015c0150062502c0104003802a00c4001844302a1000e01880150a8e013c0a88441006e0ffc00191d70ebe0c4c18183cd020e073a001c0150a8e0124377802b20de000a024c0150a8e2b1427b93c30306) (q (ReplayFast.packedGroup 3 0x1a400f8001001e16bc02185ed000a182c0098009001601643bb87ef27b2413c9a59233044619fc195400b81720002002c0150002003c001817b001600b401180150002001402e8011801218c4008400f8042005c0008043084617b4001801500320144002800f00e2015407d80450a9601343dc80608033006400980170002001440c80388033004c00b800100120064002800f0072130409f85272726493436983908033010c010921f04d64a0402940178042005400b84790a8a00040a08044802f005423b80130036006400a845f0002050400b401b8002017400a40198026103c02184230002005400c844f00ba) (ReplayFast.packedGroup 2 0x200742318001802a1184016805b0a0200040078015000a000c021840d0012001c00583df024609342a88c8f08f600a2005c0050012001c02d8013002a003c0088a71017a00e2004c00f002a001422384d5024a0032002c0150002003c001817b0b5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35954 : (runProg 6 (evenMask 217) (s35954,get4 s35954 0) p35954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h21 h36 h38 h44 h56 h72 h82 h85 h103 h108
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s35954 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z7834,(R u1 Z9 1)⟩,⟨(R u82 Z934 82),Z5587,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1653,Z6691,Z1653,Z1653⟩,⟨(R (R Z2801 u117 117) u120 120),(R (R Z7300 u44 44) u108 108),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3884,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u82 Z1139 82),Z6150,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u57 Z2076 57),Z6840,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2955 57),Z7441,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z608,(R (R Z4831 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1378 91),Z6339,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,Z7079,Z2382,Z2382⟩,⟨Z3206,(R (R Z7671 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z758,Z5100,Z758,Z758⟩,⟨Z1519,Z6571,Z1519,Z1519⟩,⟨(R u82 Z2580 82),Z7190,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3375,Z7763,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z5780 u36 36),Z989,Z989⟩,⟨(R (R Z1763 u97 97) u102 102),Z6742,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u56 Z2860 56),Z7349,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z466,(R (R Z4763 u8 8) u72 72),Z466,Z466⟩,⟨Z1184,(R (R Z6205 u44 44) u108 108),Z1184,Z1184⟩,⟨Z2161,Z6860,Z2161,Z2161⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7465,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4856 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1395 27),Z6470,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z7124,Z2435,Z2435⟩,⟨Z3260,(R (R Z7698 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z778,Z5137,Z778,Z778⟩,⟨Z1550,(R (R Z6604 u44 44) u108 108),Z1550,Z1550⟩,⟨Z2627,Z7236,Z2627,Z2627⟩,⟨Z3443,(R (R Z7781 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1028 82),Z5986,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1856,Z6763,Z1856,Z1856⟩,⟨(R u56 Z2878 56),(R (R Z7370 u44 44) u108 108),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z507,(R (R Z4783 u8 8) u72 72),Z507,Z507⟩,⟨Z1232,Z6254,Z1232,Z1232⟩,⟨(R u37 Z2278 37),Z6877,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),Z7483,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z687,(R (R Z4887 u8 8) u72 72),Z687,Z687⟩,⟨Z1446,Z6517,Z1446,Z1446⟩,⟨Z2465,Z7143,Z2465,Z2465⟩,⟨(R u56 Z3278 56),Z7727,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z816,Z5177,Z816,Z816⟩,⟨(R u91 Z1586 91),(R (R Z6632 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2662,Z7256,Z2662,Z2662⟩,⟨Z3524,(R (R Z7801 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3858,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6026,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6791,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u121 Z2939 121),Z7386,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z560,(R (R (R Z4803 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6313,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z7056,Z2345,Z2345⟩,⟨Z3181,Z7652,Z3181,Z3181⟩⟩,⟨⟨(R Z719 u70 70),Z5073,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1501,(R (R Z6543 u44 44) u108 108),Z1501,Z1501⟩,⟨(R u121 Z2523 121),Z7161,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3316 u120 120),Z7747,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u82 Z913 82),(R Z5377 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1631,(R (R Z6650 u44 44) u108 108),Z1631,Z1631⟩,⟨(R u37 Z2706 37),(R (R Z7276 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3632,(R (R Z7818 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,Z7839,(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z5677,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,Z6696,Z1658,Z1658⟩,⟨(R (R Z2805 u102 102) u120 120),Z7333,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z429,(R (R Z4738 u8 8) u72 72),Z429,Z429⟩,⟨(R u21 Z1152 21),Z6160,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6845,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2976 121),Z7447,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1382 91),Z6450,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,Z7109,Z2388,Z2388⟩,⟨Z3210,Z7675,Z3210,Z3210⟩⟩,⟨⟨Z764,Z5109,Z764,Z764⟩,⟨Z1527,Z6577,Z1527,Z1527⟩,⟨(R u82 Z2585 82),Z7198,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3382,Z7768,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨(R Z1011 u18 18),Z5851,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6746,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 Z2864 56),Z7354,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R Z480 u2 2),(R (R Z4768 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R Z1198 u85 85),Z6219,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2165 u108 108),(R (R Z6864 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z3052,(R (R Z7469 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨Z671,(R (R (R Z4862 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨(R u27 Z1402 27),Z6484,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,Z7129,Z2443,Z2443⟩,⟨Z3265,(R (R Z7705 u44 44) u108 108),Z3265,Z3265⟩⟩,⟨⟨Z790,(R Z5152 u36 36),Z790,Z790⟩,⟨(R u27 Z1554 27),Z6615,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2644,Z7242,Z2644,Z2644⟩,⟨Z3449,Z7786,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨Z1032,Z5999,Z1032,Z1032⟩,⟨(R Z1865 u108 108),(R (R Z6772 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2923 57),Z7374,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4788 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6268 u44 44) u108 108),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2287 37),Z6881,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3124 57),Z7487,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u6 Z691 6),(R (R Z4895 u8 8) u72 72),(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1457,Z6521,Z1457,Z1457⟩,⟨Z2477,Z7147,Z2477,Z2477⟩,⟨(R u56 Z3284 56),Z7735,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R Z825 u72 72),Z5184,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),(R (R Z6638 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2681,Z7264,Z2681,Z2681⟩,⟨Z3570,Z7805,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3862,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1097 21),Z6128,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6823,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2943 121),Z7395,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z570,(R (R Z4810 u8 8) u72 72),Z570,Z570⟩,⟨(R Z1331 u18 18),Z6318,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2353 u38 38),Z7062,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3193,Z7656,Z3193,Z3193⟩⟩,⟨⟨Z724,Z5085,Z724,Z724⟩,⟨Z1505,Z6550,Z1505,Z1505⟩,⟨Z2544,Z7167,Z2544,Z2544⟩,⟨Z3322,(R (R Z7751 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u82 Z921 82),Z5409,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1640,Z6660,Z1640,Z1640⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7280,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3639,(R (R Z7822 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7843,(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z5736,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6712,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2813 56),Z7338,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4754 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1163 21),Z6186,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2134,(R (R Z6849 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u121 Z2980 121),Z7452,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z622,(R (R Z4844 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1387 91),Z6460,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2395,Z7113,Z2395,Z2395⟩,⟨Z3236,Z7683,Z3236,Z3236⟩⟩,⟨⟨Z770,(R Z5117 u36 36),Z770,Z770⟩,⟨Z1536,Z6585,Z1536,Z1536⟩,⟨Z2594,Z7228,Z2594,Z2594⟩,⟨Z3403,Z7772,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1016 82),Z5874,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1811,Z6753,Z1811,Z1811⟩,⟨(R u56 Z2868 56),Z7358,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z489,(R (R Z4772 u8 8) u72 72),Z489,Z489⟩,⟨(R u56 Z1205 56),Z6223,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2170,(R (R Z6868 u44 44) u108 108),Z2170,Z2170⟩,⟨(R Z3076 u44 44),(R (R Z7473 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z677,(R (R (R Z4867 u8 8) u36 36) u72 72),Z677,Z677⟩,⟨(R u91 Z1423 91),Z6496,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,Z7133,Z2450,Z2450⟩,⟨(R u56 Z3269 56),(R (R Z7715 u44 44) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z800,Z5159,Z800,Z800⟩,⟨(R u27 Z1565 27),Z6619,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u56 Z2648 56),Z7248,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3472,Z7791,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3829,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1040,Z6005,Z1040,Z1040⟩,⟨(R Z1869 u108 108),Z6782,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7378 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4794 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1254,Z6278,Z1254,Z1254⟩,⟨(R u37 Z2296 37),Z7043,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7643,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z703,(R (R Z4903 u8 8) u72 72),Z703,Z703⟩,⟨Z1476,Z6526,Z1476,Z1476⟩,⟨(R Z2484 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3302,Z7739,Z3302,Z3302⟩⟩,⟨⟨(R Z829 u72 72),Z5199,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1606,(R (R Z6642 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2688,Z7268,Z2688,Z2688⟩,⟨Z3589,Z7809,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3873,(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R u21 Z1104 21),Z6134,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u103 Z2009 103),Z6829,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2947 57),Z7428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z582,(R (R Z4815 u8 8) u72 72),Z582,Z582⟩,⟨(R u82 Z1350 82),Z6325,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2368,Z7070,Z2368,Z2368⟩,⟨Z3198,Z7661,Z3198,Z3198⟩⟩,⟨⟨Z733,Z5090,Z733,Z733⟩,⟨Z1509,Z6561,Z1509,Z1509⟩,⟨(R Z2563 u18 18),Z7172,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3339,Z7755,Z3339,Z3339⟩⟩,⟨⟨(R u82 Z926 82),Z5443,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1644,Z6668,Z1644,Z1644⟩,⟨(R u56 Z2755 56),Z7284,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3645,(R (R Z7826 u44 44) u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,Z7849,(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z5754 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1759 u97 97) u102 102),Z6737,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2832 u39 39),Z7343,(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨Z459,(R (R Z4759 u8 8) u72 72),Z459,Z459⟩,⟨Z1180,Z6198,Z1180,Z1180⟩,⟨Z2148,(R (R Z6856 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7461 u44 44) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1391 91),(R (R Z6466 u44 44) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2406 u39 39),Z7118,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3246,(R (R Z7690 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z774,Z5131,Z774,Z774⟩,⟨Z1545,Z6590,Z1545,Z1545⟩,⟨Z2616,Z7232,Z2616,Z2616⟩,⟨Z3432,(R (R Z7777 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3776,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,Z5946,Z1022,Z1022⟩,⟨Z1848,Z6759,Z1848,Z1848⟩,⟨(R u56 Z2873 56),Z7362,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z499,(R (R Z4777 u8 8) u72 72),Z499,Z499⟩,⟨(R u56 Z1214 56),Z6234,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2219 u108 108),Z6872,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3100,Z7477,Z3100,Z3100⟩⟩,⟨⟨(R u6 Z682 6),(R (R Z4882 u8 8) u72 72),(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R u91 Z1427 91),(R (R Z6507 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2460 u44 44),Z7137,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u56 Z3273 56),Z7719,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z809,Z5171,Z809,Z809⟩,⟨(R u27 Z1572 27),Z6625,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u56 Z2654 56),Z7252,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3512,(R (R Z7797 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z181,Z3837,Z181,Z181⟩,⟨(R u21 Z1049 21),Z6016,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u37 Z1885 37),Z6787,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4799 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6305,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2333,Z7047,Z2333,Z2333⟩,⟨Z3174,Z7647,Z3174,Z3174⟩⟩,⟨⟨Z710,Z5066,Z710,Z710⟩,⟨(R Z1495 u85 85),Z6538,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3311 u120 120),Z7743,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5322,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1621,(R (R Z6646 u44 44) u108 108),Z1621,Z1621⟩,⟨(R Z2696 u120 120),(R (R Z7272 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3613,Z7813,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3879,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u6 Z1115 6),(R (R Z6142 u44 44) u108 108),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z6835,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R u57 Z2951 57),Z7434,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z596,(R (R Z4823 u8 8) u72 72),Z596,Z596⟩,⟨(R u27 Z1363 27),Z6335,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2377 u102 102) u109 109),Z7074,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3202,(R (R Z7667 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z752,Z5095,Z752,Z752⟩,⟨Z1513,Z6566,Z1513,Z1513⟩,⟨(R u82 Z2574 82),Z7180,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3353,Z7759,Z3353,Z3353⟩⟩,⟨⟨(R u82 Z930 82),(R Z5464 u36 36),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1649,Z6675,Z1649,Z1649⟩,⟨Z2771,Z7291,Z2771,Z2771⟩,⟨Z3663,(R (R Z7830 u44 44) u108 108),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3689,Z7836,(R u1 Z10 1)⟩,⟨(R u82 Z935 82),(R Z5608 u36 36),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1654,Z6692,Z1654,Z1654⟩,⟨(R (R (R Z2802 u102 102) u117 117) u120 120),Z7301,(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R (R Z2802 u102 102) u117 117) u120 120)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4131,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1145 u70 70) u85 85),Z6154,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6841 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),Z7442,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z612,(R (R Z4833 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1379 91),Z6340,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2383,Z7080,Z2383,Z2383⟩,⟨Z3207,(R (R Z7672 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z759,Z5101,Z759,Z759⟩,⟨Z1524,Z6572,Z1524,Z1524⟩,⟨Z2581,Z7192,Z2581,Z2581⟩,⟨Z3376,Z7764,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3742,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z995,(R Z5786 u36 36),Z995,Z995⟩,⟨Z1765,Z6743,Z1765,Z1765⟩,⟨(R u56 Z2861 56),Z7350,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z472,(R (R Z4765 u8 8) u72 72),Z472,Z472⟩,⟨(R Z1195 u85 85),(R (R Z6206 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2162,Z6861,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7466,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4857 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1396 27),Z6471,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2437,Z7125,Z2437,Z2437⟩,⟨Z3262,Z7699,Z3262,Z3262⟩⟩,⟨⟨Z781,Z5147,Z781,Z781⟩,⟨Z1551,Z6605,Z1551,Z1551⟩,⟨Z2630,Z7238,Z2630,Z2630⟩,⟨Z3445,Z7782,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1029 82),Z5993,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1857,Z6768,Z1857,Z1857⟩,⟨(R u56 Z2879 56),Z7371,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z509,(R (R Z4784 u8 8) u72 72),Z509,Z509⟩,⟨Z1238,Z6263,Z1238,Z1238⟩,⟨(R u37 Z2281 37),Z6878,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),Z7484,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u6 Z688 6),(R (R Z4888 u8 8) u72 72),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1447,Z6518,Z1447,Z1447⟩,⟨Z2469,Z7144,Z2469,Z2469⟩,⟨(R u56 Z3279 56),Z7728,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z819,Z5180,Z819,Z819⟩,⟨(R u91 Z1590 91),(R (R Z6634 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2665 56),Z7257,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3525,(R (R Z7802 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3859,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6102,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6792,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u121 Z2940 121),Z7387,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z565,(R (R Z4804 u8 8) u72 72),Z565,Z565⟩,⟨Z1307,Z6314,Z1307,Z1307⟩,⟨Z2348,Z7057,Z2348,Z2348⟩,⟨Z3186,(R (R Z7653 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R Z721 u70 70),Z5076,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1502,(R (R Z6544 u44 44) u108 108),Z1502,Z1502⟩,⟨(R u121 Z2529 121),Z7162,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,(R (R Z7748 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u82 Z914 82),(R Z5379 u36 36),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1634,(R (R Z6651 u44 44) u108 108),Z1634,Z1634⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7277 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3633,(R (R Z7819 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3696,Z7840,(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z5695,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6698,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2806,Z7335,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4751 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,Z6162,Z1158,Z1158⟩,⟨Z2117,Z6846,Z2117,Z2117⟩,⟨(R u121 Z2977 121),Z7449,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,(R (R Z4840 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1383 91),Z6457,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z7110,Z2389,Z2389⟩,⟨Z3219,Z7676,Z3219,Z3219⟩⟩,⟨⟨Z765,Z5113,Z765,Z765⟩,⟨Z1530,Z6580,Z1530,Z1530⟩,⟨(R u82 Z2586 82),Z7199,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3384,(R (R Z7769 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3749,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1012 u18 18),Z5852,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u103 Z1797 103),Z6747,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u56 Z2865 56),(R (R Z7355 u44 44) u108 108),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z4769 u8 8) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R Z1200 u85 85),Z6220,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2166 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z3073 u44 44),(R (R Z7470 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u6 Z673 6),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u27 Z1403 27),Z6488,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,(R (R Z7130 u44 44) u108 108),Z2444,Z2444⟩,⟨(R u56 Z3266 56),(R (R Z7712 u44 44) u108 108),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z796,(R Z5154 u36 36),Z796,Z796⟩,⟨(R u27 Z1558 27),Z6616,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2645,Z7244,Z2645,Z2645⟩,⟨Z3463,Z7787,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1033,Z6000,Z1033,Z1033⟩,⟨(R Z1866 u108 108),Z6773,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2926 57),Z7375,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6272,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2290 37),Z6882,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),Z7488,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z698,(R (R Z4896 u8 8) u72 72),Z698,Z698⟩,⟨(R u21 Z1462 21),Z6523,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2481,Z7148,Z2481,Z2481⟩,⟨Z3291,Z7736,Z3291,Z3291⟩⟩,⟨⟨Z826,Z5190,Z826,Z826⟩,⟨(R u91 Z1597 91),(R (R Z6639 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2682,(R (R Z7265 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3572,Z7806,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3863,(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z6130,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6824,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2944 121),Z7397,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z576,(R (R Z4811 u8 8) u72 72),Z576,Z576⟩,⟨(R u82 Z1344 82),(R (R Z6321 u44 44) u108 108),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2354 u38 38),Z7064,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3194,Z7657,Z3194,Z3194⟩⟩,⟨⟨Z726,Z5086,Z726,Z726⟩,⟨Z1506,Z6554,Z1506,Z1506⟩,⟨Z2547,Z7168,Z2547,Z2547⟩,⟨Z3326,(R (R Z7752 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u82 Z922 82),Z5431,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1641,Z6661,Z1641,Z1641⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7281,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3641,(R (R Z7823 u44 44) u108 108),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7844,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z5737,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6731,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u56 Z2815 56),Z7339,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4756 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1164 21),Z6190,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2135,Z6852,Z2135,Z2135⟩,⟨(R u121 Z2981 121),(R (R Z7454 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4846 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1388 91),Z6461,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2398,Z7114,Z2398,Z2398⟩,⟨Z3239,Z7684,Z3239,Z3239⟩⟩,⟨⟨Z771,Z5127,Z771,Z771⟩,⟨Z1537,Z6586,Z1537,Z1537⟩,⟨Z2600,Z7229,Z2600,Z2600⟩,⟨Z3407,Z7774,Z3407,Z3407⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1018 82),Z5918,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1815 u97 97),Z6754,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u56 Z2869 56),Z7359,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z492,(R (R (R Z4774 u8 8) u36 36) u72 72),Z492,Z492⟩,⟨Z1206,Z6224,Z1206,Z1206⟩,⟨Z2188,Z6869,Z2188,Z2188⟩,⟨Z3089,Z7474,Z3089,Z3089⟩⟩,⟨⟨(R u6 Z679 6),(R (R Z4869 u8 8) u72 72),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1424 91),Z6500,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2451,Z7134,Z2451,Z2451⟩,⟨Z3270,(R (R Z7716 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨(R Z801 u8 8),Z5162,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1566 27),Z6620,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2649,Z7249,Z2649,Z2649⟩,⟨Z3508,Z7792,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,⟨(R u21 Z1043 21),Z6006,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1870 u108 108),Z6784,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4796 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6280,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2299,Z7044,Z2299,Z2299⟩,⟨Z3158,Z7644,Z3158,Z3158⟩⟩,⟨⟨Z704,(R Z4911 u36 36),Z704,Z704⟩,⟨Z1477,Z6528,Z1477,Z1477⟩,⟨Z2485,(R (R Z7153 u44 44) u108 108),Z2485,Z2485⟩,⟨Z3303,Z7740,Z3303,Z3303⟩⟩,⟨⟨Z830,(R Z5248 u36 36),Z830,Z830⟩,⟨Z1609,(R (R Z6643 u44 44) u108 108),Z1609,Z1609⟩,⟨Z2693,Z7269,Z2693,Z2693⟩,⟨Z3596,Z7810,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u21 (R u6 Z1105 6) 21),Z6135,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z2011,Z6830,Z2011,Z2011⟩,⟨(R u57 Z2948 57),Z7429,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u82 Z1353 82),Z6329,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2371,Z7071,Z2371,Z2371⟩,⟨Z3199,Z7662,Z3199,Z3199⟩⟩,⟨⟨Z739,Z5091,Z739,Z739⟩,⟨Z1510,Z6562,Z1510,Z1510⟩,⟨Z2568,Z7177,Z2568,Z2568⟩,⟨Z3341,Z7756,Z3341,Z3341⟩⟩,⟨⟨(R u82 Z927 82),(R Z5444 u36 36),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1646,Z6669,Z1646,Z1646⟩,⟨(R u56 Z2757 56),Z7287,(R u56 Z2757 56),(R u56 Z2757 56)⟩,⟨Z3649,(R (R Z7827 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3719,Z7850,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z980 91),(R Z5758 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1760 u97 97) u102 102),Z6738,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u103 Z2849 103),Z7344,(R u103 Z2849 103),(R u103 Z2849 103)⟩⟩,⟨⟨Z460,(R (R Z4760 u8 8) u72 72),Z460,Z460⟩,⟨Z1181,Z6201,Z1181,Z1181⟩,⟨Z2150,Z6857,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7462,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4852 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1392 91),(R (R Z6467 u44 44) u108 108),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u103 Z2416 103),Z7119,(R u103 Z2416 103),(R u103 Z2416 103)⟩,⟨Z3247,Z7693,Z3247,Z3247⟩⟩,⟨⟨Z775,Z5132,Z775,Z775⟩,⟨Z1547,(R (R Z6601 u44 44) u108 108),Z1547,Z1547⟩,⟨Z2621,Z7233,Z2621,Z2621⟩,⟨Z3436,(R (R Z7778 u44 44) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3780,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z5969,Z1025,Z1025⟩,⟨Z1850,Z6760,Z1850,Z1850⟩,⟨(R u56 Z2875 56),(R (R Z7363 u44 44) u108 108),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z501,(R (R Z4778 u8 8) u72 72),Z501,Z501⟩,⟨(R u56 Z1216 56),Z6248,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2220 u108 108),Z6873,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3101 u108 108),Z7478,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z684,(R (R Z4883 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1428 91),(R (R Z6508 u44 44) u108 108),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2461 u44 44),(R (R Z7138 u44 44) u108 108),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u56 Z3275 56),Z7720,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z810,Z5172,Z810,Z810⟩,⟨(R u91 Z1580 91),Z6627,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2656,Z7253,Z2656,Z2656⟩,⟨Z3514,(R (R Z7798 u44 44) u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z182,Z3839,Z182,Z182⟩,⟨(R u21 Z1053 21),Z6018,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6788,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u121 Z2935 121),Z7383,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4800 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6306,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2336,Z7049,Z2336,Z2336⟩,⟨Z3178,Z7648,Z3178,Z3178⟩⟩,⟨⟨Z713,Z5067,Z713,Z713⟩,⟨(R Z1498 u85 85),Z6540,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 Z2493 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3312 u120 120),Z7744,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5354,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1622,(R (R Z6647 u44 44) u108 108),Z1622,Z1622⟩,⟨(R Z2698 u120 120),(R (R Z7273 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3614,Z7814,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3880,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u82 Z1132 82),(R (R Z6143 u44 44) u108 108),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u57 Z2067 57),Z6836,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),(R (R Z7437 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z602,(R (R Z4826 u8 8) u72 72),Z602,Z602⟩,⟨(R u27 Z1364 27),Z6336,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2378 u109 109),(R (R Z7075 u44 44) u108 108),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3203,(R (R Z7668 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z753,Z5096,Z753,Z753⟩,⟨Z1514,Z6568,Z1514,Z1514⟩,⟨(R u82 Z2577 82),(R (R Z7181 u44 44) u108 108),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3359,Z7760,Z3359,Z3359⟩⟩,⟨⟨(R u82 Z931 82),(R Z5468 u36 36),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1650,Z6682,Z1650,Z1650⟩,⟨(R Z2778 u38 38),Z7292,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3665,(R (R Z7831 u44 44) u108 108),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,Z7837,(R u1 Z11 1)⟩,⟨Z936,Z5674,Z936,Z936⟩,⟨Z1655,Z6694,Z1655,Z1655⟩,⟨(R (R (R Z2803 u102 102) u117 117) u120 120),Z7303,(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z2803 u102 102) u117 117) u120 120)⟩⟩,⟨⟨Z406,Z4527,Z406,Z406⟩,⟨Z1148,Z6156,Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z6842,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2974 121),Z7445,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4836 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1380 91),Z6341,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2385,Z7081,Z2385,Z2385⟩,⟨Z3208,Z7673,Z3208,Z3208⟩⟩,⟨⟨Z761,Z5103,Z761,Z761⟩,⟨Z1525,(R (R Z6573 u44 44) u108 108),Z1525,Z1525⟩,⟨(R u82 Z2582 82),Z7194,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3378,Z7765,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3743,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5846,Z1006,Z1006⟩,⟨(R (R Z1786 u36 36) u39 39),Z6744,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u56 Z2862 56),Z7351,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z475,(R (R Z4766 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1196 u85 85),Z6217,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2163,Z6862,Z2163,Z2163⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7467,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4858 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1398 27),Z6472,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,Z7126,Z2438,Z2438⟩,⟨Z3263,Z7701,Z3263,Z3263⟩⟩,⟨⟨Z783,(R Z5148 u36 36),Z783,Z783⟩,⟨Z1552,Z6607,Z1552,Z1552⟩,⟨Z2641,Z7239,Z2641,Z2641⟩,⟨Z3446,Z7783,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1030 82),Z5997,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1860,Z6769,Z1860,Z1860⟩,⟨(R u56 Z2881 56),Z7372,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z510,(R (R Z4785 u8 8) u72 72),Z510,Z510⟩,⟨(R Z1248 u72 72),(R (R Z6265 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2284 37),Z6879,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),Z7485,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u6 Z689 6),(R (R Z4889 u8 8) u72 72),(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u21 Z1449 21),Z6519,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2475,(R (R Z7145 u44 44) u108 108),Z2475,Z2475⟩,⟨(R u56 Z3281 56),Z7733,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z822,Z5181,Z822,Z822⟩,⟨(R u91 Z1591 91),(R (R Z6636 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2675,(R (R Z7258 u44 44) u108 108),Z2675,Z2675⟩,⟨Z3540,Z7803,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z191,Z3860,Z191,Z191⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6124,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6821,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u121 Z2941 121),Z7393,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z566,(R (R Z4806 u8 8) u72 72),Z566,Z566⟩,⟨Z1319,Z6316,Z1319,Z1319⟩,⟨(R Z2350 u38 38),Z7058,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3187,Z7654,Z3187,Z3187⟩⟩,⟨⟨(R Z722 u70 70),(R Z5078 u36 36),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1503,Z6546,Z1503,Z1503⟩,⟨(R (R Z2537 u97 97) u117 117),Z7163,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3319,(R (R Z7749 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u82 Z918 82),Z5403,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1635,Z6657,Z1635,Z1635⟩,⟨(R u37 Z2712 37),Z7278,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3635,(R (R Z7820 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3707,Z7841,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z964 91),(R Z5708 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6700,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2807 56),(R (R Z7336 u44 44) u108 108),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4752 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1160 21),Z6170,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2122,Z6847,Z2122,Z2122⟩,⟨(R u121 Z2978 121),Z7450,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z619,(R (R Z4842 u8 8) u72 72),Z619,Z619⟩,⟨(R u91 Z1384 91),Z6458,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R (R Z7111 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3233,Z7678,Z3233,Z3233⟩⟩,⟨⟨Z766,Z5115,Z766,Z766⟩,⟨Z1533,Z6582,Z1533,Z1533⟩,⟨(R u82 Z2587 82),Z7200,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3385,Z7770,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3750,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1014,Z5854,Z1014,Z1014⟩,⟨Z1801,Z6749,Z1801,Z1801⟩,⟨(R u56 Z2866 56),Z7356,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z485 u2 2),(R (R Z4770 u8 8) u72 72),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1201,Z6221,Z1201,Z1201⟩,⟨(R Z2167 u108 108),(R (R Z6866 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z3074,(R (R Z7471 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z675,(R (R (R Z4865 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨(R u91 Z1421 91),Z6493,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2445,Z7131,Z2445,Z2445⟩,⟨Z3267,(R (R Z7713 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨(R Z798 u8 8),(R Z5155 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),Z6617,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2646,Z7245,Z2646,Z2646⟩,⟨Z3469,Z7788,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3824,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1034,(R (R Z6001 u44 44) u108 108),Z1034,Z1034⟩,⟨Z1867,Z6775,Z1867,Z1867⟩,⟨(R u57 Z2927 57),Z7376,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4792 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6274,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),Z6883,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),(R (R Z7636 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z700,(R (R Z4901 u8 8) u72 72),Z700,Z700⟩,⟨(R u21 Z1467 21),Z6524,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2482 u108 108),Z7150,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3294,Z7737,Z3294,Z3294⟩⟩,⟨⟨(R Z827 u72 72),Z5191,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z6640 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2683,Z7266,Z2683,Z2683⟩,⟨Z3574,Z7807,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3866,(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1099 21),Z6132,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6826,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2945 121),Z7426,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z577,(R (R Z4812 u8 8) u72 72),Z577,Z577⟩,⟨Z1345,(R (R Z6322 u44 44) u108 108),Z1345,Z1345⟩,⟨(R Z2355 u38 38),Z7065,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3195,Z7658,Z3195,Z3195⟩⟩,⟨⟨Z728,Z5088,Z728,Z728⟩,⟨Z1507,Z6556,Z1507,Z1507⟩,⟨Z2553,Z7169,Z2553,Z2553⟩,⟨Z3327,(R (R Z7753 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u82 Z924 82),Z5432,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1642,Z6663,Z1642,Z1642⟩,⟨Z2753,Z7282,Z2753,Z2753⟩,⟨Z3642,(R (R Z7824 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,Z7846,(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z5750,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6733,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2821,Z7340,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4757 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1167,Z6193,Z1167,Z1167⟩,⟨Z2137,Z6853,Z2137,Z2137⟩,⟨(R u121 Z2982 121),Z7457,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4847 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1389 91),Z6463,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z7115,Z2401,Z2401⟩,⟨Z3241,Z7685,Z3241,Z3241⟩⟩,⟨⟨Z772,(R Z5128 u36 36),Z772,Z772⟩,⟨Z1538,Z6587,Z1538,Z1538⟩,⟨Z2606,Z7230,Z2606,Z2606⟩,⟨Z3415,Z7775,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1019 82),Z5923,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1845,Z6756,Z1845,Z1845⟩,⟨(R u56 Z2870 56),Z7360,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z497,(R (R Z4775 u8 8) u72 72),Z497,Z497⟩,⟨(R u56 Z1208 56),Z6226,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2193 u44 44),Z6870,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3096,Z7475,Z3096,Z3096⟩⟩,⟨⟨(R u6 Z680 6),(R (R Z4874 u8 8) u72 72),(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1425 91),(R (R Z6505 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2455,Z7135,Z2455,Z2455⟩,⟨Z3271,(R (R Z7717 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨(R Z803 u8 8),Z5163,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1570 27),Z6622,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2651,(R (R Z7250 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3509,Z7793,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z176,Z3833,Z176,Z176⟩,⟨(R u21 Z1044 21),Z6010,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1882 37),Z6785,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),(R (R Z7380 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4797 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6286,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2329,Z7045,Z2329,Z2329⟩,⟨Z3172,(R (R Z7645 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z707,(R Z4981 u36 36),Z707,Z707⟩,⟨Z1483,Z6534,Z1483,Z1483⟩,⟨(R Z2486 u108 108),(R (R Z7154 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3306,(R (R Z7741 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5282,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1618,(R (R Z6644 u44 44) u108 108),Z1618,Z1618⟩,⟨(R Z2694 u120 120),Z7270,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3602,Z7811,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3875,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u6 Z1109 6),Z6138,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z6832 u44 44) u108 108),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2949 57),Z7430,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z592,(R (R Z4817 u8 8) u72 72),Z592,Z592⟩,⟨Z1356,Z6333,Z1356,Z1356⟩,⟨Z2374,Z7072,Z2374,Z2374⟩,⟨Z3200,Z7663,Z3200,Z3200⟩⟩,⟨⟨Z747,(R Z5092 u36 36),Z747,Z747⟩,⟨Z1511,Z6563,Z1511,Z1511⟩,⟨Z2570,Z7178,Z2570,Z2570⟩,⟨Z3351,Z7757,Z3351,Z3351⟩⟩,⟨⟨(R u82 Z928 82),(R Z5454 u36 36),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1647,Z6673,Z1647,Z1647⟩,⟨(R u56 Z2764 56),Z7289,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3651,(R (R Z7828 u44 44) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3721,Z7851,(R u65 Z63 65)⟩,⟨(R u91 Z982 91),(R Z5760 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1761 u97 97) u102 102),Z6740,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2850,(R (R Z7346 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z462,(R (R Z4761 u8 8) u72 72),Z462,Z462⟩,⟨Z1182,Z6203,Z1182,Z1182⟩,⟨Z2152,Z6858,Z2152,Z2152⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7463,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,(R (R Z4853 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1393 91),(R (R Z6468 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u103 Z2417 103),(R (R Z7121 u44 44) u108 108),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3258,Z7694,Z3258,Z3258⟩⟩,⟨⟨Z776,Z5135,Z776,Z776⟩,⟨Z1548,(R (R Z6602 u44 44) u108 108),Z1548,Z1548⟩,⟨Z2623,Z7234,Z2623,Z2623⟩,⟨Z3437,(R (R Z7779 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3784,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1026 82),Z5981,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1851,Z6761,Z1851,Z1851⟩,⟨(R u56 Z2876 56),Z7366,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z504,(R (R Z4781 u8 8) u72 72),Z504,Z504⟩,⟨(R u56 Z1219 56),Z6250,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2221 u108 108),Z6874,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3102 u108 108),Z7481,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u6 Z685 6),(R (R Z4884 u8 8) u72 72),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u91 Z1429 91),Z6510,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2463,Z7140,Z2463,Z2463⟩,⟨Z3276,Z7721,Z3276,Z3276⟩⟩,⟨⟨Z813,Z5175,Z813,Z813⟩,⟨(R u91 Z1584 91),Z6628,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2658 56),Z7254,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3517,(R (R Z7799 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z187,Z3840,Z187,Z187⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6020,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6789,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨(R u121 Z2937 121),Z7384,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4801 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6307,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z7050,Z2341,Z2341⟩,⟨Z3179,Z7649,Z3179,Z3179⟩⟩,⟨⟨Z716,Z5071,Z716,Z716⟩,⟨(R Z1499 u85 85),(R (R Z6541 u44 44) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2497 57),Z7159,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R Z3314 u120 120),Z7745,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u82 Z910 82),(R Z5373 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1626,(R (R Z6648 u44 44) u108 108),Z1626,Z1626⟩,⟨(R Z2699 u120 120),(R (R Z7274 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3616,Z7815,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3881,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u82 Z1134 82),(R (R Z6144 u44 44) u108 108),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u57 Z2070 57),Z6837,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2953 57),Z7438,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z603,(R (R Z4827 u8 8) u72 72),Z603,Z603⟩,⟨(R u27 Z1368 27),Z6337,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2379 u102 102) u109 109),Z7076,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3204,(R (R Z7669 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z754,Z5097,Z754,Z754⟩,⟨Z1517,Z6569,Z1517,Z1517⟩,⟨Z2578,Z7182,Z2578,Z2578⟩,⟨Z3372,Z7761,Z3372,Z3372⟩⟩,⟨⟨(R u82 Z932 82),(R Z5472 u36 36),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1651,Z6688,Z1651,Z1651⟩,⟨Z2797,Z7296,Z2797,Z2797⟩,⟨Z3666,(R (R Z7832 u44 44) u108 108),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z7838,(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z5675,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1656,Z6695,Z1656,Z1656⟩,⟨(R (R Z2804 u102 102) u117 117),Z7304,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u1 Z411 1),Z4671,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1151 21),Z6158,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u121 Z2106 121),Z6844,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R (R Z7446 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4838 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1381 91),Z6348,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2386,Z7108,Z2386,Z2386⟩,⟨Z3209,Z7674,Z3209,Z3209⟩⟩,⟨⟨Z763,(R Z5105 u36 36),Z763,Z763⟩,⟨Z1526,(R (R Z6576 u44 44) u108 108),Z1526,Z1526⟩,⟨(R u82 Z2583 82),(R (R Z7195 u44 44) u108 108),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3380,Z7766,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3745,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1008,Z5850,Z1008,Z1008⟩,⟨(R (R Z1787 u36 36) u39 39),Z6745,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u56 Z2863 56),Z7353,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z478,(R (R Z4767 u8 8) u72 72),Z478,Z478⟩,⟨(R Z1197 u85 85),Z6218,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2164 u108 108),(R (R Z6863 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7468 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1399 27),Z6478,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2439,Z7128,Z2439,Z2439⟩,⟨Z3264,Z7703,Z3264,Z3264⟩⟩,⟨⟨Z784,(R Z5150 u36 36),Z784,Z784⟩,⟨Z1553,Z6610,Z1553,Z1553⟩,⟨Z2642,(R (R Z7241 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3447,Z7785,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1031 82),Z5998,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1863,Z6771,Z1863,Z1863⟩,⟨(R u57 Z2918 57),Z7373,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4787 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1249 u120 120),(R (R Z6266 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2285 37),Z6880,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),Z7486,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z690,(R (R Z4891 u8 8) u72 72),Z690,Z690⟩,⟨(R u21 Z1455 21),Z6520,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2476,Z7146,Z2476,Z2476⟩,⟨(R u56 Z3282 56),(R (R Z7734 u44 44) u108 108),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R Z824 u72 72),Z5182,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),(R (R Z6637 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2677,Z7262,Z2677,Z2677⟩,⟨Z3564,Z7804,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3861,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1095,Z6126,Z1095,Z1095⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z6822 u44 44) u108 108),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2942 121),Z7394,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z567,(R (R Z4808 u8 8) u72 72),Z567,Z567⟩,⟨(R Z1329 u18 18),Z6317,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2351 u38 38),(R (R Z7061 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3192,Z7655,Z3192,Z3192⟩⟩,⟨⟨(R Z723 u70 70),Z5083,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1504,Z6548,Z1504,Z1504⟩,⟨Z2541,Z7165,Z2541,Z2541⟩,⟨Z3321,(R (R Z7750 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u82 Z920 82),Z5405,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1636,Z6658,Z1636,Z1636⟩,⟨(R u37 Z2714 37),Z7279,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3637,(R (R Z7821 u44 44) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z7842,(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z5735,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1712,Z6708,Z1712,Z1712⟩,⟨(R u56 Z2810 56),Z7337,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4753 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1162 21),Z6173,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2126,Z6848,Z2126,Z2126⟩,⟨(R u121 Z2979 121),Z7451,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z621,(R (R Z4843 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1385 91),Z6459,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2394,Z7112,Z2394,Z2394⟩,⟨Z3234,Z7680,Z3234,Z3234⟩⟩,⟨⟨Z768,Z5116,Z768,Z768⟩,⟨Z1535,Z6584,Z1535,Z1535⟩,⟨Z2588,Z7201,Z2588,Z2588⟩,⟨Z3390,Z7771,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1015 u18 18),Z5860,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u103 Z1808 103),Z6752,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2867 56),Z7357,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z488,(R (R Z4771 u8 8) u72 72),Z488,Z488⟩,⟨Z1202,Z6222,Z1202,Z1202⟩,⟨(R Z2169 u108 108),(R (R Z6867 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7472 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u6 Z676 6),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1422 91),Z6495,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,Z7132,Z2449,Z2449⟩,⟨Z3268,(R (R Z7714 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨(R Z799 u8 8),(R Z5156 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),Z6618,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2647,Z7246,Z2647,Z2647⟩,⟨Z3470,Z7790,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3828,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1035,(R (R Z6002 u44 44) u108 108),Z1035,Z1035⟩,⟨(R Z1868 u108 108),Z6776,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7377 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4793 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6276,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2294 37),Z7041,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3144 121),Z7640,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z701,(R (R Z4902 u8 8) u72 72),Z701,Z701⟩,⟨Z1470,Z6525,Z1470,Z1470⟩,⟨(R Z2483 u108 108),Z7151,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3297,Z7738,Z3297,Z3297⟩⟩,⟨⟨(R Z828 u72 72),Z5192,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1603,(R (R Z6641 u44 44) u108 108),Z1603,Z1603⟩,⟨Z2687,Z7267,Z2687,Z2687⟩,⟨Z3575,Z7808,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3868,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z6133,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6827,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2946,(R (R Z7427 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z579,(R (R Z4814 u8 8) u72 72),Z579,Z579⟩,⟨(R u82 Z1347 82),(R (R Z6324 u44 44) u108 108),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2367,Z7066,Z2367,Z2367⟩,⟨Z3196,(R (R Z7660 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z729,Z5089,Z729,Z729⟩,⟨Z1508,Z6560,Z1508,Z1508⟩,⟨Z2558,Z7171,Z2558,Z2558⟩,⟨Z3337,Z7754,Z3337,Z3337⟩⟩,⟨⟨(R u82 Z925 82),(R Z5433 u36 36),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1643,Z6664,Z1643,Z1643⟩,⟨(R u56 Z2754 56),Z7283,(R u56 Z2754 56),(R u56 Z2754 56)⟩,⟨Z3644,(R (R Z7825 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,Z7848,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z5751,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1752,Z6736,Z1752,Z1752⟩,⟨Z2824,Z7341,Z2824,Z2824⟩⟩,⟨⟨Z455,(R (R (R Z4758 u8 8) u36 36) u72 72),Z455,Z455⟩,⟨Z1173,Z6195,Z1173,Z1173⟩,⟨(R Z2140 u44 44),Z6855,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2999,Z7460,Z2999,Z2999⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4848 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z6465 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2403 u39 39),Z7116,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3245,Z7688,Z3245,Z3245⟩⟩,⟨⟨Z773,Z5129,Z773,Z773⟩,⟨Z1539,Z6588,Z1539,Z1539⟩,⟨Z2613,(R (R Z7231 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3417,(R (R Z7776 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3775,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1021,Z5938,Z1021,Z1021⟩,⟨Z1847,(R (R Z6757 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u56 Z2871 56),Z7361,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z498,(R (R Z4776 u8 8) u72 72),Z498,Z498⟩,⟨(R u56 Z1210 56),Z6233,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2217 u108 108),Z6871,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3099 u108 108),Z7476,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z681,(R (R Z4876 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1426 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2458 u44 44),Z7136,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u56 Z3272 56),Z7718,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z807,Z5165,Z807,Z807⟩,⟨(R u27 Z1571 27),Z6624,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u56 Z2652 56),Z7251,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3510,Z7796,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z177,Z3835,Z177,Z177⟩,⟨(R u21 Z1046 21),Z6014,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1883 37),(R (R Z6786 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),(R (R Z7381 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4798 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6288,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2330,(R (R Z7046 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3173,Z7646,Z3173,Z3173⟩⟩,⟨⟨Z709,Z5065,Z709,Z709⟩,⟨(R Z1494 u85 85),Z6536,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2487 u108 108),(R (R Z7155 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3309,Z7742,Z3309,Z3309⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5317 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1620,(R (R Z6645 u44 44) u108 108),Z1620,Z1620⟩,⟨(R Z2695 u120 120),Z7271,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3603,Z7812,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3876,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u6 Z1111 6),(R (R Z6141 u44 44) u108 108),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u103 Z2042 103),Z6833,(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u57 Z2950 57),Z7432,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z593,(R (R Z4819 u8 8) u72 72),Z593,Z593⟩,⟨(R u27 Z1362 27),Z6334,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2376 u102 102) u109 109),Z7073,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3201,Z7665,Z3201,Z3201⟩⟩,⟨⟨Z751,Z5093,Z751,Z751⟩,⟨Z1512,Z6564,Z1512,Z1512⟩,⟨(R u82 Z2571 82),Z7179,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3352,Z7758,Z3352,Z3352⟩⟩,⟨⟨(R u82 Z929 82),Z5463,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1648,Z6674,Z1648,Z1648⟩,⟨(R u56 Z2766 56),Z7290,(R u56 Z2766 56),(R u56 Z2766 56)⟩,⟨Z3661,(R (R Z7829 u44 44) u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3733,Z7852,(R u82 (R u65 Z64 65) 82)⟩,⟨Z985,(R Z5776 u36 36),Z985,Z985⟩,⟨(R Z1762 u97 97),(R (R Z6741 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7347,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z463,(R (R Z4762 u8 8) u72 72),Z463,Z463⟩,⟨Z1183,Z6204,Z1183,Z1183⟩,⟨Z2160,Z6859,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7464,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4854 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1394,Z6469,Z1394,Z1394⟩,⟨(R Z2431 u109 109),Z7122,(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3259,Z7695,Z3259,Z3259⟩⟩,⟨⟨Z777,Z5136,Z777,Z777⟩,⟨Z1549,(R (R Z6603 u44 44) u108 108),Z1549,Z1549⟩,⟨Z2626,Z7235,Z2626,Z2626⟩,⟨Z3441,(R (R Z7780 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3786,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1027 82),Z5982,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1854,Z6762,Z1854,Z1854⟩,⟨(R u56 Z2877 56),Z7369,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z506,(R (R Z4782 u8 8) u72 72),Z506,Z506⟩,⟨Z1229,Z6252,Z1229,Z1229⟩,⟨Z2222,Z6876,Z2222,Z2222⟩,⟨(R Z3103 u108 108),Z7482,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u6 Z686 6),(R (R Z4886 u8 8) u72 72),(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1430 91),Z6512,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,Z7141,Z2464,Z2464⟩,⟨Z3277,Z7723,Z3277,Z3277⟩⟩,⟨⟨Z815,Z5176,Z815,Z815⟩,⟨(R u91 Z1585 91),(R (R Z6630 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2660 56),Z7255,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3519,(R (R Z7800 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3854,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6022,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6790,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨(R u121 Z2938 121),Z7385,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4802 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6308,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z7052,Z2342,Z2342⟩,⟨Z3180,Z7650,Z3180,Z3180⟩⟩,⟨⟨(R Z718 u70 70),Z5072,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1500,(R (R Z6542 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u121 Z2516 121),Z7160,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3315 u120 120),Z7746,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u82 Z911 82),(R Z5376 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1628,(R (R Z6649 u44 44) u108 108),Z1628,Z1628⟩,⟨(R u37 Z2703 37),(R (R Z7275 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3620,Z7817,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u103 Z345 103),Z3883,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1136,Z6148,Z1136,Z1136⟩,⟨(R u57 Z2074 57),Z6839,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2954 57),Z7440,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z605,(R (R (R Z4828 u8 8) u36 36) u72 72),Z605,Z605⟩,⟨(R u27 Z1377 27),Z6338,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7078,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3205,(R (R Z7670 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z755,Z5099,Z755,Z755⟩,⟨Z1518,Z6570,Z1518,Z1518⟩,⟨Z2579,Z7184,Z2579,Z2579⟩,⟨Z3373,Z7762,Z3373,Z3373⟩⟩,⟨⟨(R u82 Z933 82),Z5493,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1652,Z6689,Z1652,Z1652⟩,⟨(R (R (R Z2800 u102 102) u117 117) u120 120),Z7299,(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z2800 u102 102) u117 117) u120 120)⟩,⟨Z3668,Z7833,Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35954 ok35954)
