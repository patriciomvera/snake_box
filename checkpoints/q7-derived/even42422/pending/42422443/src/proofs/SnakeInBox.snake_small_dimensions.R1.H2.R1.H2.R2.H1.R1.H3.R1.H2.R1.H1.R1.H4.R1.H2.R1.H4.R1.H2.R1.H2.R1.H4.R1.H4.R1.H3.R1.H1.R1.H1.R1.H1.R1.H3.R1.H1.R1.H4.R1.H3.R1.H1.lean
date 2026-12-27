import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s22861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892087766876188) (lf 57349) (lf 57349)) (node (lf 92919873962120) (lf 1153057303420731400) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040714383) (lf 120956614574106) (lf 16040714383) (lf 16040714383)) (node (lf 16980549813) (lf 1071978764487606352) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269899) (lf 1144021520621748288) (lf 1269899) (lf 1269899)) (node (lf 93091568025198314593337380) (lf 639585919246123016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861204) (lf 14899019870) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711701987074490430)) (node (node (lf 33537051025421) (lf 8264916049926136627228) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 1152996279988322312) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668572) (lf 8707745996286051516448) (lf 140752589668572) (lf 140752589668572)) (lf 3244303)) (node (node (lf 15100813471) (lf 1144024267790204968) (lf 15100813471) (lf 15100813471)) (node (lf 581699) (lf 84671925010446) (lf 581699) (lf 581699)) (node (lf 130307900350637) (lf 108858631045162) (lf 130307900350637) (lf 130307900350637)) (lf 3260753))) (node (node (node (lf 1335435) (lf 1026913083346157608) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 2023528) (lf 59927477723179) (lf 59927477723179)) (node (lf 7852499029) (lf 103365099356196) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284664) (lf 1071986461069115496) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222791) (lf 1117015865977405536) (lf 11745222791) (lf 11745222791)) (node (lf 1564839) (lf 140746616209416) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520860) (lf 84669375004698) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8658083961)) (node (node (lf 121508719763613) (lf 900825489059872796) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399599773) (lf 120955675049996) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731139018789) (lf 8781641058972081029152) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 1351717) (lf 9297969755648862617644) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511682) (lf 6051252710184853962766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203773255855) (lf 1153051255569743914) (lf 140203773255855) (lf 140203773255855)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 878307492130979886) (lf 11074117765) (lf 11074117765)) (node (lf 3154468879) (lf 107757508788275) (lf 3154468879) (lf 3154468879)) (node (lf 1108007568553853078) (lf 15972810794) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9372081034554964132026)) (node (node (lf 10268893331) (lf 8264898033328603856920) (lf 10268893331) (lf 10268893331)) (node (lf 12416622761) (lf 891787497708011528) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 999883785980477466) (lf 140202699612375) (lf 140202699612375)) (lf 141304359002305)) (node (node (lf 86441664369572614550765582) (lf 9298275991627431346204) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592287) (lf 738667310071709708) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1062939679261016100) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 95119098552453) (lf 8265006138411358617658) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490503816) (lf 8117414147233648443406) (lf 13490503816) (lf 13490503816)) (node (lf 13577380159482921549904) (lf 107759119499332) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 3473785))) (node (node (node (lf 9740061028098481635332) (lf 1008913531397734458) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 532527) (lf 130853897093200) (lf 532527) (lf 532527)) (node (lf 6376087579) (lf 13288210502) (lf 6376087579) (lf 6376087579)) (lf 141304224719069)) (node (node (lf 32437673631771) (lf 6346436651858344083484) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 8191246156226359771144) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010329681) (lf 891800691847544864) (lf 70925010329681) (lf 70925010329681)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 6862972514117985091624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 891789699013197836) (lf 1581121) (lf 1581121)) (node (lf 8121032745) (lf 8781641061171104284708) (lf 8121032745) (lf 8121032745)) (lf 3227973)) (node (node (lf 11745435815) (lf 1117018065336205412) (lf 11745435815) (lf 11745435815)) (node (lf 1053962173398139018) (lf 990869990327156750) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1728691) (lf 1071965570347958342) (lf 1728691) (lf 1728691)) (lf 878296495538143256)))) (node (node (node (node (lf 286727) (lf 1116999920441557020) (lf 286727) (lf 286727)) (node (lf 90068884478223274941366282) (lf 846775145632071692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 90170691190816) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 140746079141968) (lf 991351) (lf 991351))) (node (node (lf 1206988891270258698) (lf 125357748478052) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1098981675520925874) (lf 87970057289736) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12839492374438441811996) (lf 15972810856) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358887615)) (node (node (lf 51129505521677) (lf 7084333436405832597532) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 7305550241306580729868) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589652128) (lf 891800694129475616) (lf 140752589652128) (lf 140752589652128)) (lf 3195163)) (node (node (lf 15100813469) (lf 8265105207707556298792) (lf 15100813469) (lf 15100813469)) (node (lf 1859779) (lf 103363622961166) (lf 1859779) (lf 1859779)) (node (lf 130307833233580) (lf 122052099571754) (lf 130307833233580) (lf 130307833233580)) (lf 3195229))) (node (node (node (lf 1597603) (lf 783720902490964012) (lf 1597603) (lf 1597603)) (node (lf 4094009357) (lf 135800021450778) (lf 4094009357) (lf 4094009357)) (node (lf 120960574963908) (lf 120957285662756) (lf 120960574963908) (lf 120960574963908)) (lf 8523849851)) (node (node (lf 10805698701) (lf 1117018061242564708) (lf 10805698701) (lf 10805698701)) (node (lf 2023591) (lf 7231844327605877866504) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 846761399320805402) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 990895282853224602) (lf 9298023790048298139676) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472885) (lf 140746884644876) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304280644) (lf 8781650066171335786528) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260715)) (node (node (lf 55528894341157) (lf 900825490133614636) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 8191075022739054264334) (lf 127008023060679) (lf 127008023060679)) (node (lf 1144045712428351662) (lf 882808888037507132) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3539303))) (node (node (node (lf 1006706695) (lf 1116999921649516590) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 107760126328900) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167513) (lf 12617121852) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672658419804)) (node (node (lf 14429642899) (lf 7896161310237346398232) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 1152996279987814408) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 1153006175592775706) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224751841)) (node (node (lf 122606352326807) (lf 7084324430306089467934) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341871) (lf 990868890009813004) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 7305793448880598712356) (lf 131407143297191) (lf 131407143297191)) (lf 3506491)) (node (node (lf 99517413499013) (lf 963880284305670208) (lf 99517413499013) (lf 99517413499013)) (node (lf 876623) (lf 882783597659455502) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 8191345268403510935620) (lf 2056437) (lf 2056437)) (lf 3391869))) (node (node (node (lf 1188972293469052932) (lf 1135009370007896122) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 532521) (lf 135804450832476) (lf 532521) (lf 532521)) (node (lf 16846135515) (lf 140750776959046) (lf 16846135515) (lf 16846135515)) (lf 141304224522429)) (node (node (lf 85232590957988797898440714) (lf 7084306414808068325404) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 74773770665992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 1062937480237760544) (lf 8657838173) (lf 8657838173)) (lf 3211529)) (node (node (lf 53328528793629) (lf 7084387486198430908456) (lf 53328528793629) (lf 53328528793629)) (node (lf 96718788228421268288241696) (lf 76972793921548) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181459499) (lf 103361072824362) (lf 7181459499) (lf 7181459499)) (lf 3162439)) (node (node (lf 15503581351) (lf 9150593983432754987092) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 999877189581914126) (lf 7449747535) (lf 7449747535)) (node (lf 8121131093) (lf 9445723866517553774662) (lf 8121131093) (lf 8121131093)) (lf 1008913529116033048)))) (node (node (node (node (lf 1138821) (lf 1008913529518686238) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 98415820800014) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 108862389141536) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 999920070535397468) (lf 2040055) (lf 2040055))) (node (node (lf 11611119757) (lf 136352865214584) (lf 11611119757) (lf 11611119757)) (node (lf 1515699) (lf 107761266884616) (lf 1515699) (lf 1515699)) (node (lf 121510733455517) (lf 6936696432321592819738) (lf 121510733455517) (lf 121510733455517)) (lf 9445881521099734106334)) (node (node (lf 88521223397517) (lf 7084360458003596869660) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810909) (lf 84671790792716) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 990879885126402080) (lf 15369789603) (lf 15369789603)) (lf 3440927)) (node (node (lf 8265006124671624773784) (lf 9371954888128416448552) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1459212463387459588) (lf 122055320911886) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1957999) (lf 140746078945322) (lf 1957999) (lf 1957999)) (lf 3342685))) (node (node (node (lf 2483101701) (lf 109964250415148) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 135800424300576) (lf 103915460010125) (lf 103915460010125)) (node (lf 1761367) (lf 130852890460196) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 10738581644) (lf 1117019164512288870) (lf 10738581644) (lf 10738581644)) (node (lf 4362543157) (lf 720650714149552136) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 8117450182627737239578) (lf 69825364418591) (lf 69825364418591)) (lf 8658067553)) (node (node (lf 1302559) (lf 1144024266984898588) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 9445426597056309575692) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079493) (lf 8781713116566119088160) (lf 134706081079493) (lf 134706081079493)) (lf 3309873)) (node (node (lf 88255274414894044026257412) (lf 8264979113515059462196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 7231862345302922264590) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909417) (lf 990895279094595644) (lf 909417) (lf 909417)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 864790093830291508) (lf 4764852231) (lf 4764852231)) (node (lf 130853629116558) (lf 999907976914124870) (lf 130853629116558) (lf 130853629116558)) (node (lf 8120967253) (lf 129754989428796) (lf 8120967253) (lf 8120967253)) (lf 114852675792886373586534460)) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 846751503716155400) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 1071941381092343834) (lf 1843297) (lf 1843297)) (lf 1157564759124410592)) (node (node (lf 122606218076303) (lf 8265006123018195828766) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 7231970430594467725324) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 8781532974780047196196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 9371954901322555981888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695939) (lf 8781532962685419290638) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 9445723865418042146884) (lf 2056439) (lf 2056439)) (lf 3359103))) (node (node (node (lf 13490266249) (lf 963877535526600768) (lf 13490266249) (lf 13490266249)) (node (lf 417827) (lf 1153057310131617900) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 15838576720) (lf 14967070875) (lf 14967070875)) (lf 139104127525053)) (node (node (lf 8043492070650799079562) (lf 8486258964412544385052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 8191345235418162102280) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 8117414157129253093408) (lf 70925010313249) (lf 70925010313249)) (lf 3178765)) (node (node (lf 10625612834976808796184) (lf 900825489865179176) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197695649) (lf 8191345237617185357836) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846266603) (lf 990899676335603754) (lf 16846266603) (lf 16846266603)) (lf 3342663)) (node (node (lf 7046766629) (lf 9372081019704308629600) (lf 7046766629) (lf 7046766629)) (node (lf 5302181903) (lf 1152999578523205646) (lf 5302181903) (lf 5302181903)) (node (lf 8389566517) (lf 8781713137456840015942) (lf 8389566517) (lf 8389566517)) (lf 837755301926486044)))) (node (node (node (node (lf 1204359) (lf 774711504212951080) (lf 1204359) (lf 1204359)) (node (lf 7315234859) (lf 1466410) (lf 7315234859) (lf 7315234859)) (node (lf 1744981) (lf 129753110380576) (lf 1744981) (lf 1744981)) (node (lf 8658034793) (lf 1153042459476688988) (lf 8658034793) (lf 8658034793))) (node (node (lf 9961593097067773902854) (lf 1117009268907638868) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023609) (lf 122054918258696) (lf 2023609) (lf 2023609)) (node (lf 139103322218653) (lf 9445453626350655242266) (lf 139103322218653) (lf 139103322218653)) (lf 2105473)) (node (node (lf 121506572230797) (lf 9297969746852769595420) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 103363488743436) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876069) (lf 1153009474127659040) (lf 1876069) (lf 1876069)) (lf 3277089)) (node (node (lf 11208532131) (lf 6862972516317008347180) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 140747018862606) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 69826438291503) (lf 122052770775082) (lf 69826438291503) (lf 69826438291503)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 103365704188044) (lf 1153019921904435236) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976533143) (lf 14764703786) (lf 122609976533143) (lf 122609976533143)) (lf 17114816731)) (node (node (lf 14161240211) (lf 5829873772398985314328) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 8117306057544056471560) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195735) (lf 8191246166121964421146) (lf 123710025195735) (lf 123710025195735)) (lf 70926620958785)) (node (node (lf 52228882915351) (lf 9298167905236374257692) (lf 52228882915351) (lf 52228882915351)) (node (lf 9298023808194401632412) (lf 8781370831999322030092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008066820260036) (lf 891802890870800420) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3473717)) (node (node (lf 99517413499043) (lf 9298023803242437673012) (lf 99517413499043) (lf 99517413499043)) (node (lf 110514274869385) (lf 9445471634152094990350) (lf 110514274869385) (lf 110514274869385)) (node (lf 893009) (lf 8191246189211708604484) (lf 893009) (lf 893009)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1144021519816441908) (lf 13355835527) (lf 13355835527)) (node (lf 4362461229) (lf 120958292295760) (lf 4362461229) (lf 4362461229)) (node (lf 1549304248956272724) (lf 120959433146436) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139105067180253)) (node (node (lf 87971199107208) (lf 7895918118056491204636) (lf 87971199107208) (lf 87971199107208)) (node (lf 34638576050203) (lf 882780300735184904) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690051105) (lf 738678305187987488) (lf 53332690051105) (lf 53332690051105)) (lf 1157563659344150720)) (node (node (lf 8191075032088930599054) (lf 900814494748737576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 882782498147827724) (lf 17114325179) (lf 17114325179)) (node (lf 7047274537) (lf 990882084149657636) (lf 7047274537) (lf 7047274537)) (lf 3522881)) (node (node (lf 8412526040113556504708) (lf 1008922878186094676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925315) (lf 990869989521752078) (lf 1925315) (lf 1925315)) (node (lf 2056403) (lf 8781713136357328388164) (lf 2056403) (lf 2056403)) (lf 3473791))) (node (node (node (lf 221195) (lf 1116998270033264704) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 630578719991365640) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 14764802140) (lf 1810525) (lf 1810525)) (lf 9445872510601273245884)) (node (node (lf 1286173) (lf 6641602571436743295004) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8707863076682223829000) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 882793493264105504) (lf 141302345490653) (lf 141302345490653)) (lf 3293453)) (node (node (lf 10805829789) (lf 1026930677478359080) (lf 10805829789) (lf 10805829789)) (node (lf 1153027620231151776) (lf 9445732841830971326476) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8389501029) (lf 1153029265336860714) (lf 8389501029) (lf 8389501029)) (lf 3293515)) (node (node (lf 89464347826474012186542088) (lf 98415418146824) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16040714439) (lf 10335109146) (lf 16040714439) (lf 16040714439)) (node (lf 16712114389) (lf 1062970465587003472) (lf 16712114389) (lf 16712114389)) (lf 109964250284060))))) (node (node (node (node (node (lf 155653) (lf 1008913529384468508) (lf 155653) (lf 155653)) (node (lf 101166412513416) (lf 12013633548) (lf 101166412513416) (lf 101166412513416)) (node (lf 1071978770998018190) (lf 10335617050) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547861) (lf 1153043558988234832) (lf 16443547861) (lf 16443547861))) (node (node (lf 1155085) (lf 116561655914580) (lf 1155085) (lf 1155085)) (node (lf 11363716799950966136882) (lf 639585920856735752) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 129757271130206) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985967)) (node (node (lf 51129237069837) (lf 9150359765465805717532) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 9445795890026731372552) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709958095008) (lf 8781532972581023940640) (lf 123709958095008) (lf 123709958095008)) (lf 3260687)) (node (node (lf 10805813401) (lf 7896161319033439420456) (lf 10805813401) (lf 10805813401)) (node (lf 1614019) (lf 87970459942926) (lf 1614019) (lf 1614019)) (node (lf 139104127639725) (lf 1062958370958917674) (lf 139104127639725) (lf 139104127639725)) (lf 3342673))) (node (node (node (lf 1597579) (lf 1026927928699289640) (lf 1597579) (lf 1597579)) (node (lf 4094009381) (lf 15839158380) (lf 4094009381) (lf 4094009381)) (node (lf 121510330785989) (lf 107763145932836) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058410315284664) (lf 1153052355081388136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745353871) (lf 1135030264486920288) (lf 11745353871) (lf 11745353871)) (node (lf 1564823) (lf 7305604282303086018568) (lf 1564823) (lf 1564823)) (node (lf 1135028616763703452) (lf 1153006175592464410) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023808609)) (node (node (lf 121508719730829) (lf 7896071240443822080028) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 9396092940) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745918533) (lf 9445723845626832846880) (lf 64328745918533) (lf 64328745918533)) (lf 3457321)) (node (node (lf 29140078370853) (lf 7084387488397454164012) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027664488512300269574) (lf 720654008523685902) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1144045712696983758) (lf 1153052355081388074) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 109964250431534) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 107764152664132) (lf 7449468971) (lf 7449468971)) (node (lf 9076798001593970114710) (lf 17180917802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 10268893319) (lf 7822194189957278826520) (lf 10268893319) (lf 10268893319)) (node (lf 12416622745) (lf 74772159741960) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 84669375315994) (lf 140202699612319) (lf 140202699612319)) (lf 141304358969569)) (node (node (lf 88521357615255) (lf 9372062967922403770396) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523358271) (lf 8117306059743079727116) (lf 8523358271) (lf 8523358271)) (node (lf 61029942616135) (lf 7231970443788607258660) (lf 61029942616135) (lf 61029942616135)) (lf 3522871)) (node (node (lf 125905692598437) (lf 9298023806540972556346) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490487432) (lf 846754802251038734) (lf 13490487432) (lf 13490487432)) (node (lf 1007733) (lf 1062957271447371844) (lf 1007733) (lf 1007733)) (lf 3187075))) (node (node (node (lf 1188963496369373188) (lf 1026922978950807610) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362444841) (lf 140749501890640) (lf 4362444841) (lf 4362444841)) (node (lf 8255135771) (lf 120959567364166) (lf 8255135771) (lf 8255135771)) (lf 141304224719037)) (node (node (lf 85231410240267290920763402) (lf 6420223628153316507676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004373065261234) (lf 891787499989942280) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332689952801) (lf 87966299275296) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 1318945) (lf 7084360464600666636328) (lf 1318945) (lf 1318945)) (node (lf 4362575905) (lf 8707754992490189996044) (lf 4362575905) (lf 4362575905)) (node (lf 1925227) (lf 882808885621522474) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 15503532199) (lf 1117019164847833190) (lf 15503532199) (lf 15503532199)) (node (lf 1695823) (lf 8707854072781503954958) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 1153030364848586822) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 864774695634010123)))) (node (node (node (node (lf 286739) (lf 783713205909569566) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622602) (lf 98415686582284) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 10737762336) (lf 5839167571) (lf 5839167571)) (node (lf 1040503) (lf 1071986461069115472) (lf 1040503) (lf 1040503))) (node (node (lf 9887652997285959254020) (lf 125357748936804) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098979476296319140) (lf 90169080578056) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890978005) (lf 17180917864) (lf 123709890978005) (lf 123709890978005)) (lf 141304358756543)) (node (node (lf 51131384602653) (lf 9150368772665060474908) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311901) (lf 639588118269378572) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 8707755003485306273824) (lf 6913040483) (lf 6913040483)) (lf 3244315)) (node (node (lf 12953329817) (lf 9150548923247225389096) (lf 12953329817) (lf 12953329817)) (node (lf 1613893) (lf 107761669537806) (lf 1613893) (lf 1613893)) (node (lf 138554371817644) (lf 6979977258) (lf 138554371817644) (lf 138554371817644)) (lf 3244381))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365933) (lf 135800021647386) (lf 7315365933) (lf 7315365933)) (node (lf 134155184283858) (lf 122056797306916) (lf 134155184283858) (lf 134155184283858)) (lf 8389615675)) (node (node (lf 10805698697) (lf 1117018065000661092) (lf 10805698697) (lf 10805698697)) (node (lf 2023575) (lf 720650712538939400) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 9445579727140221845530) (lf 53332690001951) (lf 53332690001951)) (lf 8658067577)) (node (node (lf 8117414157133615939724) (lf 1008916278163537948) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 6936669403027247153164) (lf 106115557073053) (lf 106115557073053)) (node (lf 107598678076773038304280612) (lf 9445732852826087604256) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309867)) (node (node (lf 88253503491431971867082756) (lf 9298023798844391161900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007083520135) (lf 720654012684435470) (lf 127007083520135) (lf 127007083520135)) (node (lf 9372022478413690945710) (lf 8117459208518689669180) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309933))) (node (node (node (lf 1543577607) (lf 1135002772938129454) (lf 1543577607) (lf 1543577607)) (node (lf 131404458745999) (lf 135802840219716) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120967255) (lf 120958896275516) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658419772)) (node (node (lf 14429708439) (lf 8265096191712208519192) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 7231970428395444469768) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 990876587396923418) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224751809)) (node (node (lf 122606352326799) (lf 7084360459103108497438) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 76972793610252) (lf 8523341855) (lf 8523341855)) (node (lf 1108016365720846534) (lf 882795692287361060) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3178813)) (node (node (lf 125906229502117) (lf 1008916280579457088) (lf 125906229502117) (lf 125906229502117)) (node (lf 647179) (lf 8117450176030667472910) (lf 647179) (lf 647179)) (node (lf 2007267) (lf 990899677141106756) (lf 2007267) (lf 2007267)) (lf 3416479))) (node (node (node (lf 11342520455) (lf 1144021520219095098) (lf 11342520455) (lf 11342520455)) (node (lf 1369129474180087848) (lf 135804585050206) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14832853147) (lf 14764703824) (lf 14832853147) (lf 14832853147)) (lf 139104664527069)) (node (node (lf 85232590957989897410068490) (lf 900812294920142876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548349) (lf 1062924286098538504) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 1071944679626719264) (lf 6510321697) (lf 6510321697)) (lf 3227913)) (node (node (lf 35736342749209) (lf 900822191330246696) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421857) (lf 1062926485121794060) (lf 106115691421857) (lf 106115691421857)) (node (lf 8255266859) (lf 1071960072789655594) (lf 8255266859) (lf 8255266859)) (lf 3211591)) (node (node (lf 1384489) (lf 9150593984532266614870) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 9445732842930482954254) (lf 5436465167) (lf 5436465167)) (node (lf 8121131061) (lf 999907975907491910) (lf 8121131061) (lf 8121131061)) (lf 1026904287253135384)))) (node (node (node (node (lf 1204357) (lf 1026907585788018718) (lf 1204357) (lf 1204357)) (node (lf 3020251173) (lf 1153019920428040206) (lf 3020251173) (lf 3020251173)) (node (lf 14430134419) (lf 10738073632) (lf 14430134419) (lf 14430134419)) (node (lf 2089207) (lf 9445732885811436437596) (lf 2089207) (lf 2089207))) (node (node (lf 95118293049477) (lf 138551888470140) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564857) (lf 108860778528776) (lf 1564857) (lf 1564857)) (node (lf 139103053766813) (lf 7231844337501482516506) (lf 139103053766813) (lf 139103053766813)) (lf 9445881521099734106302)) (node (node (lf 103914654638235) (lf 900818891990007836) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570745373) (lf 87970325725196) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 999887084515360800) (lf 15504007331) (lf 15504007331)) (lf 3490079)) (node (node (lf 1335331) (lf 8486529186987256873000) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 9530310670) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8523735143) (lf 999920069864292394) (lf 8523735143) (lf 8523735143)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 1008900883859898412) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 1112519960582537248) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054855) (lf 140748495257636) (lf 6376054855) (lf 6376054855)) (lf 16980599003)) (node (node (lf 10738581640) (lf 1135043454868357240) (lf 10738581640) (lf 10738581640)) (node (lf 3825639449) (lf 9445453616455050592264) (lf 3825639449) (lf 3825639449)) (node (lf 69825364353055) (lf 882790196339834906) (lf 69825364353055) (lf 69825364353055)) (lf 8658067521)) (node (node (lf 18144022454287) (lf 8265105201110486532124) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905906333) (lf 6936696424625011425292) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079461) (lf 9445795903220870905888) (lf 134706081079461) (lf 134706081079461)) (lf 3375413)) (node (node (lf 88255274414894044227608580) (lf 9297996781644673400884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 7305649321597894688782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909393) (lf 8781641074365243818044) (lf 909393) (lf 909393)) (lf 3359091))) (node (node (node (lf 4765048839) (lf 109964250480692) (lf 4765048839) (lf 4765048839)) (node (lf 130854635823246) (lf 135802974437446) (lf 130854635823246) (lf 130854635823246)) (node (lf 6510256153) (lf 130854501072956) (lf 6510256153) (lf 6510256153)) (lf 141304224768237)) (node (node (lf 2214797321) (lf 9150593950447406153752) (lf 2214797321) (lf 2214797321)) (node (lf 9150449853405299277976) (lf 7305793433487435923464) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 1153006175592972314) (lf 6510338141) (lf 6510338141)) (lf 1157564759124410560)) (node (node (lf 122606218043535) (lf 6641602578033813061672) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 8117414146134136815628) (lf 17114341567) (lf 17114341567)) (node (lf 7047274597) (lf 9445615761434799013924) (lf 7047274597) (lf 7047274597)) (lf 3375425)) (node (node (lf 8412526040113757855906) (lf 9298276011418640646208) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794255) (lf 8117459183229922230286) (lf 1794255) (lf 1794255)) (node (lf 2023651) (lf 999906876395864132) (lf 2023651) (lf 2023651)) (lf 3383707))) (node (node (node (lf 7379454317793297612932) (lf 1008911878976176192) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417811) (lf 1153057310265835630) (lf 417811) (lf 417811)) (node (lf 14698569883) (lf 15972810832) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345000124)) (node (node (lf 8043618172539944263818) (lf 9150341751067296202780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 990866691792273416) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 8191201133424225517600) (lf 8657838161) (lf 8657838161)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 8265006128515753967656) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 869299194305118368) (lf 990868890815528972) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943843) (lf 999906875724562474) (lf 16040943843) (lf 16040943843)) (lf 3162443)) (node (node (lf 31338833158153) (lf 9150621013826612281444) (lf 31338833158153) (lf 31338833158153)) (node (lf 6375989263) (lf 9445795893325266255886) (lf 6375989263) (lf 6375989263)) (node (lf 7852564565) (lf 9445795924111591833670) (lf 7852564565) (lf 7852564565)) (lf 864776899690758172)))) (node (node (node (node (lf 1335431) (lf 783718703467708456) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 13154803780) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241820755) (lf 130852622024736) (lf 6241820755) (lf 6241820755)) (node (lf 8121032761) (lf 9445795936206219739228) (lf 8121032761) (lf 8121032761))) (node (node (lf 9961593105863866925062) (lf 1144031966183538774) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1564851) (lf 9127657480) (lf 1564851) (lf 1564851)) (node (lf 139103053717661) (lf 6936714446720102334490) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841401)) (node (node (lf 121508719730843) (lf 7084387479601361141788) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187757) (lf 107761535320076) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162520133) (lf 8191345248612301635616) (lf 59930162520133) (lf 59930162520133)) (lf 3326241)) (node (node (lf 15235063971) (lf 900815594528817196) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 693632413309550606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 140203773485231) (lf 129749620686890) (lf 140203773485231) (lf 140203773485231)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1116999921515298860) (lf 9463472261) (lf 9463472261)) (node (lf 129753983254668) (lf 1153057305299779620) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951430) (lf 14898937898) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816699)) (node (node (lf 945853788618670227) (lf 6346382606463792283672) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8120639529) (lf 9445471630853560107016) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862875) (lf 891797395594592282) (lf 140202833862875) (lf 140202833862875)) (lf 8657838145)) (node (node (lf 52228882915343) (lf 9371954881531346681884) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298010295745849426076) (lf 738667307521572876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1062975421309026468) (lf 90165322530852) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3522869)) (node (node (lf 125905692565667) (lf 9371810779537410097204) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490503876) (lf 78070694625294) (lf 13490503876) (lf 13490503876)) (node (lf 1056873) (lf 891820485338775620) (lf 1056873) (lf 1056873)) (lf 3408249))) (node (node (node (lf 13355901063) (lf 864793392365174842) (lf 13355901063) (lf 13355901063)) (node (lf 385069) (lf 122057803939920) (lf 385069) (lf 385069)) (node (lf 1794139) (lf 13154189380) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 101165808427158) (lf 8264852999531353325596) (lf 101165808427158) (lf 101165808427158)) (node (lf 67623924883483) (lf 9445615746041636225032) (lf 67623924883483) (lf 67623924883483)) (node (lf 6510338129) (lf 8191093047033168429088) (lf 6510338129) (lf 6510338129)) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 8264916056523206393896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 882782499758440460) (lf 12819226783) (lf 12819226783)) (node (lf 8121032805) (lf 999889283538616356) (lf 8121032805) (lf 8121032805)) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 1117009269243183188) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925339) (lf 999877188910710798) (lf 1925339) (lf 1925339)) (node (lf 2056371) (lf 990900775847329862) (lf 2056371) (lf 2056371)) (lf 3506559))) (node (node (node (lf 352267) (lf 1116999922857476160) (lf 352267) (lf 352267)) (node (lf 1466515) (lf 630578721601978376) (lf 1466515) (lf 1466515)) (node (lf 53332555767837) (lf 129757136912476) (lf 53332555767837) (lf 53332555767837)) (lf 2089087)) (node (node (lf 18143888236557) (lf 6862963500321660567580) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 9445732839631948070920) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212065) (lf 8117450185926272122912) (lf 123710025212065) (lf 123710025212065)) (lf 3326221)) (node (node (lf 10805829785) (lf 1035937876733116456) (lf 10805829785) (lf 10805829785)) (node (lf 1153027620231119008) (lf 1062926485121990668) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389500973) (lf 108857020432426) (lf 8389500973) (lf 8389500973)) (lf 3178833)) (node (node (lf 92919941079177) (lf 135798813491208) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 103364428267546) (lf 13893165199) (lf 13893165199)) (node (lf 16712114357) (lf 1071977664975962192) (lf 16712114357) (lf 16712114357)) (lf 954848892238331932))))) (node (node (node (node (node (lf 286725) (lf 1026906486276390940) (lf 286725) (lf 286725)) (node (lf 101166412497032) (lf 98415686270988) (lf 101166412497032) (lf 101166412497032)) (node (lf 6510223439) (lf 129752707727386) (lf 6510223439) (lf 6510223439)) (node (lf 16443547829) (lf 129749620686928) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206980094170578948) (lf 117661167542358) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702859460773) (lf 8707502788712033533960) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441861148) (lf 140752387571806) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358985951)) (node (node (lf 51131384569883) (lf 9297933718055750565916) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 9445804897225986129928) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 9445615759235775758368) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326223)) (node (node (lf 106113677893785) (lf 8265096200508301541416) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630403) (lf 90169483231246) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 1153030364848504874) (lf 139104127590573) (lf 139104127590573)) (lf 3277145))) (node (node (node (lf 1335443) (lf 1116999921246863400) (lf 1335443) (lf 1335443)) (node (lf 3020201997) (lf 16577822828) (lf 3020201997) (lf 3020201997)) (node (lf 134705007206597) (lf 108862657576996) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905708437688) (lf 9445804952201567518828) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7600842271574514024582) (lf 1144037463741677664) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023615) (lf 693629114774667272) (lf 2023615) (lf 2023615)) (node (lf 1135030266232471708) (lf 7231970438291049119770) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023808577)) (node (node (lf 846764701413228684) (lf 8265006121918684200988) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115557138605) (lf 129751768203276) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162274341) (lf 999887085186564128) (lf 59930162274341) (lf 59930162274341)) (lf 3162411)) (node (node (lf 55528357437477) (lf 8264979109117012951084) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106338197510) (lf 720654011073822734) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1076488969238724782) (lf 7305793462074738245692) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3359079))) (node (node (node (lf 13221798021) (lf 1026916381881040942) (lf 13221798021) (lf 13221798021)) (node (lf 7449468943) (lf 107760126132292) (lf 7449468943) (lf 7449468943)) (node (lf 6510272597) (lf 107764756545596) (lf 6510272597) (lf 6510272597)) (lf 70926889361469)) (node (node (lf 14429659287) (lf 8265006119719660945432) (lf 14429659287) (lf 14429659287)) (node (lf 16711622837) (lf 990866690986557448) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 1062934181703188506) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969537)) (node (node (lf 88521357615247) (lf 6862945487022662680606) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341791) (lf 8707601870102859120652) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 7305757420083579682852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 125906229469349) (lf 9298167921729048674362) (lf 125906229469349) (lf 125906229469349)) (node (lf 647235) (lf 9445579720543152078862) (lf 647235) (lf 647235)) (node (lf 111830139851395718072385586) (lf 1071964470836330564) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3219847))) (node (node (node (lf 1188972292462395396) (lf 1116994971498381370) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 368681) (lf 140746079264848) (lf 368681) (lf 368681)) (node (lf 14967087323) (lf 13288407110) (lf 14967087323) (lf 14967087323)) (lf 141304224653533)) (node (node (lf 85232590831888008332066826) (lf 6641584557038233780252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 990866690986868744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329633) (lf 999887084515049504) (lf 70925010329633) (lf 70925010329633)) (lf 3383707)) (node (node (lf 18144022470681) (lf 900818892795314216) (lf 18144022470681) (lf 18144022470681)) (node (lf 8657575997) (lf 990868890010124300) (lf 8657575997) (lf 8657575997)) (node (lf 7315742763) (lf 891816085010481194) (lf 7315742763) (lf 7315742763)) (lf 3293509)) (node (node (lf 11745419427) (lf 8265105231896812109908) (lf 11745419427) (lf 11745419427)) (node (lf 5436465223) (lf 8781641049076476379150) (lf 5436465223) (lf 5436465223)) (node (lf 8389599349) (lf 8191345269503022563398) (lf 8389599349) (lf 8389599349)) (lf 878307490654584856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307491057238046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 135799081926668) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14430150867) (lf 103364830920736) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 1153051255569743952) (lf 974951) (lf 974951))) (node (node (lf 10537246853) (lf 126457260564582) (lf 10537246853) (lf 10537246853)) (node (lf 1098981675319574692) (lf 9127149576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123709890977949) (lf 130857722298476) (lf 123709890977949) (lf 123709890977949)) (lf 140204578824415)) (node (node (lf 51131384569869) (lf 9297942725255005323292) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 639588119879991308) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181492323) (lf 8781541979780278698016) (lf 7181492323) (lf 7181492323)) (lf 3277083)) (node (node (lf 15100813465) (lf 9150593959243499175976) (lf 15100813465) (lf 15100813465)) (node (lf 55531042021381) (lf 9530114062) (lf 55531042021381) (lf 55531042021381)) (node (lf 1135037413930598572) (lf 129749620490282) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277149))) (node (node (node (lf 1089541) (lf 864785695783780396) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 98417028759584) (lf 7315234829) (lf 7315234829)) (node (lf 134154714497220) (lf 11006705700) (lf 134154714497220) (lf 134154714497220)) (lf 8523833403)) (node (node (lf 10805682313) (lf 1135032459752079460) (lf 10805682313) (lf 10805682313)) (node (lf 9076653869361316282518) (lf 8117288043145546956808) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 7305793443383040573466) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 990895282651873420) (lf 1026930676673052700) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472877) (lf 693631313797922828) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307497681093) (lf 1071944679627227168) (lf 130307497681093) (lf 130307497681093)) (lf 3178801)) (node (node (lf 88255274414894044227608610) (lf 954873083708735532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023044231) (lf 8707583856803861233678) (lf 127008023044231) (lf 127008023044231)) (node (lf 909421) (lf 891816087292264508) (lf 909421) (lf 909421)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1135014320159031342) (lf 2617319431) (lf 2617319431)) (node (lf 104465350049934) (lf 108863664291910) (lf 104465350049934) (lf 104465350049934)) (node (lf 6510272537) (lf 122058407919676) (lf 6510272537) (lf 6510272537)) (lf 114852675792889672658288700)) (node (node (lf 14429642887) (lf 9150539907251877609496) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 7305757404690416893960) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 9445723842328297963546) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224555201)) (node (node (lf 122608365609119) (lf 7084387480700872769566) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 1062926485121482764) (lf 12953575611) (lf 12953575611)) (node (lf 1108016365720846502) (lf 8117450188125295378468) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277117)) (node (node (lf 125905692565637) (lf 9150548936441364922432) (lf 125905692565637) (lf 125905692565637)) (node (lf 876635) (lf 8191237152325639897102) (lf 876635) (lf 876635)) (node (lf 2007251) (lf 8707854102468317904964) (lf 2007251) (lf 2007251)) (lf 3441021))) (node (node (node (lf 11342651529) (lf 109964250579008) (lf 11342651529) (lf 11342651529)) (node (lf 434227) (lf 135805524607080) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 14898937936) (lf 14967070931) (lf 14967070931)) (lf 139104664527037)) (node (node (lf 120407060603027) (lf 8264898035527627112476) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738222026805) (lf 1071931485487497224) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 1153009474127347744) (lf 70925010313297) (lf 70925010313297)) (lf 3260681)) (node (node (lf 53328528793625) (lf 8264979106917989695528) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 1071933684510752780) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040960235) (lf 891820483057057834) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 2751782921) (lf 9298276029010826690656) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 1062927584633618446) (lf 6375989319) (lf 6375989319)) (node (lf 8389566565) (lf 8707863110767084290118) (lf 8389566565) (lf 8389566565)) (lf 1116999920173121560)))) (node (node (node (node (lf 1335429) (lf 1116999920575774750) (lf 1335429) (lf 1335429)) (node (lf 4094009387) (lf 1153057303823384590) (lf 4094009387) (lf 4094009387)) (node (lf 14698569875) (lf 120957017227296) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 1062970465587101788) (lf 2023655) (lf 2023655))) (node (node (lf 774704907278172292) (lf 139651400097918) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515687) (lf 9127460872) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 720660608143589402) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099733975230)) (node (node (lf 121506840682651) (lf 8264952078723155656732) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899919622172) (lf 90169349013516) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772442787) (lf 87967910199328) (lf 15772442787) (lf 15772442787)) (lf 3178785)) (node (node (lf 2885984291) (lf 9150611973642008690728) (lf 2885984291) (lf 2885984291)) (node (lf 11953940565910645915652) (lf 129751902421006) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927727) (lf 120953259130922) (lf 7449927727) (lf 7449927727)) (lf 3211615))) (node (node (node (lf 2483134469) (lf 1008913530458210348) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 1153057305031344160) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631495) (lf 13153894442) (lf 122609976631495) (lf 122609976631495)) (lf 16980598971)) (node (node (lf 10738565256) (lf 1135043458626453624) (lf 10738565256) (lf 10738565256)) (node (lf 8120639541) (lf 6936714436824497684488) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 891797393983979546) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8658034785)) (node (node (lf 52229017165851) (lf 9371909845535072895004) (lf 52229017165851) (lf 52229017165851)) (node (lf 7084401006900703232156) (lf 720652911562194956) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497435301) (lf 9445804910420125663264) (lf 130307497435301) (lf 130307497435301)) (lf 3391797)) (node (node (lf 95119098552483) (lf 7896071253637961613364) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466154191170060422) (lf 738668409583337486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893033) (lf 891820483728162884) (lf 893033) (lf 893033)) (lf 3391859))) (node (node (node (lf 9597689991) (lf 1026919680415924276) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 1153030368271532102) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 140750105870396) (lf 8120868889) (lf 8120868889)) (lf 141304224768221)) (node (node (lf 88520954929289) (lf 6346391615862070296604) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 882780299124572168) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 9445804907121590779930) (lf 53332690051153) (lf 53332690051153)) (lf 1157564759124213952)) (node (node (lf 122608365592719) (lf 6862963506918730334248) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 846753702739410956) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 891802891542118436) (lf 57731273498665) (lf 57731273498665)) (lf 3408193)) (node (node (lf 8412490009117514285188) (lf 9372062987713613070400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925327) (lf 891790798524825614) (lf 1925327) (lf 1925327)) (node (lf 2023603) (lf 1062957271447568452) (lf 2023603) (lf 2023603)) (lf 3408255))) (node (node (node (lf 106507) (lf 1008913531800387648) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 76974940848136) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 17180917840) (lf 16846119067) (lf 16846119067)) (lf 9445872513899808129212)) (node (node (lf 8043618171440365453450) (lf 9297915703657241051164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 9445723832432693313544) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 846764697855688736) (lf 6510223393) (lf 6510223393)) (lf 3244301)) (node (node (lf 10625756967207516225560) (lf 954873083440300072) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1153027620231151800) (lf 9445723834631716569100) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846282987) (lf 107759119401002) (lf 16846282987) (lf 16846282987)) (lf 3195211)) (node (node (lf 57727112224777) (lf 9372081032898448162936) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731087) (lf 87971265249306) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 999920069864292432) (lf 16980582645) (lf 16980582645)) (lf 878307490923020316)))) (node (node (node (node (lf 1597575) (lf 878307491728326696) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 1466448) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 140748226822176) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950943288) (lf 1062971565098729566) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9961593105864873598986) (lf 1026943869671735392) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466535) (lf 129751499767816) (lf 1466535) (lf 1466535)) (node (lf 1135030266232520916) (lf 738675006653104154) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658083965)) (node (node (lf 103914654638221) (lf 8264979100320919928860) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665325) (lf 108861046964236) (lf 103916399665325) (lf 103916399665325)) (node (lf 55531981545509) (lf 990879885931806752) (lf 55531981545509) (lf 55531981545509)) (lf 3195173)) (node (node (lf 15235080355) (lf 6862999537914772619308) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 693632414920163342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773452495) (lf 130849266532394) (lf 140203773452495) (lf 140203773452495)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1135014320024813612) (lf 11074084997) (lf 11074084997)) (node (lf 129754989961356) (lf 103366105989162) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553951382) (lf 852010) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846250171)) (node (node (lf 2080579607) (lf 7084252369413516525592) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 846751500763217928) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862871) (lf 8707755000186771390490) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002361)) (node (node (lf 52231030431771) (lf 9150611967044938924060) (lf 52231030431771) (lf 52231030431771)) (node (lf 9298023808193998979228) (lf 7231862344203410636812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099004218327990436) (lf 990882084149346340) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359031)) (node (node (lf 125906229436579) (lf 954873084245606452) (lf 125906229436579) (lf 125906229436579)) (node (lf 110514207752328) (lf 78072305238030) (lf 110514207752328) (lf 110514207752328)) (node (lf 860241) (lf 990899676335702084) (lf 860241) (lf 860241)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 878307492936286266) (lf 13356032135) (lf 13356032135)) (node (lf 4362461225) (lf 135804584968272) (lf 4362461225) (lf 4362461225)) (node (lf 6376104027) (lf 129755526299716) (lf 6376104027) (lf 6376104027)) (lf 139105067049149)) (node (node (lf 101165808427144) (lf 9150296715071022415900) (lf 101165808427144) (lf 101165808427144)) (node (lf 94905178124558541550665754) (lf 891787498379329544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 8707601881097975398432) (lf 8657838175) (lf 8657838175)) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 9297933724652820332584) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 891789697402585100) (lf 17114325167) (lf 17114325167)) (node (lf 7047258153) (lf 1071946878650286116) (lf 7047258153) (lf 7047258153)) (lf 3178821)) (node (node (lf 6912548903) (lf 1117010368754810966) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 78072305549326) (lf 1794187) (lf 1794187)) (node (lf 1859795) (lf 108858631127110) (lf 1859795) (lf 1859795)) (lf 3539327))) (node (node (node (lf 1155211) (lf 1135012668542779456) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 78074452492296) (lf 1482805) (lf 1482805)) (node (lf 68725987057693) (lf 130856648556636) (lf 68725987057693) (lf 68725987057693)) (lf 115457138711704186634747966)) (node (node (lf 33537319477275) (lf 7084324429206577840156) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 1062924286098735112) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490593) (lf 8191237162221244547104) (lf 141302345490593) (lf 141302345490593)) (lf 3162383)) (node (node (lf 106113677910169) (lf 1117002670025932840) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620096901280) (lf 1071933684510949388) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 13429788191944845590572) (lf 990900775847247914) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211601)) (node (node (lf 101716168319113) (lf 135798813687816) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040845519) (lf 107762474844186) (lf 16040845519) (lf 16040845519)) (node (lf 16980549861) (lf 1153042459476590672) (lf 16980549861) (lf 16980549861)) (lf 954870333855924252))))) (node (node (node (node (node (lf 155655) (lf 1116978478823964700) (lf 155655) (lf 155655)) (node (lf 90067113590792198824411146) (lf 135799081615372) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 184724396580942) (lf 140747824168986) (lf 184724396580942) (lf 184724396580942)) (node (lf 16443416757) (lf 130849266532432) (lf 16443416757) (lf 16443416757))) (node (node (lf 1206988890263601156) (lf 123158725681248) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002857885867424759972) (lf 84671522357256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492372788973043740) (lf 15838576744) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358887647)) (node (node (lf 33537319477261) (lf 9371720694350722990108) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221912093) (lf 78074720927756) (lf 35738221912093) (lf 35738221912093)) (node (lf 140752589668512) (lf 891800692518862880) (lf 140752589668512) (lf 140752589668512)) (lf 3162395)) (node (node (lf 12953329821) (lf 9150539916047970631720) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 9529802766) (lf 1728707) (lf 1728707)) (node (lf 138554371817700) (lf 120952453726250) (lf 138554371817700) (lf 138554371817700)) (lf 3178845))) (node (node (node (lf 1597587) (lf 1135014319756378152) (lf 1597587) (lf 1597587)) (node (lf 7315234853) (lf 98416626106394) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653364932) (lf 11006509092) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140754200477880)) (node (node (lf 9597722761) (lf 1035953271707844708) (lf 9597722761) (lf 9597722761)) (node (lf 1368215) (lf 693629116385280008) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 8117414153830718210074) (lf 1826911) (lf 1826911)) (lf 8658083905)) (node (node (lf 990879889489084556) (lf 9150449837458353291292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557138589) (lf 130851279847436) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328208785445) (lf 8707863089876363362336) (lf 64328208785445) (lf 64328208785445)) (lf 3195179)) (node (node (lf 55528894308389) (lf 9297996777246626889772) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736550504384708614) (lf 8117288046444081840142) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1144045712696787118) (lf 8117450201319434911804) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3408231))) (node (node (node (lf 1105927) (lf 1116988374428614702) (lf 1105927) (lf 1105927)) (node (lf 61026049810447) (lf 107759119401011) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120885333) (lf 108864268189756) (lf 8120885333) (lf 8120885333)) (lf 68726792364093)) (node (node (lf 10671546515) (lf 9371810764144247308312) (lf 10671546515) (lf 10671546515)) (node (lf 12953526441) (lf 74773770354696) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 1071941381092147226) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358772929)) (node (node (lf 122606352326811) (lf 6862963501421172195358) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228243487) (lf 76971182997516) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 8117414159328276348964) (lf 131407143526599) (lf 131407143526599)) (lf 3391803)) (node (node (lf 125905424130181) (lf 954873085050912832) (lf 125905424130181) (lf 125905424130181)) (node (lf 745551) (lf 7305793436785970806798) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 1153029265336959044) (lf 2023669) (lf 2023669)) (lf 3375485))) (node (node (node (lf 1188972293469052934) (lf 1116999922454822970) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 532525) (lf 140754065293392) (lf 532525) (lf 532525)) (node (lf 14832853203) (lf 129755660517446) (lf 14832853203) (lf 14832853203)) (lf 141304224653501)) (node (node (lf 85232590957989897477251082) (lf 6862945485923151052828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126003273486450842) (lf 999873890375827464) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321745) (lf 87967909888032) (lf 6510321745) (lf 6510321745)) (lf 3178761)) (node (node (lf 35736342749213) (lf 8264952085320225423400) (lf 35736342749213) (lf 35736342749213)) (node (lf 8657575969) (lf 999876089399083020) (lf 8657575969) (lf 8657575969)) (node (lf 7449960491) (lf 990895278289027114) (lf 7449960491) (lf 7449960491)) (lf 3342661)) (node (node (lf 15503515811) (lf 9150548947436481200212) (lf 15503515811) (lf 15503515811)) (node (lf 6376005711) (lf 9445723835731228196878) (lf 6376005711) (lf 6376005711)) (node (lf 8121131109) (lf 990900776652734534) (lf 8121131109) (lf 8121131109)) (lf 109964250251288)))) (node (node (node (node (lf 1106053) (lf 109964250300446) (lf 1106053) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 135799082123276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 107762877497376) (lf 14698586323) (lf 14698586323)) (node (lf 974935) (lf 1153052355081388112) (lf 974935) (lf 974935))) (node (node (lf 11610988677) (lf 136352864755832) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123072213014) (lf 103363220307976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766869) (lf 140753327095916) (lf 139103053766869) (lf 139103053766869)) (lf 140203773386943)) (node (node (lf 10478164998020239958042) (lf 6862999529118679597084) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810925) (lf 9445372553860781031436) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 9445624766435030515744) (lf 15504023779) (lf 15504023779)) (lf 3490077)) (node (node (lf 15101075617) (lf 9298167911833444024360) (lf 15101075617) (lf 15101075617)) (node (lf 1459221260487139394) (lf 120955809267726) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 138554371768492) (lf 130849266335786) (lf 138554371768492) (lf 138554371768492)) (lf 3293533))) (node (node (node (lf 872488965) (lf 878307491996762156) (lf 872488965) (lf 872488965)) (node (lf 33538124849165) (lf 135800424103968) (lf 33538124849165) (lf 33538124849165)) (node (lf 134155184283844) (lf 129753378816036) (lf 134155184283844) (lf 134155184283844)) (lf 17114833147)) (node (node (lf 9530605704) (lf 1144039659006836836) (lf 9530605704) (lf 9530605704)) (node (lf 1515577) (lf 8191075019440519381000) (lf 1515577) (lf 1515577)) (node (lf 69825364451359) (lf 882790194729222170) (lf 69825364451359) (lf 69825364451359)) (lf 70926889590849)) (node (node (lf 990895282853224588) (lf 1117002669220626460) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103915996946589) (lf 693631315408535564) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681061) (lf 1153009474127855648) (lf 130307497681061) (lf 130307497681061)) (lf 3244337)) (node (node (lf 88255274378863047984037892) (lf 7084387492795500675124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489772093634) (lf 8781370833098833657870) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449944145) (lf 8707755018878469062716) (lf 7449944145) (lf 7449944145)) (lf 3457393))) (node (node (node (lf 4764803079) (lf 837768496066019380) (lf 4764803079) (lf 4764803079)) (node (lf 130854635823270) (lf 135802974240838) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120885273) (lf 12617318460) (lf 8120885273) (lf 8120885273)) (lf 114852675792889672121417788)) (node (node (lf 7895918115861830975622) (lf 8265105198911463276568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 8117414143935113560072) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 999883786651680794) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141303956119745)) (node (node (lf 105014032031887) (lf 8412553054010376405022) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 1152998479011069964) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 8191237164420267802660) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3309885)) (node (node (lf 125906229436549) (lf 9298167925027583557696) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175328519692063621130) (lf 882783599270068238) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007219) (lf 8781641078763290329156) (lf 2007219) (lf 2007219)) (lf 3539325))) (node (node (node (lf 13490135177) (lf 954870336271843392) (lf 13490135177) (lf 13490135177)) (node (lf 483379) (lf 140754065293416) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 852048) (lf 16846151899) (lf 16846151899)) (lf 139104664395965)) (node (node (lf 6862900449933387776138) (lf 8412471988117571960860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 1152996279988125704) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555735073) (lf 7231970441589584003104) (lf 53332555735073) (lf 53332555735073)) (lf 3326217)) (node (node (lf 53330676293663) (lf 8412553059507934543912) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197728417) (lf 1152998479011381260) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906726115) (lf 107757508788266) (lf 15906726115) (lf 15906726115)) (lf 3260743)) (node (node (lf 2751766537) (lf 9372063005305799114848) (lf 2751766537) (lf 2751766537)) (node (lf 7449731143) (lf 1071934784022577166) (lf 7449731143) (lf 7449731143)) (node (lf 8389566549) (lf 1153030364848783430) (lf 8389566549) (lf 8389566549)) (lf 774704907143184412)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 3020251149) (lf 417834) (lf 3020251149) (lf 3020251149)) (node (lf 8043744303020015894674) (lf 10738270240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 1071977664976060508) (lf 2023639) (lf 2023639))) (node (node (lf 1171471) (lf 1026937272601968724) (lf 1171471) (lf 1171471)) (node (lf 1515671) (lf 120955406614536) (lf 1515671) (lf 1515671)) (node (lf 123709890928797) (lf 720660609754202138) (lf 123709890928797) (lf 123709890928797)) (lf 9408965512754617893054)) (node (node (lf 103914386186381) (lf 9150395794262824747036) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714830349899516968988) (lf 9395585036) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8634112179769926238370) (lf 1062937480238071840) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211553)) (node (node (lf 2886000675) (lf 9150620980841263448104) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 130851414065166) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523735087) (lf 1071977664975962154) (lf 8523735087) (lf 8523735087)) (lf 3244383))) (node (node (node (lf 4630618117) (lf 1026915282369413164) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 98417296883748) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 655402) (lf 118211661586583) (lf 118211661586583)) (lf 17114816747)) (node (node (lf 10403111059) (lf 1144050657881211000) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 738665111048454152) (lf 4362543129) (lf 4362543129)) (node (lf 105784551419033653416149022) (lf 8117459189826991996954) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658034753)) (node (node (lf 52229017165839) (lf 9150593952646429409308) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697948) (lf 720652913172807692) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705543946405) (lf 882795691481841700) (lf 134705543946405) (lf 134705543946405)) (lf 3424565)) (node (node (lf 125905424130211) (lf 8265006135112823734324) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 8117306060842591354894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1056877) (lf 8117459212916736180292) (lf 1056877) (lf 1056877)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 1116999922052169780) (lf 13355786375) (lf 13355786375)) (node (lf 3154485289) (lf 1153057307581481030) (lf 3154485289) (lf 3154485289)) (node (lf 8120967193) (lf 13153992772) (lf 8120967193) (lf 8120967193)) (lf 141304224768189)) (node (node (lf 101715631349897) (lf 7822131141761518780444) (lf 101715631349897) (lf 101715631349897)) (node (lf 33539064422427) (lf 8117450172732132589576) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329693) (lf 6936714450018637217824) (lf 70925010329693) (lf 70925010329693)) (lf 1157564758855778496)) (node (node (lf 7010483411371519295630) (lf 7084324435803647606824) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 7305793435686459179020) (lf 12819325087) (lf 12819325087)) (node (lf 8121032807) (lf 8117459195324550135844) (lf 8121032807) (lf 8121032807)) (lf 3440961)) (node (node (lf 8412526037914533249156) (lf 9372081002112122585152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794243) (lf 9445624756539425865742) (lf 1794243) (lf 1794243)) (node (lf 2056419) (lf 1153029265337155652) (lf 2056419) (lf 2056419)) (lf 3441023))) (node (node (node (lf 122891) (lf 1026926277485690944) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 7305541231908302716936) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 122060555403356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9335178535360133824700)) (node (node (lf 8043618172539877081226) (lf 6420241642551826022428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 999873891047030792) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010214945) (lf 8781496943784004911136) (lf 70925010214945) (lf 70925010214945)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 1008916278968844328) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933595545760) (lf 999876090070286348) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941613) (lf 1071964470836232234) (lf 1941613) (lf 1941613)) (lf 3260747)) (node (node (lf 7046766601) (lf 12013600776) (lf 7046766601) (lf 7046766601)) (node (lf 14966972615) (lf 90170288537626) (lf 14966972615) (lf 14966972615)) (node (lf 16712114405) (lf 120953259130960) (lf 16712114405) (lf 16712114405)) (lf 109961632899100)))) (node (node (node (node (lf 1204363) (lf 109964250382376) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 1466472) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820741) (lf 11006197796) (lf 6241820741) (lf 6241820741)) (node (lf 140754200477940) (lf 1153043558988316766) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10671480967) (lf 1117015862219309152) (lf 10671480967) (lf 10671480967)) (node (lf 1466519) (lf 130851011411976) (lf 1466519) (lf 1466519)) (node (lf 1008927827197329564) (lf 84667764391962) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023841345)) (node (node (lf 121506840682637) (lf 9297996768450533867548) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021045) (lf 9395896332) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971973) (lf 8707854082677108604960) (lf 59930430971973) (lf 59930430971973)) (lf 3227941)) (node (node (lf 1017911383462019235) (lf 7084360466799689891884) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 9445426598155821203470) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 140746079141930) (lf 140203773452463) (lf 140203773452463)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 810743599766863918) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 12013142058) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 15838576682) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846119099)) (node (node (lf 5838725143) (lf 8264843990133075312664) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 882780298319052808) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 990876586591518746) (lf 140202833862863) (lf 140202833862863)) (lf 141304359002337)) (node (node (lf 86441664369572614550798358) (lf 9150620974244193681436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592315) (lf 7305649320498383061004) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820014244) (lf 999889283538305060) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408183)) (node (node (lf 99517413531813) (lf 9298167918430513791028) (lf 99517413531813) (lf 99517413531813)) (node (lf 110514207752328) (lf 1152999578522697742) (lf 110514207752328) (lf 110514207752328)) (node (lf 1056849) (lf 999906875724660804) (lf 1056849) (lf 1056849)) (lf 3449251))) (node (node (node (lf 1122313) (lf 109964250529850) (lf 1122313) (lf 1122313)) (node (lf 385065) (lf 12013338704) (lf 385065) (lf 385065)) (node (lf 6241869851) (lf 140750642741316) (lf 6241869851) (lf 6241869851)) (lf 141304224719085)) (node (node (lf 1269787) (lf 9371657643955939688476) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 8117459179931387346952) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510338081) (lf 8781388857392947822624) (lf 6510338081) (lf 6510338081)) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 6641611585233067819048) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 8117459182130410602508) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 1153011673150914596) (lf 66527500738601) (lf 66527500738601)) (lf 3195205)) (node (node (lf 6912598055) (lf 1117015866312949856) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 1152999578523009038) (lf 1925259) (lf 1925259)) (node (lf 1859763) (lf 1062958370958999622) (lf 1859763) (lf 1859763)) (lf 702645114081869848))) (node (node (node (lf 1171595) (lf 1135014321366990912) (lf 1171595) (lf 1171595)) (node (lf 33538930286629) (lf 7231763262812585050120) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556701) (lf 140752253354076) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711704186634616894)) (node (node (lf 51129505521691) (lf 900814493943431196) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860061) (lf 1071931485487693832) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474209) (lf 882793494874718240) (lf 141302345474209) (lf 141302345474209)) (lf 3211535)) (node (node (lf 12953329823) (lf 1135017068535447592) (lf 12953329823) (lf 12953329823)) (node (lf 565315) (lf 1152998479011577868) (lf 565315) (lf 565315)) (node (lf 139104127639781) (lf 999907975236206634) (lf 139104127639781) (lf 139104127639781)) (lf 3244369)) (node (node (lf 101166412513444) (lf 1153019920025387016) (lf 101166412513444) (lf 101166412513444)) (node (lf 14966972559) (lf 10335420442) (lf 14966972559) (lf 14966972559)) (node (lf 16980549845) (lf 122052770775120) (lf 16980549845) (lf 16980549845)) (lf 963856091493089308))))))
set_option maxRecDepth 524288 in
private def p22861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d6e10a8d8c8e970c540738e3d0e953d6616b8d8c9eaf0fbc1f28c729eab0f2c0444f5381fa2ffa7a8c2d7186d3d3e16b8b469e9b0fb41f28c6c8dd71a1c3754f4b8f5a1bb27a4c4eb09053d1e2418f459e261df2375c6d50da20b2c1b981550496132c1ed85a680d31edc375806780d200040334f43883e3b227a0c2a306e53cf61c18f3d09393cfe21284230ae53cf621284231e693b1e30b8ec69e771b5436882cb06e53ce613b82e28e0f1c1c3e187149dd711947754f378ea21c6a79ac57307c13b1630b8ec48ae715d42b985e29e67052c3314f319bbe191c6ed4f0d80fe3c32797c36302e53cb61158dde8cc713f43314f2b8d1e132a794c6870b4d3c9e2fa86769e4b18d41714f238712178a790c4eb09093c7e16483728e4b0b5c78783150e4a1f0c3a544d789ae1212787c3cb07923c3a78ec0fd18213c6e68380fd19692b760538adc9e332c740838c108e9b1eb43a64b63845608a45b14f178ea21bea78ac7ad0e313c4e3e287889e23185c21f4f0f85ae082a786c0a51e17015405a4f0988ca1a1c27c84ca9e0f3c1c6d782191ac93c1e11582151b053c160178e549e07185c30984c49e030a742ef854c9dff021437886f30f861f1438386e901ca001c0324efd805e0192386c7ad0e19198e34384ca8caf195c33185e29df709342d54ef986da0dc41564ef784f609e40154ef589ce13d468d4b7189ce2dc2398c79b0e613bce0a584c69de31e0c3c88407078e120a709cef11de6136c2738e129de73bc46fe84d31c053bc626e84f309d237d2266c1dd1c4d132626683d309910f561ea83db098d3bbe064843c9d17184c1ac8e8a8d2b184c34a48b38c52182c34e85970cf921f613a82c3051121e643e88790d6622ca37ec6fd0f861b9a776c29705260582775c4fb09413ba61bf8037080e0e44773c75f0ef93b9601b8ee39caa101c770c6fb0ea21e0a76fc07f1d653af63db86ea8c47020403f8ebc85a30b443114ea380fe0d3c75142dd84de038416e4edd84de0b72765c08100fe3b2a76dc7531db31f4c3e84ed780fe02c276ac46102760392769c2a306f53b460c383789d9f3afc72a4ecd8dfe1d7e3e2875e9d970d441bd829702ad3b261bf8ec1806e3b040424ec781963b16206843e9d870dfc72a8ec187223afe37d87510ecd3af61ad824d054e055a651c76d0f6e1c025cfcb9f0482328a3acc7590eb61f3a75dc071015d1cde3df87368e8b1f4c3a24eb983c2093414981fe9d6f0d6c126431f863e39f275ac1e30a9d3ace1a78eaa9d6305741414eaf8c220b3c31146218c221882756c6110c453aae0f0824c913f0d742d24873913e1adc35a88729d430434627473b86b23a82371c6e30e750a0e13682828d23184c31786909d531adc3f94ea784ea0ca415f860105113a9609d8bf490fb1aac35b887c8e471ec43914ea386f60a541264ea181023a7e13b863b05d13a760708c008f7b1efc3de4e9b8bfa19ca146c27505190b86040827705c13a1613a82bf0511057639a87ba82b30564151815c9d07020403e8e831d093a663e287169d2f2fec0818c4a9d2b18043394e9385ae2192748c6e30eb13a16040807d1d213a0e7418e849d233a0c6004e8f86a60dea3d9cccb16e603ec68e42e1869a0b82372c6e50f661712746c50f0a9d1cd63e587349d1718ec34a473d8dca1cf414747a58fa61e923d7c7b10f5d3a260848bf48bb7176c156428b8c0a0a2a44fc8790d76227a743c0cf05593a165fa810916213a0e7408b1301fe2c82740c10301f63052143c275050d0a2e13a828a84a718bc349425184a20a841294e7f881a10b233cc46b01e119d633c85c90ce9258e474896305ee25a273ec2770c6a0b9a4c1c617018a103421e48cd8c2217dc46645cb84ee0b8229fc611130514ee2e485d908550df629d85cb0a7d037620f8b8e81b3037414b80d886f30df414983789317180c29c4989859a080a3b0c7b70ec1234e163820311a30a841ba46278596189a217c04307350ece1c283b2885318441678626840b10a42e6842e818f09ec0638e368403080414a8204919b0b3c31248cb91962334468844511a5261e168862693070b4431248cf919e262c4c68445130d233e4678989088e2612467c44b08a2260a465c8c9119e111c46548c9889611444644e7b8bee187a73cc07b041139de3e187248dc31b843b84e7586fe147c01983928dbb395437a86dd0ec20e4a1bbc2bf06ed39ce04484851ce31bdc737c7ad0f1939b61bf852500720e4a0f2c56d03ca00a400a819f0a9e14d42d1839d0b0e18e42ff8e6b881e178a0f2c1e703ca1692734c03103ea019236fc6df0e55399e2b683e09ccb00e41bf83930362398e3b287218f361c82730c46d0bc5397e2b685889cbb1f143934e5b80a23966122809a9c7738ec3934e5788e20f8271cc0351c72395603a80869ca700e4728c1ef1c9f013c0324e4d8ace090c10446238bea188a04dc0770135392e164837a9c931f2c3da47698f861da2723c71d0f8a1ba2722c0510135390e03d809b07920822720c6f11c7f1f0c37e40d581aa0ab271ec7c30e0d38ee3e286fe9c7306bc37a871f8f6e1c7a71bc61503c60ab271ac3590c760b92719c401014938c60db81c7005538be309859f1c5b07a42a849978aa615744cb4e2b8aa6142c2954e29830604ba713c50b0a8907060da81c10055) (ReplayFast.packedGroup 6 0xe141d845178712145a1cec38307390e6e1c1839a833f09e40cf443b8c2e10ea221c617088510f630b843c8883185c2204537870614da2dbc5d51e0110be1c1842e8b531eb43cc457d8ebe1ba229bc045084a14dc1ce457387f20f820c9c469032510fe1c183c1073510161ff846509f63bca1f1c3fd08ca13ec26343cb8892018a1e2c7510ddd0d2e323848485cb013c77e42e381a613ac0bb41d3809e3de2033c06703a631220edc28f0b8a392439f41d387ca16e46d7401583b600540e9427d8bfa19da104c40f08ed064e23385e2828300dc36e406780ce3d340338c6107ca0f9c2dc8dec824b04940838f5c824b2cd40808c94810f0a3c3ad874280cf021c03380a90156049433a8ddf07ca0b947b5834b1eb6050411e8905030e26aa0a0c3e506960f2c1e3826906ca2dbc5778089005e013c37d86f30ea21f143c886e9090a121c2298060824b019c05580a90296058c04384a7012e0f8c34c84fd024a3dac17183ef03261a1c3318f5b07b611c4237823d1ef6172c10481870316235448388bb11f602f41a2860b0281082636a8f270dad064e1f783cb079237ec7058b6d15da08ac3238089005e1be4379879b0f8a1eac395874f0dd215f428c8e4f03d6097c13481ef062e357413e83cb0792363c11e82090326074a171c14b1ed60f8c1e58f2d19222d7479886870cc6022423882e30df235ec65a82610f361cac787412580ce13f4054814b07c60f942dc84051e0e324433183db08e208f46c18f7b0b96269465e4067810e019c6ef83e51e320d8c7ad82e50696042c1bc8675135604940488928869719143238e0c85cb37e42db8dfc824b0de411e812f11f9019e043812507ca26641728687087e134409283e51eb6021c1e3834b014e0f142d4857302620544340806702e61c94242468199c63ddc64a45738b520f942b98680878b1a1c1f28f5b07960f1c37583c506c6019c09881510c8e05cc66287171eb2039c370c7c50e1115ce1f280670ae62a52033c3e515ca1c9c069825f02ee019c7a587188d0301fc1f183c7145e3444242878f0f361d3c18a82d519c60b5c64a847101ee3d7c26745a987ca0f2c1e483c704d209841b18d1115561214027878f0f1a1e6c3d6872b0dda0194002820919c50f161f28f5b0dd60d8c1e2823f0d010f161f2807f07c60f1405285a70b52011c1ed8541099e10c438d86470dc22baa38dcae50dc3034c0bb83a70dc21c6a340c3e507960f24393864715d61a046c6472787ca0f2c1e48d8715ca1a0602780d302ee1c5c38c87c50f5a1c9c3768f66869704941f28f5b010e02d41a58151014604ac11e88f704be238403888fe869710fc268812507ca0b947ad868707de021c1f18f0d049608f41a5868106c604bc48286cd11f91a061e583c71a2239cc59a434b847a1a6425386eb06c604bc46a890711fa182c1a586810d9e0dcc3e88903055e0b1c3e985e511c21ee42b0861c8dd7345c3238d10887f0b94343808707c61bac21f81530146169c2d483db0aea18547b984c4945b28b4082810b192928b668880fd197d10fe1f1808705ca1bac34384cb09920f6c236846f0c2e3dec33b85f50dae0dcc14b843e93333d8c6094789858e0dca172c2e5024915ce1e384eb0ae51d2e0bb87259d321e22172c3ef07ca382c2da8e06824b021c1f183c719221a1c7838b631a0e3cc46ed83630216049456e82e305ca132c2688573890a1e2406987c50e2e05da172c13102a23782171c3e307b611c42d38cb5047e1c946bd41259a0e042c78383c716ba3d5437d87510f223c82043c2e507c6119409280ab01520f2c7998c9107ca0fbc5768b6d005e08a404386f30f8a1ba4727825f07de0f8c2328f3307ca298427d814b09961a14345807f0ae6045417180f28ae70f8c2328f3307ca0fbc0558aed01522db401783cb010e1be43cd872b1eda331a092c12505cb377c1f28f56824b049423283e309f2329c3438f090dd633c4262813102a2028c32186610caa0b9463383e51eb637c42b98bff06c63d443a545738c2e28b44cc85730122103424f4c679e0e319c78d8f1d0b7232f2633cde116c716e4633412596c60f940928f5798ea16dc6384f199a2e16dc68c4125994e11941f184f90d0e3c24262815102a604926f8c61701f2127c20685731ea628b2092cec5024a127a4cccc9519c60b5c3a5826113312d8e6538f1916c6377c11e84f907c6377c784815102621bac321865505ca37842dc8405197a360c4d2c2d7134937866838cb51af60d8c7bb4ddf9bc2377c2df8df29bc316dc2dc8de299e31a1c78480a30b4d329e7ab8c919922377c1f48df0992316b42dc8de087330e0c1cc4b2b99222ccc59580ff16a5324664880fb0212329a648ccf1020632427c4c6e91f0f1f143794f85870e0f827c1c36718a93e061c1804507353dfe0178f649c6b09dc71a47db8f1a1eb43b141418d021f6c0a04f7d8c721a5277fc02f1dfd3dee344824b0b4d0b9613b835705c93de606980629ee73dcc33b4f7785ae1d2a7bac5d70aea153c2d54f738b9a10fa7b8c4f109093dbe13b82e49edb3c3c6c74f6b963e04346354f5b84563d6a7b4c40d0bc53d9e104800500c53d960fb8e4e8f6b1ed42e2474b87960f1c3a54f63821631aa7b0ccc905ae36423edc7db0e271e743894923889e248a7afc0b9016e10fa7aec0fd1659)) (q (ReplayFast.packedGroup 6 0xfb421987948fb70e443ed84829f6b15941064fb3809e0e8a7d8c4e7083e101c7738390810b00dc0424faf88e203ca318c6310c660f821a4c3490cf9090e121820a82830dfc0a04fad8c5a3b727d5c5ef08fe19327d4c6290cf90d061a083689f4f180443e4fa58ada162a7d1c62f0d29135e22e84d69f4311947cfc3fd07c110fe022843e9ebf04247af8f7a9f3b0d7c3234e798c86162a0cbc19703be39e2780c56d0b0d1ce62b68f0107c11c8e39187389f370f6c2c44f9988d6127a7cbc4f913313e567708f7a9f2704240424f8b805e3e2a7c8c3e509ea3e3e0e98f77080d26661fe8998930f261c3734e578b1e16243188e569f1b0f6c2c34f8b9caa3e167c38f850efa101a2b8c5710ade10947c4c4230bc53e1602786f10dea1da475e8063089a0e8a7c0c7050f053dee27784069eef0f143c14f7589de3bc221fc535087d3dce3ad80f69edb06540d74f678e4a1dfa7afcee101091cb67a284888a2338fc39643b5870a1444287802b076a0ecc1fb86dc82bf11c40af4f5d80661f427adc56d0b4d3d661c987650ece1c841e281af1eaf00240324f55878210ba723ce47035d3c760188f1c9ea300e47a64e639cc606ba7a6c41f1e4e1f6c1c84f4b88de11b47954f4980a20fc404c4f198dca3c627a1c7051e0d39662b28e789c8703d472180f087eb0fd472c4f33856a1822798c40d08553cb623a84731e5714b429885e29e5311141d14f27883e3d223cbc1e70a26067a3cac0fb08c204d425b87950f2e1b8439280e5000e0e8a792ce7b0115054e0a9815505593c862098f1081af136406b4f1d83a622ce027863d87da10cc459414f829e0f8407a863d1e713c6e21a84169e331f1c3254f0f837a00aa786c1350a87118407243ef87de150a3ccc3810f31006e00d81d69dab0e1476a4f099e2a1c0a783c3f3026e02621abc3571e713c061c48dae9c8301441f8813301f6026472080849de715b447bc08111ed390e1ab875a85b739ec04242d98482065472141db85b20b6c0ed4eef846a010404a4ed58ada15ca764c2251ca90b162fd82c49ce739cc37d4799883e1e62760c3f30276027275ac4ff09413a6601b82250a423a3672a8e7b9d7e0e4a739c6ff1f0e395272bc56f0bc5393e2c583e10c86116c2434e4d874a08fc2a085a49c9310cc1d147d38ace06543e94e458c3213744f54e338a320e4a716c38307c1341e1f98d06858b0b1431041d5804a0752713c5351f01382e11281ef1a2f345c1724e07858a0a226fdc3a519461bea6fcc22503de37c67828f891df937b60048e389bc305140524ddf8afe0f823d3c4730bc514ae3d387410a5536be2c38d8d8cd619640c98f850bc5360e1aa875a9af7345c7bf4d5d844a394c68bcf891e09341e09d809899e3197c2f14cc78cca161a662c3b90a6a1bca65ecc910dfe3e1c0444cb58c86161a653c6f101150e9e22483a6992b011429a839c86b30d6431d864696db2db41c94c9184821bea633c6bd0ce52db628c85888afb07dc032857d0721035e22e848281ab035c06a40cf8872033a269c45d09a52d8e78b808495db14841c941a5834a0e4a575c4b70b521dba56ec5310b1a17fc1ce4aab8bfe19ca530c7690dcd269636f8e7893331a1c26249879c7e0262483c1951cf1134e269848291ef0ff472b48d580ae00aa464c519035d22ee2be839291671b9c3b483a28e8f1d1c3d347d3848e39e23e8c41f07211f2e0cc802a8cc711c433147c98d0e1b523e2c4190905150e2a183a48f8700bc04247bf806e0e423dbc4330f391ed61fc83b08f630fec02c80a48f5b3954000809a8f5718ec1ac8f38848b091437d47a382761dcc3d0c00701311e7602883a283cb0f4c0f2479b8ba23dd23ccc0751d811e4e03a8f428f1b01d4764478588023dea3bcc3fd1e51198e1fe86628eef1004799477587fa3caa3b9c0791da9133630684cc8edb181c216420788ae232203dc07b040d083603d820c8cff183471345458c1a15121c8c37f0721083e03d820e841701ec105461d80f639321cac37f07290e3e1bf838e87270dfc1c946098c121872305c60b0cfd19f6305867c81d701e407540e380f2038a074c07901d1039e03c80e687430e041d043a787020e9a1d2c3810749039603c80e4813b01dc04e428184da0a0204cc07701310e8e1c083a2810b01d4042408980ea0222045c07501151d6e13b8f248ea30ff4784428f8f7e0a3a382c7510e091c663e287188e3b1f1438e470f8f3a1c3a3a7c7b10f451d1e3e587b48e871f2c3e447418f961e8239fc7cb0e8d1cae3cd874e8e4f1eb43c247258f6e1db236dc7c30db500363e1800c8e371f0c3c943cf8eee0f3a38cc775079d1c263bc83ce8db71dcc1e7428f8e820a3a006c6db00191bee1f880771c891bce01f839a85a3184416846ef869222ca375c6151d691b762098eee84a7184c1294697859e1882349c6151d1919e604086788d0318444c346778c2239ea313c6110c4d03ce04080f281df020407740f5810203d207bc08101ed0ede1c283b6875f0e141d7467580fe38ca052c07f01490ba613b82e885cf09dc17346478c261a5a312c6130d2503c604080f0882f0e1c20b409580fa025230fc6110c491756308861e817709ec05d428984ea0a222a7c6150a9d171630a8e2c8aa318542a8454b8c2a152a2a6c6150a990ed61c283b48763) (q (ReplayFast.packedGroup 6 0xda4130816302ce0cde4228623102509761708877025601fc19b8ead052a0a4c167824d04ba208219bc12b07be01f42c38e7f04750b8609583df00fa0b8445486cb059618842fc83370b0e08f219bc897115a0f74040831b0656218c40284a308fe3a0c600817f01c2204a170c33710aa098c095808100fe0b84196831b065622b443188050c56182c0c78ecb1d46204c42280e10d562e7a305c805115a17ac15a889d0d5a11f43268edb0f990b8609582e0866f04ac162832511520b8681b837884c704ac175826310ee0de476882e1031e062c4028863113a1fac17b8855058a0cda131c2eb04c62154812832f84d22082131c2ed2051097612e884482571a64095826310c60adc18ec73b115e21a4456862900fa08f411d82eb06360c740d0887710aa0d0c15885f105021ccc3718ed90f9e3ea42d6864a856f20dc15b883700fe099c43b8eb30c15098e1318877025601f403f832f047a0dbc058432f84c621dc41b832f0c17096c422432f9dbe0ade132882084c70adc41b832f04c6208219bc45711510cbe03e807f1d76222215bc12b00fa08f409582b7066e0cbc3ab873705aa182a3dec5e50ac21822305c07d0f7a08ea19bc2eb05e60bb445688550d7e1af47d3889d206222a2197c33f05aa01f4010801100fe08f411d860b066e0cbc0eb8261108a0d74755460b80fa1a6411e83310c1621540b182b106d11ef60d0873f06621af442a88a9056240ba39fc1a1115a0cdc1978855056217c4140433786c20cdc13481bf1041182e03e8ed6856f01f403f82b701610d262f88282856f1a6445783490fba3a443ea873f06c20adc4028189113a1b54199860a856f058c19f82f1056d04ae34c83df0102161c2c486671cfa199443187bd11521b2c35e86c910ee22bc44e833f0256058c305880505e20d243ea87dd0e7e3a4415bcfad06d2038415b881302f61faa1a4c62d067e01fc1a4867d108a1644128460b82c6020473e88630c5a0cfc0c181790fd6204c15b84ad0c161f74748836904d20bb48158821037e21523dec08107be161c3338e7d10c619942c48699206a21dc09587bd100a06240c190328f7b04ac0b1833f05720bc41b487570ea61cdc3de874516563b742e182830c1221542b0902510412cae0708813030205ec819412b810201f4095880505e22caa81ac3df0b0e01f403f86cd206a02c281bc18f206b062c819c89d2063115c3f5475985721794179862b06d21d64325502f8bd60a02816c2bf050f180414346cb8d960b2c756502b85da215430082ed051a2152814c30510c621a445645978bea17521a4c5970d4e18b41a44edb8e6e0a0a1aac3550b4d39fe0108011058a10a40eb4e7780fa0084008823d03b121a604083231cf9213e76d83408417082c42d480b8276202a105c84f060a21a2074ce771c7a082c03d83cd001603a2303c6071cfd409e28c82da84430fc41104ea99d52201a812c07d037e08e2030cebd00c1408e338858a997b085c65e4fe7870a0e1c7f350218d7a3ab21f7cca307dd407e1958378a03b042404445678246159a80dc119012918760ca861c9d9300d4764466f8cde178a77fc0751dfd406602c802a8acf010411880948487159c121501780a20fba068c0d102ed3d167a28484a02b015c1d950138a1e152a0a1c2d7020a03a205bc0b7028603c2808c10b1e5d403e0fd819903a14036120809aa01714cc29785e2a013100402c8547076539360c48eee8f3b0fc43ce470d8a6614bc0c94709842e39521e7c2351cbd08860288e3f0ed2393404d407980f2159411082d7079e1c2438686df01d2002c7da4f438f6e01447a1877081cb117c07f80e48697042c26c845d0695401e01983909f9713cc203479d8ed238fc028879d013210c47e54197832e19fa802c04f0749400e0f78064a003064c24e4b639ffa31ca3c8c48516c61e427ffc6670b1d3f1e7e380889ffb16f46444ffb8b7232327ccc1191f313fe63d186f09fef01bc0c180d89feb247449282ed12293fce021839c9fe33c547f7c781080d3fb671f809b048230fa2b9c3850ae53fae07d80849fd301641fd83b09fcf0314788435781ea0d5c0784fe587ca13d42034fe3804a075a7f0c4e3080d3f7e01f839c93c70fc43ce49ab87d6101a034c0690de9269e0918094934710f41034307860e0c3417d89ae933b26744cf88f905da23f24cfc99d05e20bdc4cf497b93c625f42ab897a930f01244c3806493430f9c26d8406933b23ec4ce83031345030e06189ab13420bb44d340c38186268c17c899e81870bcc182899c81830f5c1ee80c3018200aa7eec03300c53f6e01b8e549fb30fac04d47a39c7a38fc1f987a29faf1c7c3854fd583e207bc54d42db806e0b6a7e9c0c900553f462a383b68b57185430985aa8cc3198430184a4813b0fac04e4f338bd63cca7e7c6e30f9d278e2b0855913c53b0e01b8ec29d9b0f6c1e989e98c2a184c2d149e78062279602480648afb00cc2be49e19d9a1bea465ce3f0df5081e465820713c2113422489e893c3279c22989ea840f1154103844f13c925e64bc855d0ac227824bcc97d0ab625e27e6c77d1ef53f2e09884c69f931e840724fc79ce2120a7e2c45d07ce1c627e1c45f01fe3c9a7e0c6f51f0e1d843be8391080e106426884a49f7f01441d24fbd89ce101a7ddc0371f253ee608a86789f6f) (ReplayFast.packedGroup 6 0xdfe1f384db1dc90d2e08a8fcc85c70d9c0bb4243844a085c6a0422b8a820e82003c007015208aa118c4fb08ca1dd2115c22b163d052e16b8242814b0ffc0a580a48457001c0548b24841f0fa47d841d39ece098a0bac52104263d0a0b8c14b0ea1053e0a28fb881a707840ff4067869e0dd2003d02d206e40c40038c1280330d9468c400780322a546388525184e034c06c817118920d8c636800700ce31aa003c0d902e23124636836301a600cc1bf80070dd21b9c376875f1e2a0e4420c814f17fe11ac08c8f990946134428386bf0d9a30dc0ba87e3118e159425984af0db5053e09a822a800f3124636836301a600cc7bc81d3008e001c5ff846b023231841fd8385071601fc82086dd029e03c2003c0fd000d05c6069838b0ace0814118407981fa3b7c383874680cf13641a5810b0e95001e09a806302e2001c38b86e11e1900666098c71152a019c29280d9184e034c1c58019040a01e43b18f15046231241b18f63041d08c61188c6b083e30dc10c88c2841f0b8c635401980820ffc019807f08ca006420c83910eca1d9c36f83c503a63de4004804717fe31840a883851fa202941f082d5047e083c61b401988ca0ffc5ff815102323f4404a84a300320c740524067952a019c638422b81fa05c2033c5250456019c613422b80f21d8c7378fc318d501e67ae8c6a80cf034c1ff807f08ca159c624836301fa019c1c283e100f21bb478a817102ee04c426887b10996166c0cbc5ad18e501e603f846507fe0e141f08567189203f41b1822b01a600cc7bc800900f21d943b186df1e2a05c40bb813109a21ec4265823f0b3639642d68d8e80f30e4c61b800901fa0d8c11582d71f6a1ca43a685790629019e01980670ece0f140e98c6080cf019c019837f1cea0e441c985230a36318402781d30dd21b9c72e87691f660e94307840b186e3124115856500f20b5c7da8463048609c40cb4525806639b4292822703de1d9c2d083c51ead41061e183b09f1f13d401983e51f1d40fe2a483b6a07b03f476fc2d71dbd40ee019903987ca3ec281bc5b9201d40d60cd8516a0671a34320452b804a0762029c3a100a6142e285852b0a8940c605a902d814e40b458f4003800638f4072502f84ea09e40eb502d814e2c92815c0391f613b9e7738d82964b16e4592502983fa07ec1564fdd88663f723a3c1351fdd065e3a38196a04b16cc2de8e20a01f16f46435005804a07427f7c0fd1e5d05560aa8fe184961ec27d3c3fb1f4d19e622f80ff090501e6624806700f1006600c8119013e19e20b9c36709ca05ca7eec13508c212da03cc0fd00f13f4608c8fcd88d603ca744c07f00aa00f477b4e819d023a246004f0f839e3c3a0eac01303a939c6738808a9f7f117c08184849f5b0f6c2c54fa78c2a185c02c83b6982b05140794c0d982a04346064ebf81163afc1c84f8b89aa13b457d4d2b89aa13b46954f43832a168279ac615076d035e08480d69e47161c1ed849c915322a43e74edf88c204d40734edb84f609dc07a4ed7883e3b0a765c6710b1d1e9e23a87a69d770f9c7d84eb987b61632759c60105113a8e1e183b29d2317242eb853c841f158c1074e838c2e032c1564e7f8ce204847754e778bfa14f2731c3930ba73b9c3e845a1807216821dac5d307691e561f6879485b3084c16c47ad87d61eb23acc6af0eb1267e1f88f42860f0c1c4cf4e5b87ca3dea0aec2b502b9050e22f81429c9319dc73f47bd8d561ef23dbc3f10f6d360e01c8aec819f00c4576405b80b6033a128c55304a132ae01e900e978b0fc47df466387f23f422aac1470cc513362aa84cc973f0ffc0aa835d01492cae194902c915f010c1cc46dd8c2e1b7234bc5f70d2d22b6235857291533b9c1c9489f89ea26aa44ec671106d225e44f85a2911300dc43bc3eb1f6121a602180948de70ee4379426d84e209b401a81aa90c711a47954855809e3f72422c3e5200920de235811b094520860a38471022603c2409c4df08660fb425b43ef80a20fc41f78e5a900b1df43f5c3eb1f791f761fb83e087970fac7e643a387960e8a3ebc41f09a51f461f384d5080d1f3e1f38fe08f9b117424247cb82121e4a3abc3e10eab0e1c791473f846a1632397c5f90ba906be00481ae8e3f1c7c397448b8706108c2458f348e770f947c54737870211741f686da8dc73af43bf8fbc8c9b013c131462389060f9c7378fee8c1700fc1dc83988bcf1d743b38e3f078a026c12f80648b43398c1c9455f83de084c024803105b201921efc75f0fa10da61f58f7a866f10643df42d98dce38fc3748e5d05b10cbe206843a863b0c8c6c142e187ee0ff42a5415da05e057479942b7870a01743e5426387da392212ec59b0b420f82128c1df0b2a19fa11ec5e70abe0aec304423b81960582095c2b700fe0b8443b825d115204ac45686af065e0c74431833f04c22114128859104761f5c7d488af06ba093413481e1104108ee13182e110ee0974454812b115a1abc03e832f047a08ec18e87370e7d0cbe09583df0b0d04ae170887700fe0cbc09582611d722112095c12b05c221dc12e88a9065e21a4431833f0572098c040807f034206fc42a902f0e6a1d5430582330d6e2f14655836904c2058c09983368c17098c12e88a905c221dc15c81a1065e06fc42a902f0e6a1d544348863067e39dc19988050d6e)))) (q (q (ReplayFast.packedGroup 6 0xb5c65945dd937e0bb44e745d78bba175c23b474d8596187a28ac029033e17742eb85150e9926562ac8994993304dc0998cce932715842ab855b13250eb636e802b075a033422049bb98aa334c16b8d9e834f069c61649878276261a4dac10505ae239a33ac3eb1fa1193e3c68f870c9e19d24d9cf491f023a8233ac77d1d4119462b683fd1c59193e19186f08b87092c33a40cf93ca1ba43af80ce850f0b0414343138c9e170c328430f99da0b5c64c430d84ea0b0415642fd8d7a1a4217dc2fb05ea0c3c186891e85f70bec487831313650bee17e82fb1231252e4dd89b50962252a4d7c30f05fa26ba414c18f06e5206e2f58eb11e65206640c826504b6206a40cc81904be20a2831c2ef06120c044d9506180a2410e3e78f811e0d40c602c80a5016939460188e509e4f00fc1dc805700e52ad655a8f2183de39de0fb8c2c956b2b440f88ab48d371a9434d409f8102027a695c045208522b61c18e76832f16e40cb47bd810222b23acc4ef1a550cfe19f87588c3b084c30e419b8a5e066a118c045206105360a6823085770aec3de426f81923c820edc26f03b518de31b83e080c307bc0178ec91c721bd400480608f0f13ac7e34003826613ac20f845f1e4e1f6c00187868e4704ec23084db0e451f0e0178e590f85417e3d584c886471da4191505d895631326fdc0510d0e0ff42d385a3047e15046fd500399462f127b3c3eb1ecd074e1f6804f09b6074a402cf8710092af610b8abc8adf00c4801419b8336151c2b749e783de279a82dc2171dad06960198ebd0ec206944f24e478062391c4f24897912e093282cc5a3112e3df282bc2111d85090e11682429e1b3c3458d46a38d6e1a8a4e9c6a10d4e1a744e949f586b60952351c6b313e91a6e34d86a3139d178614f85e108793d0e01b8f430115144612085112019074e0e984069ecf136c2038f670f6d3ad63328eb49f8316247e085868fbb11c404083850fb9415611b89a681cb3fbc38b87150dc238fc0724fb9828e3ee279fc15109951f2627e87c895d701f44578f3f182d267611b85138cce3e920f3c1e70a26153a48dc1331e911c8e1f9843315d6278a0fcc2810e4607e2183c99d060e246c48782ef1221246e18082f51235245648a82f5061a24722b7c56f0a2d3b1e79586f2933311944cc8ec70ea1305e1c18fa0897f305c63c81091645006e01e801b00e512ee25f84bb07c1414e3328fa485c713c417150518826032405d504f842e4072826ca1f1485412e02c83fb0765411e0f79046a0930a74148820304f1411e02482d913c905d60f8817484f309e413a8041046a074280cc07f04f209ec1c29018a08b15b47d0411384ee09ec0895043853a0a44101903184f209d429a81d6a05b10ac7f94ef189ce3bc27eec27704f60514089c11301dd3f063338238946f089410b8a369f6b01fc7da47ad8efa1dec7c38e3f0f593c2e7858674947b00dc16d8e5501f23f0250fc5bd143d1446288826a941301c44364a05940a085c1148a3c940b0a7414d8291053e281410a8a08878f0f1c3ed4a19842e286276dc3e500a2324437f87011c7e1d7c392877b07222316794840682d33f74648409f84ee09ec0778edb013e0f5c77b416582d205b40b2892482d323140b488bc9f9b010c11a8fcc9ff701f47fd502780fa0e0c0218ef6940f0a7414d8291053e281a7e8cfd10ef60da27fdc03b11a93f7671f889f8ef6227a7e8ce3f1c7a03927e6c27904ea14d40ec4fc38ef63ef27ddc44d080d235613c827b070a23527dbc77b13553ed602a8a22925324a417c891a9f1708dc04a4f85812204ba7bcc61f040d3dc616b8d6e8437086c4834f439e861bd2244c64309113c8e28c8f2290c7119c4314f63832a338a7abcc750c863dc26b1c5191ed9288e1c1803f1ded08be511822f043e34da511cd43043a358a503ca2514460ab2502ca07140a0ab273bc38907b2162c73b85889e871d841ca4f0d883e2c823abc4df1f6d160e32c866b0b061d5a74bc4930b19300674b8101021a3002770c0370ebe3afa76fc90707921d92337c46509f219ba463c8c71cb533ce07b80f102263ce2337c66508c5197632e866e8bb717442ed47a199e63122106c3051209039e30184270bba14f2071c0e301ce002c1e6820c82bf057c07a40e582661e840724ebf872614642c74ea187ca101a746c109189539d620f8c6a9ce304343c94d8f8b1e3eb46c784a095e33e2c57884e115e933ce62a84f709c233ca26bc037021a39c432284d69cdb13dc7724e5987ca3e12394c0370e51363e07c9026994f19c42c64c73843a338a592c21d1b0d20de1a985a6864711144f1411b823603d41918836918f3b847dd45958df616545e248c381ea02e42f147e386fe34923e6cec308a63b923b2c4f51dc91d3623b83e0829f37f40a78cc88c0b181443e474b9d4231e23a3c10d18fd1ca672a83eb00a21bc47728ec30ed23ca2383c5191d191bb61d482068db7184430986d68c1f1da43db459b8f4e03da2b2c7010e4a1eda292c75b0f561b52291ced715c9147e0868b888a37107c6c340e985ae04040748ca6896703ec09a8172895f107c57a4463806e1274250841901f23afa1d1c04f074501a60f780691d91102e26f8fdc800f001c205822d0282102c28f903718dd102e81b8c7087d313643e643a58b663fea0b8c1711605) (ReplayFast.packedGroup 6 0x14d401e83c284a714d428c8253007a280c4fb425384a618bc30981cf007a071c0208017002214bc29a857f0b0a17f428c900b07ee097415086b908e6103c1ac8f7d1fa6064c74582930ce63ab419a8041024e06240c1820686b3199c33286c1025a38d41838c4505860b6c58c42a18ae60efa12ec62f0c26010400985b70d223e7432383590cce1994360859b054204b41618307099236a412e8b5487ef184c58883f707c1097633286670c5e184c02080131f3a0d642cd82c305b5094e01e80410a6a146417e82530c5e184c0e781c70a5e15fc2c285fd04ba402a129c62f007a010429785350afe17f428c82530d1e1a1c31282fd943e282c5218a1913f1094e2bf803d038e0104007852f0bfa16742db897b05fa094c5cf80ae8b6f1af4756829304a516763098017002216dc1708b1107c10bf634586c10cca199c2bf8017002212ec3178c4f0a4a073c02080130b0a0c1c096812f08e2051c679425d8c5e184c02080130342097417e86911f3a191c1ac86990cce1994360859b054204b4161897b1d19097601e8041002e00440d085c30d32199c33286890d821af412e859d0eb60f84239812d058624bc1838913194a057212ec1a112f6392c12e8473025a38d41618e8d925e0c1c0ae89129c97169420080ae8b8718bc007862506be170c0574a1b8022003c1fc83b108223b52312cfa3002e0044309862516223e7a501c05f2092280c50d8a19943239ea35cc6170c661ae21cdd089073515364be897508a225da150c2a10d121532606c12b0ab6223a5a9c18b1e3d2cce6068b128a9f2ccc746854f16a52cce6068b32862711c41ff8f3e85030c4c7e7828084fb161413e433181460932143c331050d06a62ad81a902b90c9615f832506e50d261598348817b038405e4c25872200e46048c2517ee246c5c243458316392a05ec0bd068907a62d181e90b4d2d3629a85888a9f042c58c41e783ce153c1c4802a968b15b42d14243848234da10cc21904862d341098b44a11b0be447c421984860862845c56d080227a43aa819303653ae61128ed6876b182c21184250de6015c1dc803f07a60f7423483af11aa0ed42f149f186de1f224f7cf870efa26824a0c4191281116630c8458875f185c30a83ae90c7218c75c4061844a01824e8c9ef13e21abc4e850899e961942843c46509f2266424e5085832a09a42d0508387b208dc840c65b0b15264e32d8233132541fe329865f0ea9196e32d866d0ea93d661b184ef12493b760198f5896db179c5b643f583de00c41fa471385420a4c1014707806e19c4811858704221c1a33fc5211ed916660ef85990cfd0d161a28edd027e1c4c3a44f8187d602647c083689f2300c47c8462389aa1174311507d9cde1e043e8507b878640222f3c04907d600cc2f34fd98c560b724a1c53b1fe524ee3ae87610f3a1dfc2688ea0926f178c05c859a8d73104480546a9842e302a352c3ef19cd15262a489430d5224da2a4c6a50d7224ea0d2c049034a1c047ec43b380ba15241d944918802124283cc5b30a16211283bc40f08553cf628c8cc687eb01244f286fd07e9125e2738ee28923125c248849b1e79033e0fa80ce8917109424547bf883e1efc3b38f1720eb00dc3848c0aa0e70f0c7f450718ada140c3bc8508a0df0b2c3104fd386a63df2703c5fb1c0d03360668fd28ae33bbc29a8c950ae2126c39f49418a322502213c495084d41b65058ffb149940fe20c878693af274c35189d69d4701641fd8ea29d9f00f4817481b856a206a740c031147e411c5084e3b9c763f6250eca1f1439371672e89069a7b28441208a3e89e313b42788cf899630e5c1024ca5925e15844754941806e3b3c1ca48019282200449b49418d6a1ac44a04c978c821d52649c2a103fd30061a7837a932b265411282171a792d261a9869496870d4c362837a844f3a041138b20962318e47304227962603fc5884219844e086259dc00701610fde1fb83be8433086459d49f387ba0f5c0154997844a0dfa3d9c7b3132e2cbc0848c96932f1ecc07f8103166d26565a182131691264e1ec858c85bb0d1416e47f98fee1fe4015493f87ba127a49ac4db1de9087e49a821f19f603f465849359b4e329407f8cee843f042c0828c9281d3087c07447fb8ff6201a46dc05d07f240fa400c6ab12691fee3fd845110010b0e60088db163104960928c4881b70b0c0c580da927332cc6d4810116b524d64a086b5127123c64788cf5195203fc6d848f191e2325c0828d1c9267325c6738b3719ea0b5c10f88fa91e3042c07e8cca91bf0adc2a644c9899215842ab88f0899323cc2ac893e82af0d440ab415f899212ac626415782be055a46cc5190ab6236246dcc011622041459047478e8e2ca20afc15f01dd2366412855d115512c64c98997132a27ca256c34d1e7112ae46c84ab126612c449d44ab895a12ac49a48d991b6236425488de8b5b16e42d68dc493eb078405189f49dcf3b9c4d0506b8aea0f82834c0351dc5419e01c8876a0cb13bc7e8c109078d39ee0198e7b1e093cce2ea86770bea161a733c3eb0eba1d8471f87690efe1cb67a489e30956101a143c1bf050d0f1e20f83c71f61116621984dd08b109560f08254836701fc2008e66835b13bc3968f7a800b06cc00281ac9cef3ac473b8ab89d6307c40f78af2939f38ec03d49bf9aea)) (q (ReplayFast.packedGroup 6 0x3e1c1e54245895e08442bf8fdb0de238fc01b816d0b2a39047a4824502620c844108cd48b2b12bc108857f1fb63e1c3be816d07b22f7c72d88f90e0e2f9a190c3d70641154671f87690b29142e2ab85591049078e0f1855082db142c0318c75143e315410883d907120e0c01183d1012e160c0b68a351a0a00dc7ed86f50ec20e4c28c88f91b5e39c4691416d98ea160c031814f18aa08441c2810701123e1c3be837906c602d42de859d014620340b68ea11bdd05b60b6886d00de1f922cec3630b3918562de8dd68b3b210412f8a091039160e0a78b288a17053c03180b0829f053c63a44af80c630721d3c8230ac222aa18fc615054a0aa43098efa829f16f41c18dd70b66053c2dc8063143e0f641eb838900460f441c2831f1a1e37cc841850b18aa0de4257822306c6193c6c28daf0b0602440ca851910fe1fd41888e64863f16e42d9831f0a160e9c712450b8b66053c2de8063143e0e0c1c2908318aa0de4697836310da0efc6168071046a2074132882e863f0f94031831f0b3a142c327902b1a45193e0318a1f0b66053c841837918aa16f41b180910fea042c70c450b87ca16e42d9806307b20f44285459d863e0f942d9814f0b72018c50f83d907a212bc285cd33000e389470d8bf31ef608843bd44af80c60f64841858918aa0de428c8223105e0d8c8428cec863f16cc2de8e2303420e9c18f88ac874f16e403183d907a234cc0038bf30442227a18fc0390b66053c50f83d90712008c1e88daf0a320e4c3b0877f07a2008c1eb85831d42134404884a0829f0f641e887dc80c7053c03180a917be16f45f8406380c62dbc2de8b7e829f0e0c1c2814f074e02b41df850b063e080425781f1103d142e2de85b51c1912be2de8d5e863f08d47778831022204740c38c5510da0bbc184830110be224c18f8852874f053c03185bd16dd053e0318b7f0afe382405683a7029e2c04619803307b208d45b6414f815a38240a785b91605053e25783a70afe38240a783d907a200cc28589e50dce16e41108e248a1700cc2f38391072617cc02883eb03da16e428588451b421dc4382900c874f19041d3857f007202b40a78b05208e368a1d3c57f015a0f641e882210dce394c550414f8b2216cc34840638c82018c2bf814f04b700dc1c88ec30eba096c465414f8afe018c3208c75029e03e41eb84190b6e3d9c24f84fb1909053e327808480c70e1463480630afe0f641d380ab000e15dc2ce8d5f147628e455d814f04224204150459d8afe0e9c055800700c6020c1ec8d5d044a28044ff81410a3216242c3865b04710e9e031857f07b20e2401183d117be284c50a8bb9044a23e40a085190b0e36bc32d859c80c715fc1ec838900460f4403183a7142628545df821711f2050428c8daf132616762ce8c54874f0e9c2de84af870a37ba1d3c57f000e15dc05581a1095e0e9c2d98b04895f287c2bf80ab07ae008c1e8891514022b2410b81411d86146439c84ae922b15dc0d083a78b7a053c10b8d9e829f16f47ed81411d86345c37885f303da1da483c4063834215fc01b8027070a378c5338a6317be36440558007042e1c2457785771d8639ec68b86f90de21bd402785190be607dc0f686df0ed23af43b0899300c631540a7850b074d053e0a58f5d029d23e600385b917e520861ec83d104411f764f48a728d730e141c183ba8d2338242d88e0e8d17221c22284530c8f22147f387e68c830e14634462588a611544c6461194e219722e1c383040916de20f8c7e8b3b39c45f3457f8706317a1ffc7f510ba0bfc43f41c987fe01fc237906a837306e40e4802a8a9f0a5c76943f792520bb4182891e841b23e410688fc86b302042358ed48643009c078832101ed0d5e341864085fb094c1ab409987da014409b80991e123cba170c5bf16fd09760198e6284a709ec05c900a83a70a541448caa839f10f43ee8f10838f2454480402d84ba074c0e38041002e0044007852f0afe00b40e7825305fa0d64148829d1d5a25ec170869307c212e41d843598082071c0e9802d039e094c17e857f0b3a0fda17ec66709fa1b242a74253838e073c1ac802d03a600f402080130a6a146412986670ca61b242a782fd201616dc0c48ca48b6f03e416184731c85153e0978ca507f72ccc2a7810702162c821fbcf3312f5094e0e985010059083e0f486930b45073e0e980410a6a31e45918c5b20b630f2016c1cf18de073c0e98041005a004c29a8519143e0fdc1298c7907f62d6c1078b7c87f731e462d82db097e040c3a5882118050fde63c8c5b0726174c64043598c2a18444bd425384a615fc2ce833587fa168a0e7c1d3039e14d42bf8585040a0cd479986cb0cce16f462483591cea315a1acc9ad137a0c044e343358a6a074c10281c712f6150430a8359066a0fdc1fd459d8c2a005c008852f0afe0b841f086310a9b11b480543fb840a31642a684e70ac2277a1fbc03d143e074c01680110a320e4c3ae87610ed21dfc20f8a970b5e21144d08c7d18c631dc50d8ed508de402a1acc20506b2315a19ac33512e90d662a68e75066b15844ed41d383a600f402080ae83a7199433b825d007a071c19a840107fe0fec809897b18de319454d81d319010cd6332867704ba00f40e38041002e004429785350afe17f428c83e105fa064c30a897b14410a861148c5484bb) (q (ReplayFast.packedGroup 6 0x224215dc261108508f603186b710da063c1638e8e834f069c44a86c3017a0ecc44941a780460b3c0d388930d923ab20d3c023021e22342c984d10c8602f434e862905461b3c445886d0af217b42a983431f521f543ec87410e861ebc715864b0c92170401c830b078d008e40f80231122069c44980bd0d9e0c420d3c0231122207c364806307662254353886d031e0b2c600825f1085008e40f8029002e158415d888b0046224c11e80630d6e1a844368895031e0d4c194885303ae069a11ec6990d7e08f444a832b0f720c9c4464023911615841ec8643017a15e42c380230d8e0c46134886c804722541958023111a164c71042bb8576018c05e86b70d42224c43688950bfa063c1a9857f05220dea15dc81f0d320fb443686cd0d8e224c44a85e5057618a43dc87bb1db21d0c3778843069e224c0c78029002e007401383110c9615dc2bd8b3b1062024434b87f90c063eac44143119126063c1ec8029002e007401382eb16a620a403982bf016602d442980070622162c04887f887db09a440f43458c1217a41a288828797111c22a8646876717d42bf829120410e9e30085e286d716e462443518c5e17d4633434587060e1c213432b87120e14011854a832f0e940cb8e04864f1e942c984cc83cf0cac0f34285806e3c920f3c3d90b160a12011c3d9002e008c00e83d1004e0e140f481e70b450c662ca85530aae22aa184c0071b85078e1c4838503c50b7614b82a70405032e1eb838707a20e1421d8f110196132a164c02707ae03d40148017003a089c3fc42a387b20e241c182a30bee070c2c58538855f02f434c889110be214c17c881a85470e241c184f0829708540a542199f9a15c20fcc309135d079635386a283bb0fb420541a3806e0e4a0c2c3f9076502f632180bc82fb3b340f2415787e237ea001c0ff0005046e27c8998821f0e241c286ea817b018c3558063023602f40c284a2817b046c08780630c4e05f41a98613017a160c1bc837b0522055c02f80b50166420c00341578236043c031862702fa0d4c05e837b057e215c2f88385071238bc45882c70c22077416487ed0a160abc1bc82eb0a9e009c0fc81a30cb6407c18d880910ce18ac1a487330e8a0b7440a80a302ad061608d810f00c6189c0be8353017a0dec163825f0c2105f635588b682371ae43138895021e0b2c05e8b42821f046c35c886c817b046c05e8063021e1ac443a410f817a046c08786910c4e22042ce8871031a21bc22487e4817b063c087862707ae0e1c1e88385017a0a8c14d835306a20d343ee836b114a21ac40b84cb0bf6110c42c889b05f2417205ec10f017a0e9c031818507b2162c0be8218830b1ac441a40bd821e0b2c1ba832b0636018c313818505d6058c0bf83450c4217245a484a70d62218431580bc830b1ac4452417d858a12ba087c06302fa1ab4313811b030a220443a810f1d1612f4438844f031a1f92087c06302fa1ab408d818510ea060408d818500c605f4356887502c6062408d880d10ba18ac1c187f507fe0b7407087490e1e043c23c847f040a21ba0c2c3cb00c505f6313811b10f622dc1a9817d057e0dd41938809004e0f5c18c80f510ce063c0bf88a10942205423e8e9c82fb215c08d887b02fa0c440c2417d823621ec42b818f0d6605f41a487ec830b061c404417d9142046c43d8627116e0f5c013817d030a20540788809094211f43e68e9d10cd1f361a98e9e8d67046c43d8627116e0d4c1eb80270e661d1435987ed02fa061440a80f110123f6474f88668d67046c43d818f11420f5c1c181870942114c3e6462780c6189c35947dd87b20f5c152834d192d1db61c183870ed91ace350869d1169189e313811b00c61a7443f411b80c6046c359842904d2209a348c383070e1a423e6c20511311ce66228bfd02022c6a257c029002e12bc0ec46b38d66018a2cec387070a167234bc389070614e2348c5f908590dde0c784a086530ca41bb465d869e20da32dc83d0d5620ea1d3c0170cb50df646c83a6850b0e241c18029002e0df429c828503a102f6408880310c202f43f4465b830e0252327cc491ee232ba213c5ff084d19062df8c4886cf0d941b38cee8c23184441345838b060e0c62d46118d5620922dbc29511a1167625e843a8b2b22c42ad88a68797063c1e545838b76018a2bfc6130c5e1d52117c22f16a2088c59e44f18bee14f2257c69703a1128e42486ab1099115e14885cf0c41112e2788dbd09ee33ea1e5c3cb11421aac45143cb8d621ad445a414f89a23b8a08dc6b70d6622d2031c11b029e018c05a411b870a046c6344321842e00dc1208e72848b08545a7422d85ae038a08dcc750b0615fc01b811b00c6287c1f28fb1048a1aa411682a11fca13d43be8ee91f0e1d7c20c8085072603e428c8c7f02360f5c1c4838709463b2c308424590621f3403787e082db22442258884824f1f9c22b88908237053c594816d07ae009c09382450832046c12285b70afd091682b857e824f301c108857f1fb61bd43b08337095e03ec2bf812718fe190412282110afe3f6c7c3877d02da0f5c1908333093a13447508c7486430f5c2518671000d049e0a7806308f2049c2db87fc848b15fc0b6821107ae0e241c38385048a295452b8bd71bc60fac1908de90cba3b94268846286430e141228bd71bc612bc108857f1fb6) (ReplayFast.packedGroup 6 0x14646638d34828704fc2d98bae810f021c0a18247133a07862df8c1c810f021c0a1c143063216e468587eb0ef638fc6488ce8828704fc1944087828607841a18c11002e3bcc04383eb068e1f4477a8406868f1dec71f8c91181507861a181e1068e16cc6864347868a324415c43459c7e1dec3f54343827e2e0a19ac5b91a150cb620c832b89ce3d1c3f543298b722eb2193c7a30ef50c762b68156863719142768f4513550c662dc8d1e828704fc0a183118b7a34220a1cbf504e20bbc605824119221bfc3708e5d0b7a33d410a82d702850c06109821519ad0b3601c82cc822704ec08942ef8b7a2eaa166c5a10726097c4f0414382860b26005807a857b2e8c67586a519c10aee2d98cf6857316cc67542b58832188a147c0170366119c2348f2b1ea907ce31f82e683cf117426a848483bf107c27387da827f079c0538a88817f1054805400d8062013c1c0877b001a01963bd80650ed2183442240879ece346a032c0770062013c1f283810efa1dec3bf8e3f0ed23af437d8f49108a3ecc03281df068e02fc0f9828f010e1c443d485450a1a1c647e2845f027d0ac62a88fc2855f0f0457542a39ece336a143c3e51f790a0e2328f9683cf16e40f38c18847b3eec7d941e780be02d400b807d1822079c72886e70ed208f42de85b3049e41143268d2483cf08f414181e700be16f421f8c2c83cf16f41238b3719fe15b43548e7b0b7e059e28c8cc71a5d053e2df85b303ce2ce469a81670d52053a141c23d0b7a16cc2df8d2f185a08d4829824e847b08f413ec5b9183109ce2dc85b31a6107b60f69078847b3044123856d047a09c472885bd0dce3af43b4877f0b7e21143e88d2f0a8234943438334847b08f402f843f181108f6608823d04e216f481c8cfe84e316f468e42559fe61064434858d01f21222128c6e31ca1093e2de8d2c848f16cc60d423d8066303a0f3c5b31a05078e2d98cde83c316cc69041c387ce261a0d3cf770fa105be1238e3b0fa505ae2e68476801b09c4139800c82cf19946c7821108c628f41ed8f3c82cb05940b7816b02ce22fa0cbc41108263b5446f416d8c063da20aecf3d0725049e00b8f7d0c6e1a52087c32d06e503163bf8ebd1ca1005e35c80c51106049c06288830d16005c2c186cf10da043c46683ec821f005c2c186c911261b0c367886d07b2161c445857902ba043c1f6415d912a005c1ec838307a222342d185931bb1049e1e58890818b0e1c1c1842d0c0617e42e180170706049c0628a4b002e160c1c1888b0af2224c2ff8655209a1d52093c5c3002e160c1ec8cc707062244445855b1ba9044e26a89b281c307842d240db897e0b6c59140d38b7231ea065c2971e8103161c4838506321bac1be40bd80e2080a031c55f1b1100a66248ee51631005e35c8016804f28b46244023822e3e2a00ec2c70f12070c6494017802e21b4011888707b20f4435d8063003a1b5444a834304d20984133881f108620c408780d3063a0a1c2d1885f10a627d431682830562203c33e816f109d007600e8027002e008c443886d0d76018c36c86db07b20e241c3826904c2207c42182a306ba161c00382550d06178c2fc868b1105009e00b8023110e21b435d80630db2224c1ec8269103e0a8c44585870af2281a00ec01d002e21b401188870d76018c36d8389070e15fc83f86570c02214c06d82ed06d6314200ec023110e005c43686bb00c61af4448827504ee0a4414e885310be09a4176881f04a205740d081fe802f008c4438029002e007401380bd01960d4c3608063018a09dc148885f06f60dd42df817f030e044c513880f01c21fe2069c389070a16442c985c511190316360857f00c617d435a8890817b031444980bd01960e1c1c280d30d0e10ea069c893017a008c44380cb018a034c421812706de1b144488385071238bc446855706a6184c1ec8387049e0a9c14e81e108861a140cb85e30b0e162c84181e70cc20c6c1644127912602f4362835316a6049a069c893017a032c3628023110e049c065835301a6097c40f40db8f56217a062c893017a032c36280230189034e1ec806d03163c7c05980b5000e08dc2c540cb80460f5c1e880cb098a2214195888d112a221c25483d907a2168c2c98e01089a13d43f3818b1a5103160b688868047008c0d3889101a6078c15c82bd056a21b43f388530eda036c44180c5088e22120f1c891112a1a84031825103c621b40c786cd058e224c2f286290c121ee43dd8ed90e861bbc421834f06e60bac325857b10620c9418d82ae83c7224444a86a100c609441c4838706c21b4c1a287b90f761e9439a823d05d60a0c42f82770c6a078c42986010bc60a943ad41e38506217c31a82eb112a0f640148017003a0f44013830306021fe44188499063a09f42d388431116078c2cc888c85070bb41778853050e20c211ec26710620a1c42985eb0505034e01181a71122094411e86990d7e1b1c449886d0bca0ae430487bb0e6a034c16082cd10a61f9c182834884a30e241c285570dd62232069c023034e224411e86c710da034c036898903c20aea069c1a71122008c11e86c710da0ae435f86990622220c44985e507b20e241c183850dd622342ab86090f721f043d2874f01a6222c301898b0a7a070c2c540d3870a0e24375888d0af2094471588430342034a188c7e708aa))))) (q (q (q (ReplayFast.packedGroup 6 0x8d45a643e1810e0f8404383e51ef61df478984ef07b215b40d982351dde116c07c8e7909090f865f080a707c210fc70a43e1814e0f8457943cba07629f20b4c3cb02d2021c2d98e5b0ef638fc5cb8c91188105a604385b317ca05a46cb43e19f1e372a1edc2331ffd0f660038c5c87af001c6e643cb877a0f2c2d98b26879716e41e58c5b07b60f5c1ec43db8796316c02f83c11c4e0e921ebc3d71c4d0f2e05380871f1e034a1dec00116450e8603f8301000d0e460008b15164e00040438fe50efa397430e8b16800300041c485b907420e44043899f19010e461d08391010e30b41e583bd1c3a2fb478e83d9814e2bf21dec3a10722021c50f83bd1726287c05389fd051d0ef602f8f1d077a2fa21e5cbcf1ba63c741e543a18b720f641d0807d0572158c1808d9b070b0e1464843d98b7201f41808391143e37545f68a6d15d60f5e05383c0874301f425383ac8723021c1eb839100a2410c7f2877b1c7e1bec1208c3a87230f5c04385b907fa119449d83a100720e4420c807d060201441f283d91f3213447508fed0ef50f6627a89b3026630121d0c07d00a2410c0b483a087af021c7c7817687a315b466343cb814e2b621deca6b051e374a1d9c00717d905de0bb8a9a875b30bc1808c2a874335041808d3e871316cc6444255985a09541c485b315fd0e3e2718078871b16047aa4389814e16cc5f743878b662e5a069c5b3153d00062dc800101a62dea0bbc0a71725034e2dc80d3068a05da1c2c2130482371437f4345868a0e0e6488c3e82ef05dc0538b948703001c6ec42559f22021a0bbc5b9010e2a742dc8f91185d053e8038e5106461b9a062d02b151502561fe82bb06b900060438001012a053c06280b5163605dc586899f0cea2ddc18c8b2e82ef283c04383e51ef61dec38d87690efa3c4c277856d143e10040d9845b022e2ddc21984b5074219ec2a085a2822f06cc22d807f21120c647ef87b30f89031604384ef0ada0f9450f807d018a00ec1c08f7b0efa3c4c0bb82371f16029c12a81171726014433a8f81193228ac8444177810e0e0c08583e51ef61e0c79b877b0ed238fc3be8f1300fa13bc1b18177014e2e4c4cf8c9113c61124241845b0ca236621c1c0a71786267c33a8c4d063232a21c0c0a7179e267c33a8dd3063232ca062c087185a0f04062842f115e0e041a1c53120ed053e04a800116e6021c0a780a717c209c64cf8e11063a091e2df8e18829f01f40438a1f1b9629a41008e770782010c1cd84f50a0625da04ac343010e30b41f28f7b0efa3974644861d187900061f2814f04e20e0c0438e5b09de0e2c000899d012a142410283bd083e2762000c0871cb61dec3b4877d0ebe3c4c277856d07ca3ec420f800100720e3c33c8263048e042c626831919350e060d980b284e3053c59080871fca3e3c54b80a704e102563bd8e3f0efa1d7c01d8237012a029c08b841f1849053e1c0814e870740ac58a438187ca40ac1bec5b31861053e0438fe50efa39740a78c7d0c3a30e21bdc3631f050dae0858c4e818b372c0628ad886bb0ff44f48e61049d03160628e5a868716cc70b427d8b66373a138c56d07ca1dec71f8b8f00a2410c110900d07fa364a123c519071a12242c3414f8b663582043c0871821052e26d8ee2810f052c04380b08297091c0a5814f068609c413e81b30ada325429a8347891e161a138c3430d5209f42de8271036615b464a845b169a106427382331f8e043467a4343943e0d0c13e85bd0b7e06cc2b68a311a5e119c2348f2b198d0d0e35483e50b7a09c461681b989ce41a200bc0170371072600b81c8866b005c6ef40cd802e03320d9c01703650ca600b83ac8633005c7794311802e12ea180c01720890b3600b8f0e8593005c74442bd802e3bda15dc0170c610ae600b8fa08547005c7274287802e23da139c0171c61093e00b83e08383005c0e0402b802e00aa115c4190739086e3438502824f130c093414f8b72053a10cc67103c70f940f182111d863b9451e841909a23c8a0f1cee10efa3a842688d8e829f053c0b3c5bd19fd05760448f870efa0a1a0a7c087029630640a7815d0ada1aa42de85bf02ce05020f0c7bf1a390576354872902ba1efc5d3415da0ea1bc43b486a91d8600dc1f28ee30b7e10043df83e51a4624d4343844504562d120a7c15d006e0f940a7415d8b661efc690414b810e2c4a09dc24101d5021e043813f016600ec03e813b0ace41544d3821102960cd419481e104e616e40288ce90482324437f87011cba1c9448382630ac6305c693414b866a0ca42dc8d0119ba33a401c8eda82770c44043813b068609f400b807d208a16f46738d2502871594648413b8286021c09d8273027e0af40a5821914620fbc519414b99221c0439286ff1cba052c30e824e8297337c80b8c2c8277052c60840eb85ae118409d8ec10dfe1b8472e82c901d5052e09f80870166052c1a1815d04f907862dc8cdc82bb303c0ae823520a607820aec0170ada01f482283e503c600e42df815d0482324418081950dfe38fc1668e5d0ebe1dec28c807b0722101c663841909a21e847cc830e82bb33946768e6702b9078e00b807d208a0a8a0a5c27302860aec01d82b919221bfc72e821b03c608d480d8bf50296306a10dcc910dfe1d7c72e8215048201440b7821b1a06158c01c83930b7e) (ReplayFast.packedGroup 6 0x1d447e58d9e84ab000459141698ce208e2069c0d302d230b476486f11c7e32446ca416981a6038c61641198ada1de2071c8051d91034e0008b73000209c2062c77d0efe3e1c75e80779e0a00361328efc80030004053826f018a0e1a000c00104de003403b811901a63bbc1c0800d00ee04640698eef02d1034e13780c501060e7c19380a9070d0006006807702320004777826f0749000606980a90001034e0068077023209bc062839f01c63bbc06980ad0b7a0952193c5bd072109be062826f014e16f45c9426f801a01dc08c80c508d640dc0d980b31d6a05be2df8b9882d3031419340e3818a05ba069c46b0232010c82a886900fa0e34059824f01a6100a062c5bd001a01dc08c80c508d63bbc1cf8083077a3ad405685bf18662a842af8c42818b16e4812800d018a16e40b483830e021c942df89e301c6323a0b4c39f015a021c8308c82818b025c006807702320e7c05980c50ace034c2dc8051070610b464140d39f7213ec0a38faf04de417a062c5b9018a30bc0698a9c818b16e40068077012e02cc028807d073e03146178a9d1906053e31e8e50818b3ee415c84fb028e09bc1ea406587ae2f8a006c5bd0b7200340a7806501060e7c0b4811101890abe05c80f6829f16f40a742838482065416b89ce829f019403b8083073e05a40888eef0152053c0b7c5b91729053e2dc806500ee020c1cf816902223bbc1a240658b7a118c22385b90b7a053c032816f0885053e032805f0506053c2264283879635340bbc55f1ae1053e02f814e80cb01940568a9d02df01dc0888869042202b40b18c7902de30b2032c097015a2a5c0328a9c81c710c414140778b720e7c03b800d01c6017c1c4817706fa321c2d7837d180a32341be8a250ace314450f8087055e30fc1c78c82871316f40bb80e307120f7c071817707120f621efc1a118ba2e541ef8c3c8713003402f8077073e0e2405982351dde159c50f80870366414c08983bf08ce11a4246837b06f2402c4e584f714dd0eb6175836306f225c2071c5bd01c6301455380a7001a0e7c03b8087075a16cc66843ad80fa0c045ce9061199d0df67778c950a6a08d424d858e82ef01dc00041138ada3a5c0d940e381c616f40bb400181060e7c2de800081c70e7c03b8087123638fc3bd86ff1cba1b84006807d010616f41de85670226038c61e411398a21f3c2d98c4d0602314a071c21501c501de2dc8077180a16f400680a9015a047c7778077154e2e045fb855f17f101de2de800d023e01dc0898eef190d044e05480ad022611345ca4113873e047c43480ad071a02a41088a9b02260eb41c3855f06f90eb6089804320aa01f460b83ad08c222cc5c843ad8abe09041d680eb1841044e03e8c1f170e0fd43918c41182e30ea03bc00d023e02b403b81a11dde02a454e811318b901de05480771725034e1fa8c8c80ef02b4226807708fa034c61183df1515034e23e855f01a511f62d98c40889b2a74221cc2f0abe30fa03bc00d015a01f4180807719221c0475e87250f6e113203bc051186a2a3460f80770dfa394a062ceef18f50036041839f088602b42dc80c5001a30e454b8c7b08fa02a45c7447d8abe30a42d98535046a397c63e40c5801a031462c411d823a3e2a006c5bd00190cb60548086801b0034196846381060e7c2318168864f16e4193446381522e4a196cc03018a117c19685b9190d0cb662d8eef192a03e4196400d81060e7c22185bd001911865c28e5114f90036056800d07ca11847de877f1d7a39446164461815229f2226ca991ca230aa193c0a9172900361f2839f001a1134043400d8b7a0032158c3270fa10036056800c80ef2fe46838c3a801b058c54d800d07ca0ac2006c3e51f7a01dc3bd800d1c7e324460f40c581060e7c0628442889b3dec3bd8e3f0cea1bec1208bf8818b16e406284498b7a31e2062d03b0189044e5ca83df187d03160628113015a2a72089ceef01f2047405480ad150e117c53e8a8f022616cc18d8a99153e0c7455040c5889203141e5c04f07ca0f2c6144449a076031605680c5152d10b6651826281c704cc16b80fd01c50f7e2de80330bce324480383930e0217cc75e872503da27921e5ce530dd21b9c75e875f0ed21dfc462900684a335d4616855f179d055e1808af6829f020c1cf816901520192062c3e50189019603283cb07ca29fc1288bb080cb058c0328157152216cc0a74157a0762a2c01c8c9107be1bfa032c16300ca34dc55f83f5029f055c2164065951a307c50b85b300ca053c750416f80a216fc224844d0abe05bc57f444d9b3a0fd456344498892157c6488b011c7e0c743bd87d115ed11262c88077158e367c006831d0fa236620a7c5e7029d111e041839f088716f40b4442f958a05d455c422185b2394a0abc56d0b2210bc3e889ab09da055c110855f1a9d08862b683fd063a08846a986e71ca110be03b877b001a38fc6488d368657041419541579ae6055c6bc43ef87fa0fba216c04f1aee35445e882d91ca10e0605980070b5a16cc1c042718fd61dec71f842c82d30ef40b48271164510b66488b4a884f23b41328900881716fc58743ff86f624921f0c23f1e1509c62dc8c87010e0f84138805107ca3dec33a90430ef638fc1ff831919010ffe6488ca084e309c470a43ef88de15d412743e197260f84643856d07db)) (q (ReplayFast.packedGroup 6 0x2a47c288eb004e11d479c896b05e20bdc17f897112ca25fc15f810e84df080403f80851e4209bc2c282bb0ce617d44bc427d836615b4200807f046a02a405385891f4a412429982bb018a19ca137c20112fe02a41008c4906f23e14475830b12e102160428ad484cb145412dc02b047b105405d402f80020e7c11b80a7077e00bc10cc20112b23c8456a8ae9010b2b0c0ba8ab6805f02a44ce81b308b615b40008085005d07b658b81751629078e47a88e705f223920b8c001163d057610a82231a75055e0d981c90a99041e1098b4680a7014c0008c27042630da069c1751775017e0ba8b4680a7014c069805f00020e7c21f8c7081a7014c0008b8d00022c7c184805f0422100403f8001209215b4054824f08b60314042c08518d503162b68eef1f4a194c4ce89e90b12402c2398128810b3bbc07c800118ae00cc6378f65010a1ba428c8f130e7e3d5c6094085806622ec7b24045808a029c5b54045808a32542b68add07e901de5dd82151891014e0008b8d005f000454a800d814e2c7a000c5b90002041c069839f087e403a003c501032100061c68077005e396403b838d005e1c2461a85b90002001c03b838d010a3e1c7ed800d00ee0e340428f871fb6014c0f18665076502161f286e90ed61df411e8854801b08a46284007871a014c10c8077009e034c0d080070b7a05c42df8265018a00345f982e51d4203e433486e909a212943af833680ef0f7c03b8001812e000408380ae80ef041c04285b900ed0216029838d03c6199408385bd00cb16fc580405380a60194042815702ba16e46e6415d80a6019404281570b7e0c9c13e415780a20e3412d80c50e523a8413283230dce0b92042c06520760f2a032c053020e019456b838d020e0c845624065820e055c5484053820e0e340328053010a369c56b82290e750216029838d00ca0f84216805300ca041c1c68ad7159608a40ae405380a6019481d838d01a606842de826f02e1014e04280650b720e3408380d307ca07b456782291fb63b0c77281410de21da402941ed821a2af422340858b720e340428f870efa3a84378876905b61e3406980538be606841f285b30b7a3ca4222805280ef001c54240658b720f2c1d180d303da019411983d500ee163c33381a38b7a091a03bc04f071a14640d187671e2e0f1403b43d581a608cc083838d158a085c0a083d50a323ffa0f6c38d020e0f94223903b03d9111e761847b1dc90e8e1d183df085b1f0c1c643a3871a021437a8ebd0de21da4083878d006e0f941d18799152d0f7e0838a9087ab16fc57a400d871a021437a8ebd009e00321bec5bd15e507b610b8a8c820f16e4083415783da0e32083c5b302ae041c80740d181a20f52083c1071ffa0df4069853507a20f662de85bf19150f5e2df8c5486fb10b40698c95071a14ec1be85bd0e950df62b680d3192a14d41c68cbd0b0e17fc339831d169a084404485bd1f0e0df46cc410781a6041c29a8c951ffa00041e883d90b7a0f5a1ecc56d068e06b60d980b0820f034c64a8419071a0e7c22381ad07be0f642268109020e36ca226c0890b7a3c5c7ba8e16835b111c1cf83d901a608cc64a8419071a0f942268643035a31f2226c0d30a6a163a223c0d3071a0f941cf842d089a02ac23084470a3e0e32230c0d3073e0f941c6844d015615b464a8419169a084404485bd1e2e3bc45f0444d8ada325420c8535010e110c2c38643035a111e2de8be0888715b464a8535036610c6207842b885617fc2c3442d81a610162b682331699100e2a4892487eb10ac20781b2864f374418e832687c3043462243df8452085c6b543d9810e02ac5cb426f8452085c6b341578796055c13783d9071a0c8461f43d9871a08640f186650e520ece2df82a084df055c13785bd076509be2de838d03c619941cf826f010e0f5e2df80ab17e109be1c681e30cca0e341f2826f191608a4736415782ae0f2e2de8c5a82af055c1c68321111230e20abc39f0796021c2de8156879716f41e543b3876637521e5c38d07ca0f2c6e58d751f2a413a1eac16320220d8c09883e104d50f2e1c683e5118e365410b8764877b08cc65343a58d1a1e6a1c8c537008a0e7481a8f88871b00041c343899d7a3d921c3c5bd16450e0e0098fe2870319941e884ff0a6214b41cb900086fb0f9437f876b0efa1cb2069c5bd01a50d162118f2b0d061b4436a83710c3d0c9e7b38dc8835b04240d6427181aa3a1a137cc870432313a12acbc31cfe2fa20f6c037207105a672f81690b0d05c67ed86f51d7a1bc43b48ec3028217cc2dc81ed05c9055e0558b928297194c36940d38b66322412a80d307ca0e7c6168035044a09bc1388ec91f0e1df41128e0b006a01fc1f2839f02963f2c2dc8ee309ea021c0ab817115f109be61682251c1600d41f2839f04de09c677184f50156021a137c3e51dc6139c57940d384aa034c1f2839f04de2e1401a8ec9044a3e1c3be814b1f9616e45f48bf117da1994843426f87ca2e1401a8225092e2f820a5c3e502950956069839f077a00045868c2d04e22dcc1378b77080a02ac218825514f509be000843304aa09ba138c00107ca139c203877f1d7a3944137c0ab14f509561f28e5114c23eca0f5c2171a6d03460f5826901a201ca069c0d304aa30b41f28ec90de23e1c71f877d1e9232440988f671b32) (q (ReplayFast.packedGroup 6 0x1bc40fb42319fb61bc43b483210f6e362208dc3d31fa6169a041c58712821272008c3ed024a0344017808300020e7c2b683fd0572053473f828708ca13ec00880211892172c781822907ea08e41718405192a14d4713853702361cbc20480710462075c1448297052a3b1412683e3074a04c41c88f490a82400a204cb9b17760f947494405979232bc6b7810119790b8e2328001073e0e2c7ed83bb0de219bc171879d07c90fd60a6856d050e39fc2e58c49057213ec829882b1ec20d94416817f1da20dd41f1893f052e3b121f6c125015603421f2cbdd0c322f7a092c08301620004609802f024a0f940d9846908d6119c000843309be1e546618caf1452289c79583d107d316ec66443e5836611a4233856d00fe0ae40008dbf1bfe296c52e8f2b07a20f562dd8e02824b020c058839f07160eec1ea80d1005e020c00081b30742119c235843b07ca0b241ef83e1024a00641bc85070f1a272422289ca87cb33646ad875719390f860d9846907a214bc299908a87bf15b433882330b150f6e11c905287ab00bc76486f50ec200dc1c985190342020c2b683499cbe1c1c11c42e39c92223a068c001152a382c0008a95005e00040688c6f00023dfc6bd86e9042208a4770867118910346000839f01a210fc61341b182123b2437b8f150df21b7c3908195006a085c48380e90ad215ac37287330f3e1f1c294864b03620d24171435d87de0d721d9c55f15490c762af8c36801b00345c642e58aca341a141c03518e63952107c05100023c1c48d8cc080eb1eac7ad402f805e0004635402f821e083c03a802f00020ecc02883f100020c741728c4902ba0f1461b8bff050640321e2c0ad06320004609899f18d90ece18e817d0abe2a521c6c11d01650c760008c2685cb00044ce809e841f00bc03a8171000230dc02883f10002403437f8f8703ef3b24613407580ea15b41f6802f000205c40fb8c490452043465e80890de21da43db8d89063a0f820fbc40500eb0004637802f00ea05c4068832102fb000461b40d18002315a03ac07501a105ce2af8d6e81a3000461b8c5702ea309a03ac2350ada162429785331f4a3bbc03e802f07e2025c00080751b7a296404a8df501a202cc572811103ee00cc4c38cbe81a3000411a8fa50ada1624299807d0a5e296404a8df51dde03e402880ad1a223c1c09b87031e2a05cc6fe899d18920d8c1858d8680eb3bbc07c8235005e025c1cf807501a20efc05983c504d209844ac899b0e263aaa068c0ad1dde03e4017800101a20c744ce8c4902fa00041858363182501d6020802f012e000403a80ad1dde03e4017800101a20c744ce8c49042a05f667183b31b110346000809f8b7631d203ac0b3023a312402ac215186d00be2bb8001073e00bc0418075013e2f742218c2d1d921bd437b8ebd1cde0154574805305c901560d9845b1bee15b402a8fdf0b12161c20c82390c86199c24084e91c11027e03a8577005e020c2b6800101a22f6404f8bb5006a08940f88ec90df21c840be8bb517763db428c8fc082fb16ec5ef409f8ada14d464a8405169a161c20c8c490422190c08680890dee39bc269809f090d034603a8577005e110c1ef839f000215dc017807508860f540d9845b010615b402a85890b0e08e433380ab01a216ec6fe40d181a20f8202acfb500aa00fc0d9807f0a5a083c0be838c81a303442dd8d1881a3042480e86f90e42034401a81f11eda146481f8fde81a316ec6af40758aee00bc00080751bee370476b82171b1501d62bb802f000201d45ec841f179101d62bb802f00ea034410b842c81a3000421840758aee00bc000807507aa0f6c0008ed718ad01d60008c6b0aee00bc16483e5073e0eec200803d01560154041800107d20fd46b78cf90212407427586f90de21bdc3988f151cde01d40688c4887eb15dc76b802e87d316ec1fa420f8ada10040d98fb513d2083c31c8f4b1e5a11da1edcd591d3236f203ac1091482291434c856d13d201d42bb839f05d60f6c10786870d0636fc80583e901ae1cdc20485ef0ad215ac78c444782121e1a04fcbdb08be027a20fc41f1d86085c5dd44319af6148c56a442d80022b0c6b7804f0a3615f21faced71b8d0f9600082171b0e35bc055879902121aa21f0c5bb1b210f7e00083d5000235ec54a43d5844a085c69d43c591fe061c4d443279d220c9a185c21506150ece26c8098874711dc28a838d882a00aa19bc40515563252193c5d708ee173429e43238c5e1afc339430b80a20fc480685110e021c942ac8bc48613225c2d2402f805e086213ec47300be10ac7f9426f8b0e05ae15d816b0ce508660008b8c813f0c645cd40858a4207d476e405f81023cb4127402f805e0004638401980323122029cf2104322ba2022c05f16d100661bd8018805f014c0b88001073e00bc04280450152000463781b3014e0804000856d0432027c0f1c4311fe50286477855b11e5027e1cf80a1080215b44f480011892010c0d985310b0a083c14687ab0122027c01381e2813f027c79642199e4207c455b40a1880215b44f481b310d2162405481291e5a0a74813869301421692022c235008a10fa087c00118dd021611b80a7073e00bc21f8201010a3c841e08958810b000454a402f836615b42008001073e00bc624827d014e0efc100821918de02141378f210f0a) (ReplayFast.packedGroup 6 0x374c7fc8ec8837316f45ad41498292016a03cc14f03ba01e410b8231042e08b410b8e99170901e603c81dd037222242de8c2d044a0dfc2df8e1100c638620dcc1dd029e07fc0dc822503d506e60dc87eb04861eb203cc1dd029e08a40f68079043107b60f6803707d622241108fdb1f0e1df42de8db119960dfc7e58e111c32046411f80e91b2907b611781ec8453077410c822900f301e4118cbb71d322f8203cc079045b3ae4616407980f208945c24079970a01e45c4422987d608a444482211fb63e1c3be85bd1f963862114c555111208842de837f1c21088611282291a8d08660ee814f045e07b410bc5bd179d07b60f681ff8b7a372a0f6c8051caa022401a810d1a8507760a78b1b160e2c5401c85bd10ee2dca071c001029e07fc0718001029e044c0ee800102e23b2401b86f51f0e1d843be8aed07262f5428c83eb07a23f2c10c40e38002053c0718d551b6a00045ae82251dae376a071c001029e085c071803703da00040a7821701c600041108eb9044a0dfc2df8de500c637a2110c037000215b41128fdb1f0e1df475c8bd31b560fac1bf8fcb1bca37a42aa8779196e08fc0748d7c81c72f1c6a480e31b6d085e5848b5716be419c59f41ff9aaa2d746ee8e991b6907b65d988771aad07762de8dba83730fac0dc414f829e07741dc805707f2182c1da87b5030a0ebc2118ed503da39fc0a68239042e0934763829103fe206210bc65904723e920eec14f007e00041108ddd149a293c10b81dc844308842de8a52844300fc50f82170b7e08662de8dee842f0f441c084ff0cca14c41a28398829f053c1dc80570c161bcc3da85311e61083e0c281ed93063c9c0ff82970879053e0a7800118c107762dd8de2829f00040a7817d8b7a379a0a7c001029e05c62de8c2c829f044c08ac11507d6050e2de8bd4822b00d41128496822716f45b0407b8ada27a4716908900f5043e1e890530a32084414240d183da2c8a04cc2d712a901e60868078812f00dc074407b88da10ac1ce40798a420a12031c66713e10156082877280a30aec74a402f8b1e3e6c7b9401188d606ca006c035050639547c98b24800300042b6800d002201f47778235008203e4017901b134e047c15c9053189201ac0288a2919822fd4664806309ca02645cd4051801a00440358eef005e047c0208235134e414c1bc8001003215b403e82b920360154028406b808201f413c904900d60af202acc490c2e0aac14c82a50b8e17443098a2f14ba056c1448f6f026a252c4a482f51299014600680111dde00bc08f8041046a269c829837900020064624856d00fa0ae480d805100c601545d2406383661c34089405597b6056403b81351291014604b8159000201440998055129101460008d150616338a027c6830da100460088170801b00bc008800100a2018c235831903662ed4006804e80c70004613856d00220144031817100fa0ae4000839f009e06cc23480d1189201e417381ef00f633046c482d704020f044b5407b80c6004402881710ada01f415c804f0152034403d404f80022a045ed804f029d034633882371f4901ee1cf800100c600440288171171a01e40f78c49044601ec5148a2717ea0a3c7a98201077e23ac048895880f70e7c0008063002201440b88b8d189201e461b8031182640f43858389021d01e60d9846905ce31244fd89f9154a2b0c14782d70402014c1df896a80c7014400880010ada018c03e80ad00760ae482a8c49014e2e945cd8bdb1776137c03c406380020e7c2b68b0b141a2d04505807f080206cc15c846708d22da45b38b4700c62d64795843b1fbe0f44219848b0e5e39145b7406382ea2da2028c0110002014418c807b00c6050c0be407b86320004636807b078a00044cf8b3480f711ac1f88001015a045475a8b4116de10cc26e8b47032a084c648838504821bfc38183cd1cba16a425b807b02620b541a54051812e0774059856d00220774107807d05720004028806395ce018c6ad405180220774107800100a2312408e804305c60342028c00100a204960ae812480a3014400082191a0e1c043928217042604ea10cc0010766327a10bc64d1585034600080d1195d083e0008b4114f2157c5a341dd802200040b880ad00764154624820f00363d2438185a902ba0774092838504820f34075881317e9083e000801102e200ec82a8c490ada01f415c80ad1ab633046898223041e04cc07e86ff1b121b8472e822c83bb338c0ee8c9e824b049464e41f7846e408a092c13b1a7503460288001154a32741108c9e803704dc752401180020e7c068802f024a0fb400881f7043211ac08a80b71d6a110410b83e517b610cc19083bb13ba10a416286810cee006a10bc001065e08c41148217189222746c4841904c508c6000823105c90cbe0008c95083231b4131c0510002098c3b787710e4e1c146488d8b08b23642172cdc10b76371a10cc3ed05ca0862190cbdb0ada325429a832f07a20ef43978bdf07ca312426e8365139a063c4f542e583ee004401780010ada0b941088229042e312433883bd0a6a0c8401b8ebf0eba183c6c442e5805e00440fb80010ada0b941908535077a30dc6248cbd072304045ff4321800236fc1718cae85cb0044118c001046107de1f68219002207da04fc09f18dd0b8e02882e483ef000463680010c1e)))) (q (q (ReplayFast.packedGroup 6 0x6c001809d008a08940558d1503e23d8c2908e38813b000c00d8039080201fc055808719f100e60008c61003705c400180a70006006c1c3809d0072058c01a807f1d92089437c86f51f0e1b7c3b0877d15da034418087b301be1d942df83c91c32046411f89071b29037e01a80de81a31f3c76b81410b7e384428c83d11c3d00e61c3809d000600e400d80350aee100403f80871d9208947c3877d0b7a32cc5248a4701f61f3c27a8dd30602372c22f85bf088e1e446eb84210836046411f81b11ae902761c38035000601fc04e80d101560c0476486f50ec22bb40f040d1813a0e1c01a80031d92089437a876115da02ac3f1409d8072287c001807f013a02ac01f8166813b0e1c01c80031d923e1c3be840100fe02ac04389a119f9021e2b68e2d076a095201fc03f051d00e60018001013a021c072810901a20e8401c8ec90df21b7c112838b045e0f242df8de9023208fc07e403981ca00e4084809d20ca021a084c00102250396001809d00fe0004068830102fa00040438b1d1d921bdc7378a1f09de16f403f83011b76294c08b40d1800202740438b1d1d923e1c3be85bd0f9e37aa04ec0ab000500ee0008b1c8037000c0558011003600ec01c80e502a23c2c11f80d1013a26547ed86f90dea1b7c3b08aed1dbe365207ec9071af9039601d801b000600442de80e51c222dcc1f3827881cb00e42778fd100723aec5bb40df89de0f1a04ec4ef00723f4201dc56d050e006c001801101be287c200856d00763e9c07285bd16b608ec1418dca8077004420080010ada16f450f8a5316c2379c6f58dbb044a13bc084845d007e017c1158fc6803b0894834401b8006004405584010ada021c07281670b7a078459b40038452006c001835903ba01f401d90550602312400e8079976a04946ad401d83be006c0ee803b00064154624809d04520d6409b807901fa007203cc07d060200ec82a8c4917ba37fc111813b1b150076114801b00060d6404e81dd00fa0c040ef8137007200ec82a8c490a4200745ed822303e22eec7b68fd7207900760ef80790452006c0018359013a077403e8301026e056476a846908b600ec82a807d060204cc2908c4905ce083c6c4822306c607c416b894d128a253c00e8946841f04cc1f982b909be3fba09bc039007641546248b9b1986088c1b1852103e2327c1208f6d0e3e09aa006cc9d01f62d02001c003003631aa001c00d0076077c04e801b00f204dc116820f193a000c5da422d81f23e2c013420f83be00e4114856d001a01f42b9845b1e9a027209bc00d03be027400d822d06323124085820f176a356c09b84d91e5e1c5c78987d6841f027400d800d045a312408582290ada01f42b9845b1ea2077a006c1df003601e41078d5916ca37dc6c187671e2e0032107c1df013a006c10787cb16d1083e0ef809d0036083c14287931681083e00d820e850b077c29082db00362c7a107c109163d077e00d822903ba3fec1078c5681ff315c072c08100ae288c1428e2c813b006c03c8c12803708a403c81dd00fa00ec072801b013a0d6482a830101fe16f45ce8bc317d20e3c5de40ff97422eac7738ba8813b006c07282290ada077403e857308b601e417785bd185a2f8401c809d173a03fc0ef409d985a00e42b6807d0ae6116c1168bc30216077a00dc0e50452077403e803b00f20fac14c835920aa0c040ac801b0b7a30b464c809d05550ae638b87150dc238fc7e442ab80fa0c041ac8ccf0076415462684f51fe23fba04ec0390602138c454851907a20dec1bc850712a1006e03c82290532077403e83010b7a349426d835900fa0c04692801b1f6e38fc04e824119cd0a6607285bd185a00e443b8c7881cb08a40ee80e5143e083c5c540e5845215b40ee807d0ae600ec03c80e506b2415418083b502ce16f46598da91ba6326407e84e30f461c547f740e587d6077450f822900f2083c14c85bd1b9613bc1558cb3026616fc6eb899d01ca36a2155c4ef1496287c1fc856d01be08b418c823b1b5204dc0858f2f1e2a1e041b44299943e059c107c07d0076083c147c3f907720ebc1cd420f8ada01f42b980570c160ee4207820f0f690a1637983b9075e3cb2121c03904850a0e01a83e71ebd09e627a82251dc908ee6e9823b199d098e1218c4c84ab0fe42b6860b0de60d0c71642438ba62bb211dc05f0de508c671983d0845f2d7c3b28db6845b00ec01142298002088463042158452351410a8d388453088c1098d648443000410cc5bd18c9085e1bc850707fd07760588079815a01e20dcc03903bd05be2b6857307f20c9c2c38653029f0e8c23b841111b5038e0f88225006e3b2437c86f50e421d8407141219bee382426b8dfe81c7148433f851b072901e603c80e30242309c74c8c6e824301145a040e3829e315c03cc0e300ae053c03c81b902de0bac090840b0b7a30b45e7899704a905be0dc807907b605ba0dcc0e300f2015c0a781b9024207740f6856d0e0d07b62de81eb8b7e375a0eec1dd024319c40908e7f06b20f4427f836f0cc21b5436c853d0a7e1a24331823b032106e6071807907b60fac1ac814f037207742de8c2d044a3f6c7c3877d06fe07ac18084fb029a172c11c882b106613cc4dd41eb9f96387a0eec5bd05c106e611781b903ba0c0427d823920a620cc279861483bb16f46168cb31272) (q (ReplayFast.packedGroup 6 0x17dc36884b920e500ee02c807d1daa0fe42b6832702de09ba00ec869022202ca006c005143e006c2b68003001a007428c8201007600fc2fe86030b16084401a8f21008a05dc5e54045878625fc23f8974807f00ec002807d1daa0fe42b689e9143e00743d3850f00fa3b5423883f90ada11cc18482a7087a236a01dc0050ada287c00e8519003600ec2fe858b0422011201dc005000601f476a83f90ada27a450f801b20f61e9a00ec005143e006c00683f90ada27a403e8ed508e2161c7cd8211003a00fc3d3865f079600d429081a300232e4c0088c80803b15b4002858701f201f476a8471143e000c054803b0cbe180428282010b7a0de40f781a306d61d6467a8967060625ca00dc3f90ada27a403e827d1da900361fc856d13d2001403e8ed508e2287c001800d0b123eb428c85fd0c861e9c28785a5047e41ec00e801b006a06941118bc0801b08440068519008b00d41e5400d801a00141fc856d13d201f476a8a1f0b0e00fc3d3865f07b100fe1fc85470a2e0674184400d800a01f476a8471143e000c2b680a9012200342c2803b0cbe141410081a30eb23c84476403b87f227a423a86730f4e1e142a385170eb6169401280a301dd0036002807d1daa08442b685870a3200d40ff84710a3200d4018803b0fa21df438e8c5b03ea06bc006403b8b7a374a01acf211db900762b689e9143e017c3d3850f0b4a08fc00e83eb0092026c37f87011e263af47348dd303ce372a00ecbcb179a41f40f3401b80620e4c3b18e6f0c86079c64080cf17210016002801b184d001600d8001000a3182004c7a71da9001600d8b1f000602bc01d8005001219c47d381b3003a084451b8862803b00d472a80030036001401a800900a600ec338856d0df21c8400e8a3f1ac6161a00ec1b308ce11a47d38f2b00390026002801b07b6027a002c005001100e64c7869f1321002600d8b1e800b000c05780030402006c029822500122ba45728005154a040c01c803501161be4390803f0b762bba01fc56d0cce00fc2c34039803631240018aa50ada16ec5778785008a2b0a002c0030036014c100803b044a002457489f900d2089400240098012006c6354009810a00e401d80030402006c029806105d600d472a86f90e4209b4031809d00120fa405a81630b7629940328d90801300d472a86f51d7a15b433385870a3238e4004856e80c73e9c03f856d0b76018c5318cc91e6642242c385890666040c050406380c602d204ec0351caa1be439083d50ada199c2c38d631b11018601a8e550036312408686f71cde06cc22d807f07f215b411c8fa50b120a8c3218519090a114c0304085800600ec01c82010036014c002808500d1021e02c8de1016902167ee80b480d315b41fc8fa700be06cc2c3866d0cce1e9c79985470961001601a8e550df21c8439881b308ea01641fc801b0006312405a8de1047e092c79c823912aa15b413585890a320bb40024065844a3c1437c8721006a06540d582251e0a1bd475e86f90e62021c77e8069026204f409c804d05661ec439e823f0ea609ac2dd8340808b0b5c11c85cb12a900ee01d801b18ad00fe28c8f6d158500ee00d800300762da4083808514f100ee74c803998de006e00d8170803b15b40b4401b8006000400e8039003a00ec00180af003600740018fa7036611a4233803f0b7a287c56c8f2b07a2019201fc01b0ada08940a08519069100761c3801b044a15b40b4851903de37b46f8401b82e2000c00e837d003600fc1c3401b870e006c0248df8803716f4001801b070e00745f08e11206208fc4ca8f050df21cc402284d1048e00d4343831319963ac46ca80e904d636c41b086670da901167088be1206208fc0228d94803b000c0578387003a0e1c00d80030b7a029c57b9031047e139c01a8ac71d92089404e40a789ce006c1c385bd0006029c81880b5047e080402281ef044a16fc6cf84fd00c608e44ad40a780360e1c2de80a7047e01146cc40a780061ec405a818102f205141008f21199e040c476409d8df21b7c48383c91dc5021e081845f1dfd011601a8195043a3c1477186f90792269201dc00314e9006e00d800118c5006e01d8eb9003600ec02285bd09ce01fc50f80010ada36ec5298deb1d92422418c86f7197639bc65a8fbe808b00ec00ec4d507ce007200dc0030002006c76486f51d7a011456f89e717a501160008114807f27bc76440398b7a2b8a00dcb0916be29dc1f58fbd1eee279a008c1a713cd00360d38e688007000c053801b000601fc022803f00220c040438039013a32740068d5b1fd61bdc78a84b3021e357a04ec087007200dc001807f007e0c0400d82251d921be4390809d1bfe07c433f8d88813b021c02280391d921bdc78a86f50ec200dc001803f0022006c74c8cc3096608c47044039810e00fc01c800300fe3b541da83010022011400d8caf1b7e352c6e080fb026a00d411281f101161be437887211c7a16ec2a18dc7001623241e8403f810e00fc00d8c2701c631ba043c01b163d00fe00d8c27013a089401a804501a2058c01c801b0006089c04586f71cde035c0438c5700fe3ed401f40d781ae31aa043c0030072006c200807f010e36fa06bc0d70832182c62b40d18072006c00184010ada03fa04ec0030072006c200807f010e2d62022c01b000601140558cd8808b) (ReplayFast.packedGroup 6 0x12c0f7804d04a2010c795839d07a2122c02f404b8716001400681ef000608042b687bd00fa3b540f9805d1dba14641e883c30095017e02f8bbd1942070c6cc405f83de157c5f48b9d17e2138416b896c809707bc025896a809b2f0c2af8d68806b001403e8ed50ada00347d38a1f08ce11a401a80431e560d1c1ce40358b7a00d4002807d1daa15b400687bd03e6000c10081ef0099017611182131ad101360548379009a33d46738bf51a5e0b5c1b28968809b0dec4b4804b8b7e26ea01ac005001a16f403e856d0f7a0c0401a8da91ba635d4659838f015233fa01ad05304220f4428c8034807f3cac72f4039800a01f41fc8065007d00360b8822100060034007c5bd1535003650f800d001e00e401dc0050ada01f41fe824f08da0fbc11b800300862b741c68fa71e5640b201cc0050ada00344ce8237007216f40f5803116da2e4a01cc003000a0034007856d00fa0ff4127846d07de08dc50f8fa71d46151c2f1866d0b15003e001800f152e000c002800d133a08040078af1046e15b401c804310d22b7408e80f90a0a03642ea8a990c462a6c0f88625118100e64ce808c801f0014006899d000608040078043023a14142248043023a267411b856d0071004602c8043004601f40088ed4807307bc3ac886901f2010c56e89771fee175446085bd19021894311400f800a00344ce81a3000a00344ce82370ada003c05481ed00622db42c4851904ba16fc5f5400f800a00344ce80030a0a08044ce8759046e07bc2de895b042630f2006c00d001e00040018a92801f00340008039000200340078142807316f42af8d80801f00140d9800f063207cc000800d042a000c01c8adf159a2b0455182d7020a080457181f1007500e601c800f001a001450f807d000600042de8a5321123d5201cc001001a00e46db8d7d02ea379a01cc1ef000200140068215188e000c10083bf12b202a4048813f021623aa007c005001a00040078039065a16f465d8d81071e37aa01dc8e70122255201cc5bd1b59003e0078001001a001401d817d015204fc200810b143e15b42de89e91bd6017c01c403b8002311a01cc2b51fe5003e000800d000a000c007803915c22b345608aa3071e0cb201cc001001a318c2b68001000a00340d98215001e311c22d832d007236e46b6838f195900e6277810b06c607bc0188edd0fb61464293851d083a161c32184850f1e1e2c737872b1d7a1e0418b83150ade1f3c13f804b009a32e46bf8a5103b5003e000800d000a06cc22d8003015204fc0078adf159a2b4c08581b8801f00c40068005015204fc0d9847500020854001856d04020efc00781ef06c60eb44ac89710f0a024419284ad11d6259417b896a801f36ac6d282631b59003601c8005001e0034001803b063201f476a845b07f2287c2b6831f21120df47f9841900d216f4541832b154d00ee0018005001e00e40068069063201f476a845b143e01ec02e85bd15062a9c5808105063500e6002807d1daa003c7d38a1f0ada00e484481e28073000c002800f00fa3b5418c805908da0fbc50f856d1d461e5c01f83c31fd210e4030808f0075003e0018039001e003403482230b7a0272007c005143e006c01c800d000600141e180b3022201ec007808d8b7e0232007c3f9075e0614100807d1daa287c2b683090a8e1e9c32f8f8d01ce3f54007409d95062bdc553813b158d023656d8b0104862bea045c7ab06aa3ce203dcad7085e2bca034c5bd15a100e60028059001a01f476a83f9143e000c034820100f6010c02285c90c720aec0548503126a00e40428e77156a0de42ea808b13a2191434d89ec811707c458040398a0624d40428379007225cc1bd8ab2810b15b43c28f3a80f7001403e8ed51f4e0fe40018327078606147f4904b0a2a104419484770b92023c72b4069800a003403e8ed5143e000c2b6801b015224d4281847300fa08041e18069030a40247f4904b12ee067c0e783291cee2ad4065808d02163d62034caad15522ac41218aae801f25d4475897f08fe0df2006c00500fa003c1fc8a1f001a0196021807a807702ec4f9400d801a00ec007800500fa3b5450f80030ada07cc02e820107863c84799897d12d616f40d189bb09da1a844bb8311130101761fc856d13d201f476a846d07de046434385a303d2151c12685e3069e197c36985f70b0d00e601c897280230fe40c287b50a2a0192007c003000a003401d800f008615b403e8ed507f2078c29882010022017418483ab20ee22ba032c0cd04c900461fc80450c720aec2d181e90b4e1e5c126832905260d3c3da861f072e1b4c28081ef119d003e1fc856d00760034002807d1daa000c1938587057611dc208800f008a011c2de80110ade2e3c16c8d94801f003c031c3c30f6900ee002807d07f2287c01d804300f600ec002807d1daa003402c8043008a0fe415d86390b9215b40f485870a2a099414b80c1019a02a47f483970a063de2022c3f9029d00ee001800500fa3b540068a1f0ada00ec0548155039200fc2e58061008a0844790821f11e2148476e403b80fa3b54193803b011e3e6a030c5891d363eb2022c2011e4208441bc80450a323b74048837911ce23a42de8367137501162c386730bea024405088e711d223cc35b89ba807f001403e8ed507f2000c2b68687168a151c1ae865f0b0e))) (q (ReplayFast.packedGroup 6 0x75449984170182059421a815b0021005e2b68017082a15ca029c00300663b3c1fc856d13d23c0432f819b0ca6178c01e80e71cfa0b0c662801503ae084401081990ae60d74208805306a21b2c364861f0b4e0a4c12680ab0146057c2558ff5126a31b2029c2c3040a008c02982071e1a1344281808901563e1c6378c5b0efa26ac06e40e783360fe404080e500a202041fc856d0706390c15b82bb011603bc02681270662169a072c56d13d2197c32987a70116230a019c0af00fe02d478083f90ada0aec01983510d9617d42d3867301461b240c8403380fe0fe415d856d0ae6000c0cd89e901a21d6c07182c3004600cc05283370785029632f83c31a5639ac64a403380fe0fe415d856d0ae60b0c001805913d2066c71387b5143a104423b85e3014a130432f823f006624c4350892e81c7051460a80ef08e618cc13d83a707050386076857281b30364484825711d1037e45e8923124d036612c890b0d5e243206bc3f9056e03dc3d5808b0b4e0b7c1264019816e035c0c880f30a021eac00c40d7840a06040a389a280eb0fe407880f5056e3adc03a40d38186026c03b40d187f201347f040cf849a033c130825f11d1033e47182691211030e3d583550b9500a66248c4d07ce101c3be8f87011200a45a840c18ada140c838868701460062053c23d0365028648288fb12060cfc47e409f991616f463a409d8786312462684db1255026e1fb890f12320bcc488409991d609a44904093815e05ec7f0405d9c260172048cc5505420912047c46f2065023602d8500810b14241bc8e13003a100c10b830f123901ee30b8f34803b0074624407987f23e9c18f407787ae3122034c14b19e21b4a033c4f309ce3862032c05707f227a418483a904e1017e2ad886480bb01742ee89c480bb017418282f9138101764d882f3136d00ce62a8cd31b3e2c046eb8b7f006603a2024c049189101565b481211b81014e011805316d21e346e0405380a61e346e986231b95014e5bb862316e5012e16e804b040501161b6806706a63d6a013cc55004e0112026c35f06b6169a025ce3701c1009e025802716e9012e08681011999012636c83d6808f1b644008c55008b0fdc48b891112320cfc48740438f4e03c2016c02d1d360aec01081d0807f0bec482908d11f500ee6268b8918960ac45fd40398d0e13f436b4035860e31541e1803192421adc4974027820a2cc2011c0a10ac2157449e401d989a31542708402803715b4010835c80330fe42d183a9099d004645c88d708aa2372007c8070ffe113c3ef4005800a030c0fc89b905ea270a006c9d313ae079435589d480170b6c6e4400586c2418c0614003801a00046308005001601f476a84690ada1ef40018237024619c4653800f05d2003c149834d05160cf2007c33b06720afc1454003801a000c54a800d18920014005856d0f7a01f4180800f003201e40078019001a004200cc0050086003462480030016014c100807d1daa119c234856d0f7a3e9c05490191e5607cc1e88ff300320de42488425051a258a007c00d00060014005807d0602003c00880531a962ed469d8d5b006609040244011863a2e32007c00d184e001403e8ed50ada002c3de81f3001a312400180530402003c829815d12aa004417882f705fe255c4a98b2b12b90046470811f00320de44ab400f800a01f476a856d00161ef40f9800d1892000c029820118ae003c2e785df14be289c51f853d0a420b5c4b7400f800a01f476a856d00161ef40f9800d1892000c0298201001e0014005856d0f7a0034001805304020f0c02c807d030a40247f488eb033e4144049802a801f0f0c7d383f900fa15b4804896b1b1a0bfc4bf400b8006003454a800d184e0014005800d000600441c68043001d004600e800500162674006800300a6080403e8ed500b202a400d9027007600442828039072e03647098677118218944c2401b800a0034034800b0152267411b800300a6080400d8fa7000a08dc03e8ed500060fbc2368ea30a8e178c3368fac803b0014005800d0046010c02f401b8a0a30dc109895b006a112c6e3400b801a309c0028047003a006c006800300a6080403e8ed507f207cc00583ef08da15b418f8005001a3124740803f063a009a005c00500fa3b5400d81f30006011c00e800d00a6080401c851900623124022804b13ca1ba4370800b02ba391a025cc4917362eec03b8098808b00c4108802713ca391c37486e1001500e64a182091fe5009e04880268017002c0ca8d87193e01546c4402797b22e6c4da8bba803b006c0238059000a409c006800300a6080402280a9007204a4013801c808b001402180a9000a016403e8ed507f2003402285030c720aec042804c808f0034025401d80320de4474401b801a000c029820100ba01940028003003a084403e8ed508e20034624801b04ea09dc14d829d1a7a409c5088a3f14b6093402383f30a222584176895e8037006c0024069a09a297c0ba8a3e80cb003402fc05d001d012602483f313ca1bf404d400f801e05cc5e4400f801e034c5ee405d800a003402c804b204e006a026c01906f2384c4b9404b986e315c01ac17518dd003e01880cf18dd0036000821902e2000c0078005001a15b40fb85bd000a01f476a856d001a1ef40018a1f006a07cc1fc831f0062080423384690602) (q (ReplayFast.packedGroup 6 0x3400280ab00ae000c003800b0052287400b8071119a09cc3da80390db900a604082c30fde099c3f94017800632ac29a820507f2015c03d803d0a66066c2b680730026074418480210752005c329809500b60b9c16183070076312200bc3f90ada3eb403a84170186005a005c00d000600f400385330a6a14640cd83f90ada08442c280250f920b0c061809b1892002c014400587f2003402b807b000600f400385330ada0fec09780b100fe0b240688005202a1ed4022853f00da329463780510a12019c49540518006066c0188653032e402a002c0b1025e0fec0068007000a19dc025c56d01a2000c16483f900ae01ec01e8533033600940d9815701863df40424005801a01c400180b1059201fc09783fb007a001c299819b0ada00142c2805b1cfa02541838503189224d42134005801a001c038856d0162034400182c9025e0fec01e8533033600c430f829700923eb40e880c10a4a109c002801b126a3122024c03d0a66066c0dd8025003901161fc805700f600f403987b5036e0334814400b89b6139c0058b70806b017402440339e9e2cb2018c6d904361b4a012c3f900ae01ec04088d50011007603f805904b606ca006c00707f2000c0cd856d13d22874299800d001204b2009c0132009005e1ab900a801b00cc00180070a6a02d4057807f00b22874006801700620b3200bc003000e00cc05a80af143a0034161856d07f2030c02c807f13d214cc0cd8017003a0cd404a82bb02d6402c0528411076100760c780030a6614d47d6803f003a31548378800803b063c3bb809c802f000c0038033016a02bc50e800d058614d41e1892104ce23fa006c07f07f215b44f4853303361e9c0a28c15066a02dc07887ab002e004c01280351c0e0714742800d0da6007404888e104d223f201ac1d1059e0b1c00686d3003a02441068c54806715b41fc80030336001c29989e90a3214d4108802f001207340dd80af00fe01640158031a0a2018a004c081001100be50f904d141639ec4fc401d8e8e315200bc08b0c760b7c0f485da8023013406340078022001c71480031e02005c01e806d00de40bc07382c305a200740c58030803b001c00b806d00063c04714803d205e039c161801100de0b441bc8030802f3c041fc856d13d200440038e290006066c05a80af0126062c0bd807f0eb61ec4124898901c60b0c04c83c305760cda008c0070006066c1fc856d13d20044780865f0ca621f400b803d00ae01b4037902f03ae40543da85e30042065a00bcf010ca6197c1fc856d13d2000c0cd80b5015e28740c6817b00fe01643d885e30a7e1b5c2b9859f08220eda00ac003033602d401e805a80232d4c0c587850161001e0088007025a0204097818902f23c04001856d002a00f402b80ab003a005c0fe8f9b1d66076401280d6803b015c001803d198a04b404083f900e601441028003025a02041fc856d07060adc79986ed061100561fc856d13d20044003812f02f204b407c8f01000602bc043805901a209243ad801505ba0c3400b802f002614aa00bc0810ada03840e0401587f202040288003143a0fe42b689e90102190c0cd8015070608442cd80f706320aec2fa845b20b20cdc82083a912f2384c02980768023001c0968081025e06240bc81871e02000c0cd856d0db6197c3298555002200f402b80ab002e01c446a87b50f4e1b7406b401783360fe42b68ecf0f4e178c04582ae802304bc0c481870db605e40968003033615b405780d10a4a287449b400780223c041fc8003002e3abc00381fd00e200740588033008a0dd2019c03300ee1d1c2df8f6a8067000c01e83f9202a015c2b6858900061ed475780331cfa41440e08ea9181a26ec3f84033800606d43da808106320ca200ec05700e21ed41fc9015000607f475981fb0ada01fc16480ab01a238dc741837907f61d6c21c80c9011a384c7d181c1038e0072003cf010022005c75783f9000615b405a80af0e260b7446980590eb6001c1618033169a287402582c10069001e389875b11a630540a28471000d014e02a8b2301121bdc7378485034500c6018892d125e156c645401780223c04001819b07f215b432f8653002e00f402b81fd00e207ec75990150f6a016c1619051014602c402983510d961b242d38eb70321014e2b683f90ca6000c01e808b00ae1ed40fd865f0d3227a40cd87f711aa07042f184371df20c1c02940a383fa0fe44f482c901a2178c21b8e3680b70fe404088d501c9005e780869907f215b40088003033602d4057871305ba01643ad8017058600cc5a68a1d00960b041638307059e0f0c029c91311fe24b40d4892e806701fc05381c0802f03940a2827b01dd004678080110b2e00440018f01006600f4662805700e608141fc856d002e3acc74a8295052618bc2d385a3049a0ea40558509040d005e0018033198a015c01e80731e023b3c07382c300460044645820507f215b41c181d7004206642b9816b002e02ac18483a9040e063c03b836501bd005e1fc89e906f202c416980d102a6016c156401180063c04019803d1d9e039c1fc865f00a6381c7598ea7052a0a4c00880ab00723bb4126819106463d6a008c0030066331402b803d00e63c0476780e70586014c70380231d660a4c14b8ea707f215b44f4865f0336194c2f18e7d040a02c403f80171f36) (ReplayFast.packedGroup 6 0x8b63000a16c463740018002000a002c5b9201e16cc0008ffc800740dc63885b518dd0006000800318ca16f46304003800600040028359000e3314005830100fe00343388009143e41b48268a271a7a28fc04b8c4880130014005830100fa01fc058856d07f2002c003805700f6001400686590cd6000c0cd85e3086a1194180801f1e36125400484c70936106446d86651c9219c403e8cc506b203540bf88730122003c39c8ec316510036002800b060201fc0038003198a0d6423c81a1000215dc006827505220a6c14e85cf143e41b48268a271a7a28fc126861f14be00dc4258847107e186407485e50c360a02006c00500160c0403f807d01620014001800b0602008400f8007198a0d640cd856d1cfe05342e5808f08ca13ec24e8eeb029a0fe402b807b007a060c0bc814907c640a400c816d03ad002e0018007007a00141ac800b053e0a6c14e8a1f0592235452d8a27142234f40b0824d1015002e1fc800700ae01ec0018005033615b4005800d0cd6199432c86711b1a064c2f183790042015c01e8187031e127c2068ea7076201c40eb858503a1003600580050006003400883e120a608d4058401187f2001c02b807b000600140cd856d06f20ef42b38533032606b2006c005001600340c38376801b15b4002800308d20fe4003805700f60032005c01100fe01f405883f9000e015c03d8005002a19ac001819b0cb2178c005801106b239f433283dd00fa008400f807f198a15b47248077003616241088013093212540c68417002e06fc0388c0d004600745bf40239d520d9442882f710b5005e02b803d07f2075c0398eb307520a541844013825621cc00b801d0026017a00ece1f1bae0dfc704401b800a000c003803d0cca392403b83591cfa19ac1ee801f00fe015c66283f90ada14642c2801b093212540c68307082e07140e9807307520c2200dc07d10e6024400b882d107220ac419801d08a20bc47a14015802201f403f80b1000a001c00a800307a2414c0e582110a3215b41fc800b06b2004406183dd00fa331427f8eb5093a03e420c801b041600747a18b230b7a00ca00ec9bf0b7a193a00dcc491632020c2de8da8802b15b400a85868033181c24e401780fa01fc5a78b0f16622de4075807d00fe2d3c1208b0e802b000c2998011001600141ac83f90ada17547d281cb018621e462a820b1376004e2de8f608023000c00383f900ae01ec002856d033636342b98469001b119c8058586800f000c0038e5f046a00141e8856d077a0d640088291053a287c50584570406161c6248a5f072200342498022801b000c11a800c8023001c72f80050ada0044009866b0b0d004e0018235000a066c0094011854a0042009c193001b06cc0574007800614cc002819b001a0a9414d8193000d003600580030a6614d428c800503360044003800d0325001e0038ed480230fe42b682a91f4e09342d5400da0922814017400b80060f7c002c005000608cc289809f0b7616fc6374009809a1a3c2674007836601f40574005800a000c00380ad1ff63bbc03e8ed5046a0fe42b680c5025211d40304007800615b4002823500fa3b54777800901520fe40208007143a14cc03c858b0576402c20a82b7081e10440c18e4d040e0d442d3824d0526187a004c003000e14cc0028eef033601ac0598fa7001204a2003c005079e000a002c0050006001c299874d0006001c00680050ada0fe432e800b01560044161818f030e14d400985b706ea0a4400b856d07f21974299819b049a0d7408d8ed48027000c003800d000a15b41fc865d16a6002c0c785331d0a02ac0bf80110586061c1b8801303f602f450e87f70089004e29a8057007a15b4039801711aa0054655801300c900560dd8585009e005200bc2050ff500561fc805700f600f446a802b017e3b52008c03d0a66066c012400b800a15b41fc865d16a6000c00385331d0a003402b803d0a6a14640cd812f06f2032c1b980b100920a440fe82cb03a201cc658800b0b96006c281815b0f62004436086ed0b45004609783fb007e1b442cf84c901b636a2005c00301620fe402b807b0a66066c00a87a705fa03040274005801a001c002800b000600f4299819b002e02ac0b18003038a015c01e860500e614cc1448293052e072c0e98e0704ea0fe403d857700520b340088019058602ec2ec86731ede028412680d9012100661fc805700f6000c2998535033615b43d380b90031004600182930336004416180ce802302e4129868300d1002e00180b1025e0fec0068007000a00f42998289052e06f4703804b016204bc0188015003900161fc800d00ae01ec00180070a66066c2b6800502c6002c714853f00da01bc0c6817b030a1ed40088027143a004c01680d500863eb43ba80c30069009e01e853303360fe42b685770b0a009416180c3008d004601c86d70bc21a2406a400b801a00140558163000600f400385330336002c33b801700060fe402b807b0ada009c50e8029007607f40388273202a1ed4022841300221b74828900b08e20b7c079403b800600f41fc856d002600b47d680750586034a013c003007a14cc0cd83f90ada15dc2c280250586030c04d8641004d002e001800d007a001c299819b0016005e012812c8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22861 : (runProg 6 (evenMask 217) (s22861,get4 s22861 0) p22861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h72 h74 h85 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4162,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z6028,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 Z2000 101),(R (R Z7182 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2979 121),(R Z7810 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4552,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1329,(R Z6740 u104 104),Z1329,Z1329⟩,⟨(R Z2350 u38 38),(R (R (R Z7283 u10 10) u74 74) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3236⟩,⟨⟨Z679,Z5095,Z679,Z679⟩,⟨Z1511,(R Z6880 u116 116),Z1511,Z1511⟩,⟨(R (R Z2482 u104 104) u108 108),Z7450,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3385⟩,⟨⟨(R u72 Z812 72),(R Z5381 u36 36),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7037 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2786,(R (R Z7601 u85 85) u116 116),Z2786,Z2786⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4290,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,(R (R (R Z6220 u10 10) u74 74) u116 116),Z1104,Z1104⟩,⟨(R u44 Z2129 44),(R (R Z7204 u10 10) u74 74),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z3100 u116 116),(R Z7849 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u72 Z332 72),Z4664,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1387 91),(R (R Z6763 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2379 u102 102),(R (R Z7328 u85 85) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u56 Z3269 56)⟩,⟨⟨Z713,(R Z5138 u36 36),Z713,Z713⟩,⟨Z1534,(R (R Z6911 u10 10) u74 74),Z1534,Z1534⟩,⟨Z2557,Z7477,Z2557,Z2557⟩,Z3495⟩,⟨⟨Z883,Z5441,Z883,Z883⟩,⟨(R Z1786 u36 36),Z7068,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2852,(R Z7631 u85 85),Z2852,Z2852⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4380,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1151 24),(R Z6537 u104 104),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2221 u108 108),(R (R (R Z7225 u10 10) u74 74) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3155⟩,⟨⟨(R u91 Z541 91),Z4945,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),(R Z6809 u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,(R Z7372 u104 104),Z2420,Z2420⟩,Z3294⟩,⟨⟨Z749,Z5190,Z749,Z749⟩,⟨(R u27 Z1559 27),(R Z6951 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R Z7498 u85 85),Z2594,Z2594⟩,Z3575⟩,⟨⟨Z921,Z5656,Z921,Z921⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z7122,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u56 Z2880 56),(R (R Z7744 u104 104) u116 116),(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z3862⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4488,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z6622 u104 104),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u37 Z2291 37),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196⟩,⟨⟨Z621,Z5073,Z621,Z621⟩,⟨(R Z1494 u85 85),Z6851,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2443,(R Z7414 u85 85),Z2443,Z2443⟩,Z3328⟩,⟨⟨Z776,Z5328,Z776,Z776⟩,⟨Z1606,(R Z7005 u116 116),Z1606,Z1606⟩,⟨(R u56 Z2665 56),Z7555,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3635⟩,⟨⟨(R u91 Z967 91),(R Z5776 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z7159 u116 116),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u121 Z2944 121),(R Z7774 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4180,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1065,Z6058,Z1065,Z1065⟩,⟨Z2064,(R (R Z7188 u10 10) u74 74),Z2064,Z2064⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7814 u104 104) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4566 u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1356 u74 74),(R (R Z6749 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2355 u38 38),(R (R (R Z7288 u10 10) u74 74) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3246⟩,⟨⟨Z686,Z5104,Z686,Z686⟩,⟨Z1515,Z6892,Z1515,Z1515⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7457 u116 116),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3443⟩,⟨⟨(R u72 Z818 72),Z5390,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7042 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7607 u85 85) u104 104),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4314,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1109 24),(R Z6264 u104 104),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7209 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u72 Z381 72),Z4682,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u91 Z1391 91),Z6783,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,(R Z7349 u116 116),Z2388,Z2388⟩,Z3274⟩,⟨⟨(R Z720 u74 74),Z5146,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1539,(R (R Z6916 u10 10) u74 74),Z1539,Z1539⟩,⟨Z2562,Z7481,Z2562,Z2562⟩,Z3522⟩,⟨⟨Z901,(R Z5454 u36 36),Z901,Z901⟩,⟨Z1799,Z7077,Z1799,Z1799⟩,⟨(R Z2857 u120 120),(R Z7693 u116 116),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4412,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R Z6555 u116 116),Z1193,Z1193⟩,⟨(R u44 Z2227 44),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3179⟩,⟨⟨(R u91 Z554 91),Z5021,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),(R Z6817 u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,(R Z7376 u104 104),Z2431,Z2431⟩,Z3302⟩,⟨⟨Z757,Z5211,Z757,Z757⟩,⟨(R u27 Z1571 27),(R Z6965 u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,Z7522,Z2639,Z2639⟩,Z3595⟩,⟨⟨Z926,(R Z5709 u36 36),Z926,Z926⟩,⟨(R u37 Z1880 37),(R Z7129 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),Z7754,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4506,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z6660 u116 116),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u101 Z2310 101),(R (R Z7264 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3200⟩,⟨⟨Z643,Z5077,Z643,Z643⟩,⟨(R Z1499 u85 85),(R (R Z6859 u104 104) u116 116),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2447 44),(R Z7420 u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3352⟩,⟨⟨Z781,Z5352,Z781,Z781⟩,⟨Z1629,(R (R Z7012 u104 104) u116 116),Z1629,Z1629⟩,⟨(R u37 Z2719 37),(R (R Z7584 u85 85) u116 116),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3642⟩,⟨⟨(R u91 Z980 91),Z5799,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),(R Z7163 u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2949 57),Z7786,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z6138 u104 104),Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7833 u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4580 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1378 91),(R (R Z6754 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2362,Z7296,Z2362,Z2362⟩,Z3258⟩,⟨⟨Z699,Z5116,Z699,Z699⟩,⟨Z1519,(R (R Z6901 u10 10) u74 74),Z1519,Z1519⟩,⟨(R u121 Z2523 121),(R Z7462 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3463⟩,⟨⟨Z826,Z5402,Z826,Z826⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7048 u10 10) u74 74),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2806,(R (R Z7611 u85 85) u104 104),Z2806,Z2806⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4332 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R Z6336 u116 116),Z1138,Z1138⟩,⟨Z2170,(R (R Z7213 u10 10) u74 74),Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4700,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u27 Z1395 27),(R Z6789 u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,Z7356,Z2401,Z2401⟩,(R u56 Z3278 56)⟩,⟨⟨Z724,(R Z5156 u36 36),Z724,Z724⟩,⟨Z1544,Z6931,Z1544,Z1544⟩,⟨Z2584,Z7486,Z2584,Z2584⟩,Z3550⟩,⟨⟨Z908,Z5591,Z908,Z908⟩,⟨Z1813,Z7085,Z1813,Z1813⟩,⟨(R u56 (R u24 Z2866 24) 56),(R Z7719 u116 116),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4426,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z6583,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2235 44),(R (R Z7245 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3184⟩,⟨⟨Z565,Z5033,Z565,Z565⟩,⟨(R u91 Z1430 91),(R Z6835 u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R Z7393 u116 116),Z2435,Z2435⟩,(R Z3311 u120 120)⟩,⟨⟨Z765,Z5261,Z765,Z765⟩,⟨(R u91 Z1585 91),Z6982,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,Z7529,Z2646,Z2646⟩,Z3613⟩,⟨⟨Z930,Z5737,Z930,Z930⟩,⟨(R u101 Z1894 101),Z7135,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),Z7758,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4524,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6708,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3204⟩,⟨⟨Z666,Z5083,Z666,Z666⟩,⟨Z1503,Z6869,Z1503,Z1503⟩,⟨Z2451,Z7438,Z2451,Z2451⟩,Z3372⟩,⟨⟨(R Z798 u8 8),(R Z5363 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1651,Z7022,Z1651,Z1651⟩,⟨(R u101 Z2734 101),(R Z7591 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3651⟩,⟨⟨(R u24 Z1002 24),Z5852,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1971 37),(R Z7169 u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2953 57),Z7794,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4254,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z6182 u10 10) u74 74) u85 85),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2117,(R (R Z7199 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u44 Z3069 44),(R Z7839 u116 116),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z322 u8 8),Z4612,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1382 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2371,Z7306,Z2371,Z2371⟩,Z3264⟩,⟨⟨Z706,Z5125,Z706,Z706⟩,⟨Z1527,(R (R Z6906 u10 10) u74 74),Z1527,Z1527⟩,⟨Z2541,(R Z7467 u104 104),Z2541,Z2541⟩,Z3472⟩,⟨⟨(R u65 Z859 65),Z5419,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1760 u102 102),(R (R Z7052 u10 10) u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2824,(R (R Z7623 u85 85) u116 116),Z2824,Z2824⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4358,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z6398,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2214,(R (R (R Z7221 u10 10) u74 74) u85 85),Z2214,Z2214⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),Z4904,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),Z6800,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2409,Z7365,Z2409,Z2409⟩,Z3283⟩,⟨⟨Z737,Z5176,Z737,Z737⟩,⟨Z1550,Z6944,Z1550,Z1550⟩,⟨(R Z2588 u116 116),(R Z7492 u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3568⟩,⟨⟨Z914,Z5606,Z914,Z914⟩,⟨Z1848,Z7094,Z1848,Z1848⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7736,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4468,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1203 24),(R Z6606 u104 104),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7251 u10 10) u74 74),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3192⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5065,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1461,(R Z6844 u116 116),Z1461,Z1461⟩,⟨Z2439,(R Z7403 u104 104),Z2439,Z2439⟩,(R Z3316 u120 120)⟩,⟨⟨Z772,(R Z5317 u36 36),Z772,Z772⟩,⟨(R u91 Z1592 91),(R Z6993 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2654 56),(R Z7540 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3619⟩,⟨⟨Z934,(R Z5754 u36 36),Z934,Z934⟩,⟨(R u101 Z1899 101),(R Z7146 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2940 121),Z7766,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3884⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4542,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6723 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R (R Z7279 u10 10) u74 74) u116 116),Z2329,Z2329⟩,Z3210⟩,⟨⟨Z671,Z5089,Z671,Z671⟩,⟨Z1507,Z6875,Z1507,Z1507⟩,⟨Z2464,(R Z7445 u104 104),Z2464,Z2464⟩,Z3378⟩,⟨⟨(R u72 Z805 72),(R Z5376 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1656 u88 88),Z7030,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u56 Z2764 56),(R Z7596 u85 85),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3668⟩,⟨⟨Z1013,(R Z5998 u104 104),Z1013,Z1013⟩,⟨(R u101 Z1996 101),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2975 121),(R Z7805 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4152 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z6034 u10 10) u74 74),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z2009 u104 104),(R (R (R Z7184 u10 10) u74 74) u116 116),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2980 121),(R Z7811 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z247,(R Z4556 u36 36),Z247,Z247⟩,⟨(R Z1330 u10 10),(R Z6744 u116 116),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2351 u38 38),(R (R Z7284 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3239⟩,⟨⟨Z680,Z5099,Z680,Z680⟩,⟨Z1512,Z6882,Z1512,Z1512⟩,⟨(R (R Z2483 u104 104) u108 108),Z7451,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3386⟩,⟨⟨(R u72 Z814 72),Z5382,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7038 u10 10) u74 74),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2788,(R Z7602 u85 85),Z2788,Z2788⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4292,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1106 24),(R (R Z6222 u10 10) u74 74),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2148,(R (R Z7205 u10 10) u74 74),Z2148,Z2148⟩,⟨(R Z3101 u108 108),(R Z7851 u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z334 72),Z4668,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1388 91),Z6770,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2380 u102 102),(R Z7331 u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3270⟩,⟨⟨Z717,Z5140,Z717,Z717⟩,⟨Z1535,(R (R (R Z6913 u10 10) u74 74) u116 116),Z1535,Z1535⟩,⟨Z2558,Z7478,Z2558,Z2558⟩,Z3512⟩,⟨⟨Z894,Z5443,Z894,Z894⟩,⟨(R Z1787 u36 36),(R Z7069 u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2853 u120 120),(R Z7632 u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4384 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1152 24),(R Z6538 u104 104),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2222,(R (R (R Z7226 u10 10) u74 74) u85 85),Z2222,Z2222⟩,Z3158⟩,⟨⟨(R u91 Z546 91),Z4957,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1423 91),(R (R Z6810 u85 85) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,(R (R Z7373 u104 104) u116 116),Z2424,Z2424⟩,Z3296⟩,⟨⟨Z751,Z5191,Z751,Z751⟩,⟨(R u27 Z1560 27),Z6953,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2600,Z7512,Z2600,Z2600⟩,Z3579⟩,⟨⟨Z922,Z5661,Z922,Z922⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z7124 u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u57 Z2915 57),(R Z7745 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4490,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1212 24),(R Z6626 u104 104),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u37 Z2296 37),(R (R Z7259 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3197⟩,⟨⟨Z639,Z5074,Z639,Z639⟩,⟨(R Z1495 u85 85),(R Z6852 u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2444,(R (R Z7415 u85 85) u104 104),Z2444,Z2444⟩,Z3339⟩,⟨⟨Z777,Z5341,Z777,Z777⟩,⟨(R u24 Z1620 24),Z7006,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2700,(R Z7578 u85 85),Z2700,Z2700⟩,Z3637⟩,⟨⟨(R u91 Z971 91),(R Z5780 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,Z7160,Z1958,Z1958⟩,⟨(R u121 Z2945 121),(R Z7775 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1066,(R Z6070 u104 104),Z1066,Z1066⟩,⟨(R u57 Z2067 57),(R (R (R Z7189 u10 10) u74 74) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7815 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4568 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1357 u74 74),(R (R Z6750 u10 10) u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2356,(R (R (R Z7289 u10 10) u74 74) u116 116),Z2356,Z2356⟩,Z3247⟩,⟨⟨Z687,Z5112,Z687,Z687⟩,⟨Z1516,(R Z6893 u104 104),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z7458,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3445⟩,⟨⟨(R u72 Z820 72),Z5394,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1712,(R (R Z7043 u10 10) u74 74),Z1712,Z1712⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R (R Z7608 u85 85) u104 104) u116 116),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1110 24),(R Z6280 u116 116),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7210 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z384 72),Z4684,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z1392 91),(R Z6785 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,Z7352,Z2389,Z2389⟩,(R u56 Z3275 56)⟩,⟨⟨Z721,(R Z5150 u36 36),Z721,Z721⟩,⟨Z1540,Z6921,Z1540,Z1540⟩,⟨Z2563,Z7482,Z2563,Z2563⟩,Z3524⟩,⟨⟨Z904,Z5462,Z904,Z904⟩,⟨Z1801,(R Z7078 u116 116),Z1801,Z1801⟩,⟨Z2858,Z7699,Z2858,Z2858⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4414,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1194,(R Z6556 u116 116),Z1194,Z1194⟩,⟨(R u44 Z2229 44),(R (R Z7242 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3180⟩,⟨⟨(R u91 Z557 91),Z5022,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z6829,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,(R Z7384 u116 116),Z2432,Z2432⟩,Z3303⟩,⟨⟨Z759,Z5236,Z759,Z759⟩,⟨(R u27 Z1572 27),(R (R Z6967 u85 85) u116 116),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2641 u116 116),(R Z7523 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3598⟩,⟨⟨Z927,(R Z5710 u36 36),Z927,Z927⟩,⟨(R u37 Z1881 37),Z7131,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2932 121),(R Z7755 u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4512,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z6676 u116 116),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u101 Z2311 101),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3201⟩,⟨⟨Z644,(R Z5078 u36 36),Z644,Z644⟩,⟨Z1500,(R Z6860 u104 104),Z1500,Z1500⟩,⟨(R u44 Z2448 44),(R Z7421 u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3353⟩,⟨⟨Z783,(R Z5353 u36 36),Z783,Z783⟩,⟨Z1635,(R Z7013 u104 104),Z1635,Z1635⟩,⟨(R u37 Z2720 37),(R Z7586 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3644⟩,⟨⟨Z989,Z5820,Z989,Z989⟩,⟨(R u37 Z1962 37),Z7166,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2950 57),(R Z7787 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4230,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),Z6166,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u121 Z2106 121),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7836,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z290,(R Z4584 u36 36),Z290,Z290⟩,⟨(R u91 Z1379 91),(R (R Z6755 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2365,Z7297,Z2365,Z2365⟩,Z3259⟩,⟨⟨Z700,(R Z5117 u36 36),Z700,Z700⟩,⟨Z1520,(R (R Z6902 u10 10) u74 74),Z1520,Z1520⟩,⟨(R u121 Z2529 121),(R Z7463 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3465⟩,⟨⟨Z830,Z5403,Z830,Z830⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7049 u10 10) u74 74) u116 116),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2811 56),(R Z7618 u85 85),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4342,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z6344,Z1139,Z1139⟩,⟨(R u44 Z2175 44),(R (R Z7214 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4722,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u27 Z1397 27),Z6792,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2402,(R Z7358 u116 116),Z2402,Z2402⟩,(R u56 Z3279 56)⟩,⟨⟨Z726,Z5165,Z726,Z726⟩,⟨Z1546,Z6935,Z1546,Z1546⟩,⟨Z2585,Z7487,Z2585,Z2585⟩,Z3563⟩,⟨⟨Z909,Z5596,Z909,Z909⟩,⟨Z1814,Z7086,Z1814,Z1814⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7721,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4432 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z6588 u116 116),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2236 44),(R (R Z7246 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3186⟩,⟨⟨(R u44 Z583 44),Z5039,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1446,Z6839,Z1446,Z1446⟩,⟨(R u44 Z2436 44),(R Z7394 u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3312 u120 120)⟩,⟨⟨Z768,Z5314,Z768,Z768⟩,⟨(R u91 Z1586 91),Z6986,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2648 56),Z7530,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3614⟩,⟨⟨Z931,Z5750,Z931,Z931⟩,⟨(R u101 Z1895 101),Z7139,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2936 121),(R Z7759 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3881⟩⟩,⟨⟨⟨Z191,Z4526,Z191,Z191⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6712,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2320 101),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3207⟩,⟨⟨Z668,Z5085,Z668,Z668⟩,⟨Z1504,(R Z6870 u116 116),Z1504,Z1504⟩,⟨(R u44 Z2452 44),Z7439,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3373⟩,⟨⟨(R Z801 u8 8),Z5366,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1653 u88 88),(R Z7023 u116 116),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u101 Z2738 101),(R Z7592 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3661⟩,⟨⟨Z1003,Z5854,Z1003,Z1003⟩,⟨(R u37 Z1973 37),Z7171,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2954 57),Z7795,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4258,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R (R Z6194 u10 10) u74 74),Z1100,Z1100⟩,⟨(R u44 Z2118 44),(R (R Z7200 u10 10) u74 74),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u44 Z3072 44),Z7841,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z323 u8 8),Z4648,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1383 91),(R (R (R Z6760 u10 10) u74 74) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2374,Z7309,Z2374,Z2374⟩,Z3265⟩,⟨⟨Z707,Z5127,Z707,Z707⟩,⟨Z1528,(R (R Z6907 u10 10) u74 74),Z1528,Z1528⟩,⟨Z2547,Z7474,Z2547,Z2547⟩,Z3475⟩,⟨⟨(R u65 Z866 65),(R Z5421 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1761 u102 102),(R Z7060 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2847,(R (R Z7627 u85 85) u116 116),Z2847,Z2847⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4360,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z6400,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R (R (R Z7222 u10 10) u74 74) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z455 u74 74),Z4906,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1403 27),Z6805,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2411,(R Z7366 u116 116),Z2411,Z2411⟩,(R u56 Z3284 56)⟩,⟨⟨Z739,Z5177,Z739,Z739⟩,⟨Z1551,(R Z6946 u85 85),Z1551,Z1551⟩,⟨(R Z2590 u116 116),(R (R Z7493 u85 85) u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3570⟩,⟨⟨Z916,Z5607,Z916,Z916⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z7099 u85 85) u104 104),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u56 (R u24 Z2877 24) 56),(R Z7737 u116 116),(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4470,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z6610 u104 104),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2276,(R (R (R Z7253 u10 10) u74 74) u116 116),Z2276,Z2276⟩,Z3193⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5066,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1467,Z6847,Z1467,Z1467⟩,⟨(R u44 Z2440 44),Z7406,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3317⟩,⟨⟨Z773,Z5320,Z773,Z773⟩,⟨(R u91 Z1596 91),(R Z6997 u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2658 56),(R Z7541 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3620⟩,⟨⟨Z935,(R Z5758 u36 36),Z935,Z935⟩,⟨(R u101 Z1901 101),(R Z7147 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2941 121),(R Z7770 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3885⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4544,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6727 u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2342,(R (R Z7280 u10 10) u74 74),Z2342,Z2342⟩,Z3211⟩,⟨⟨Z673,Z5090,Z673,Z673⟩,⟨Z1508,Z6877,Z1508,Z1508⟩,⟨Z2465,Z7447,Z2465,Z2465⟩,Z3380⟩,⟨⟨(R u72 Z808 72),(R Z5377 u36 36),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R Z1657 u88 88),(R Z7031 u116 116),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u56 Z2768 56),(R (R Z7597 u85 85) u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3689⟩,⟨⟨Z1018,(R Z6000 u104 104),Z1018,Z1018⟩,⟨(R u101 Z1997 101),(R (R Z7177 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2976 121),(R Z7806 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4166,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z6050 u85 85),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u56 Z2019 56),(R (R Z7185 u10 10) u74 74),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2981 121),(R (R Z7812 u104 104) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4560 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1351,Z6745,Z1351,Z1351⟩,⟨(R Z2353 u38 38),(R (R Z7286 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3240⟩,⟨⟨Z681,Z5100,Z681,Z681⟩,⟨Z1513,Z6883,Z1513,Z1513⟩,⟨(R Z2485 u104 104),Z7452,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3390⟩,⟨⟨Z815,Z5383,Z815,Z815⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7039 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2797,(R Z7604 u85 85),Z2797,Z2797⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4304,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1107 24),(R (R Z6224 u10 10) u74 74),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2160,(R (R Z7206 u10 10) u74 74),Z2160,Z2160⟩,⟨(R (R Z3102 u108 108) u116 116),Z7852,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z352,Z4672,Z352,Z352⟩,⟨(R u91 Z1389 91),(R Z6771 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2381 u102 102),Z7343,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3271⟩,⟨⟨(R Z718 u74 74),Z5141,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1537,(R (R Z6914 u10 10) u74 74),Z1537,Z1537⟩,⟨Z2560,(R Z7479 u116 116),Z2560,Z2560⟩,Z3517⟩,⟨⟨Z896,Z5447,Z896,Z896⟩,⟨(R Z1788 u36 36),(R Z7074 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2855 u120 120),Z7688,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4398,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),(R Z6539 u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2224 44),(R (R Z7238 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3174⟩,⟨⟨(R u91 Z548 91),Z5005,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1424 91),(R Z6812 u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z7374 u104 104),Z2429,Z2429⟩,Z3297⟩,⟨⟨Z752,Z5196,Z752,Z752⟩,⟨(R u27 Z1565 27),Z6956,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2616,Z7513,Z2616,Z2616⟩,Z3589⟩,⟨⟨Z924,Z5691,Z924,Z924⟩,⟨(R u37 Z1878 37),Z7127,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2929 57),(R Z7746 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4502,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z6627 u104 104),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u101 Z2304 101),(R (R (R Z7261 u10 10) u74 74) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3198⟩,⟨⟨Z640,Z5075,Z640,Z640⟩,⟨Z1496,(R Z6857 u104 104),Z1496,Z1496⟩,⟨Z2445,(R Z7418 u85 85),Z2445,Z2445⟩,Z3341⟩,⟨⟨Z778,(R Z5342 u36 36),Z778,Z778⟩,⟨(R u24 Z1621 24),(R Z7010 u104 104),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u37 Z2710 37),(R Z7579 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3639⟩,⟨⟨(R u91 Z973 91),Z5789,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1959 37),Z7161,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2947 57),Z7782,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4212,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,(R Z6072 u104 104),Z1067,Z1067⟩,⟨(R u121 Z2093 121),(R (R Z7191 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7816 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4572 u36 36),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1358 u74 74),(R (R (R Z6751 u10 10) u74 74) u85 85),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2359,(R (R Z7290 u10 10) u74 74),Z2359,Z2359⟩,Z3251⟩,⟨⟨Z691,Z5113,Z691,Z691⟩,⟨Z1517,(R Z6897 u116 116),Z1517,Z1517⟩,⟨(R u57 Z2499 57),Z7459,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3446⟩,⟨⟨(R u72 Z821 72),Z5400,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1732,(R (R (R Z7045 u10 10) u74 74) u104 104),Z1732,Z1732⟩,⟨(R Z2804 u102 102),(R (R Z7609 u85 85) u104 104),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3746⟩⟩,⟨⟨⟨Z35,Z4326,Z35,Z35⟩,⟨(R u24 Z1111 24),(R Z6318 u104 104),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R (R Z7211 u10 10) u74 74) u116 116),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u72 Z390 72),Z4686,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z1393 91),Z6787,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z7353,Z2392,Z2392⟩,Z3276⟩,⟨⟨(R Z722 u74 74),(R Z5151 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1541,(R Z6924 u104 104),Z1541,Z1541⟩,⟨Z2573,(R Z7484 u116 116),Z2573,Z2573⟩,Z3545⟩,⟨⟨Z905,(R Z5464 u36 36),Z905,Z905⟩,⟨Z1811,Z7079,Z1811,Z1811⟩,⟨(R u56 (R u24 Z2863 24) 56),(R Z7701 u116 116),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4416,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z6570 u104 104),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2230 44),(R (R Z7243 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3181⟩,⟨⟨(R u91 Z558 91),Z5026,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z6830,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z7387,Z2433,Z2433⟩,Z3306⟩,⟨⟨Z760,Z5247,Z760,Z760⟩,⟨(R u91 Z1580 91),(R Z6968 u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2642 u116 116),Z7525,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3602⟩,⟨⟨Z928,Z5729,Z928,Z928⟩,⟨(R u37 Z1885 37),Z7132,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2933 121),Z7756,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4516 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6692 u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3202⟩,⟨⟨Z651,Z5081,Z651,Z651⟩,⟨Z1501,(R Z6861 u104 104),Z1501,Z1501⟩,⟨Z2449,(R Z7422 u85 85),Z2449,Z2449⟩,Z3355⟩,⟨⟨Z784,Z5356,Z784,Z784⟩,⟨Z1642,(R Z7014 u104 104),Z1642,Z1642⟩,⟨(R u101 Z2729 101),(R Z7588 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3645⟩,⟨⟨(R u24 Z995 24),Z5850,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1969 37),(R Z7167 u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2951 57),Z7788,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4244,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1097 24),Z6168,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u121 Z2109 121),(R (R Z7196 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7837 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4588 u36 36),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1380 91),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,(R Z7299 u104 104),Z2367,Z2367⟩,Z3260⟩,⟨⟨Z701,Z5120,Z701,Z701⟩,⟨Z1524,(R (R Z6903 u10 10) u74 74),Z1524,Z1524⟩,⟨(R u121 Z2532 121),(R (R Z7464 u104 104) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3469⟩,⟨⟨(R u1 Z836 1),Z5405,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1737 u38 38),(R (R Z7050 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2813 56),(R (R Z7619 u85 85) u116 116),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4344,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z6348,Z1140,Z1140⟩,⟨Z2207,(R (R (R Z7217 u10 10) u74 74) u85 85),Z2207,Z2207⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4724,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u27 Z1398 27),Z6795,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,(R Z7362 u104 104),Z2403,Z2403⟩,(R u56 Z3281 56)⟩,⟨⟨Z728,Z5171,Z728,Z728⟩,⟨Z1547,(R Z6938 u104 104),Z1547,Z1547⟩,⟨Z2586,Z7488,Z2586,Z2586⟩,Z3564⟩,⟨⟨Z910,Z5600,Z910,Z910⟩,⟨Z1815,(R Z7087 u104 104),Z1815,Z1815⟩,⟨(R u56 (R u24 Z2872 24) 56),(R Z7733 u104 104),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4446,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z6598,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2239 44),(R (R Z7247 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3187⟩,⟨⟨Z596,Z5058,Z596,Z596⟩,⟨Z1447,(R Z6840 u104 104),Z1447,Z1447⟩,⟨Z2437,Z7397,Z2437,Z2437⟩,(R Z3314 u120 120)⟩,⟨⟨Z770,Z5315,Z770,Z770⟩,⟨(R u91 Z1590 91),(R Z6988 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,(R Z7531 u104 104),Z2651,Z2651⟩,Z3615⟩,⟨⟨Z932,Z5751,Z932,Z932⟩,⟨(R u101 Z1896 101),(R Z7141 u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2938 121),(R Z7763 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4528,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6714 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3208⟩,⟨⟨Z669,Z5086,Z669,Z669⟩,⟨Z1505,Z6873,Z1505,Z1505⟩,⟨(R u44 Z2453 44),(R Z7440 u116 116),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3375⟩,⟨⟨(R Z802 u8 8),(R Z5373 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1654 u88 88),Z7026,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u101 Z2740 101),(R (R Z7593 u85 85) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3663⟩,⟨⟨Z1005,Z5872,Z1005,Z1005⟩,⟨(R u37 Z1974 37),(R (R Z7173 u10 10) u74 74),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),(R Z7803 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4272,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1101,Z1101⟩,⟨Z2122,(R (R Z7201 u10 10) u74 74),Z2122,Z2122⟩,⟨Z3074,(R Z7843 u116 116),Z3074,Z3074⟩⟩,⟨⟨(R Z324 u8 8),Z4650,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1384 91),(R (R Z6761 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2376 u102 102),(R Z7312 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u56 Z3266 56)⟩,⟨⟨Z711,Z5131,Z711,Z711⟩,⟨Z1531,(R (R Z6908 u10 10) u74 74),Z1531,Z1531⟩,⟨Z2551,(R Z7475 u116 116),Z2551,Z2551⟩,Z3489⟩,⟨⟨(R u65 Z872 65),Z5431,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1763 u102 102),(R Z7064 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2849,(R (R Z7628 u85 85) u116 116),Z2849,Z2849⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z6406 u85 85),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R (R (R (R Z7223 u10 10) u74 74) u85 85) u116 116),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z518 27),Z4910,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R Z6807 u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2414,Z7367,Z2414,Z2414⟩,Z3291⟩,⟨⟨Z740,Z5180,Z740,Z740⟩,⟨Z1552,Z6949,Z1552,Z1552⟩,⟨(R Z2591 u116 116),(R Z7495 u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3572⟩,⟨⟨Z918,(R Z5608 u36 36),Z918,Z918⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7103 u85 85) u116 116),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R Z7742 u104 104),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1206 24),(R Z6612 u104 104),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2278 37),(R (R Z7254 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3194⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5070,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1470,(R Z6848 u104 104),Z1470,Z1470⟩,⟨(R u44 Z2441 44),Z7408,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3322⟩,⟨⟨Z774,Z5325,Z774,Z774⟩,⟨(R u91 Z1597 91),(R Z7001 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2660 56),(R Z7544 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3632⟩,⟨⟨(R u27 Z945 27),(R Z5765 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),(R (R Z7148 u104 104) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2942 121),(R (R Z7772 u104 104) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3886⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4546,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1307,(R (R Z6731 u10 10) u74 74),Z1307,Z1307⟩,⟨Z2345,(R (R Z7281 u10 10) u74 74),Z2345,Z2345⟩,Z3233⟩,⟨⟨Z674,Z5091,Z674,Z674⟩,⟨Z1509,(R Z6878 u116 116),Z1509,Z1509⟩,⟨Z2471,Z7448,Z2471,Z2471⟩,Z3382⟩,⟨⟨Z809,(R Z5379 u36 36),Z809,Z809⟩,⟨(R Z1658 u88 88),(R Z7032 u116 116),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2778 u38 38),(R Z7599 u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3690⟩,⟨⟨Z1029,(R Z6016 u116 116),Z1029,Z1029⟩,⟨(R u101 Z1998 101),(R (R Z7178 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2977 121),(R Z7807 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4178,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1063,(R Z6052 u85 85),Z1063,Z1063⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7187 u10 10) u74 74),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z7813 u104 104) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4564 u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1355,(R (R Z6748 u10 10) u74 74),Z1355,Z1355⟩,⟨(R Z2354 u38 38),(R (R (R Z7287 u10 10) u74 74) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3245⟩,⟨⟨Z685,Z5101,Z685,Z685⟩,⟨Z1514,(R (R Z6884 u10 10) u74 74),Z1514,Z1514⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7453 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3441⟩,⟨⟨(R u72 Z817 72),Z5387,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7606 u85 85) u104 104),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),(R Z6262 u104 104),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2164 u108 108),(R (R (R Z7207 u10 10) u74 74) u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u72 Z380 72),Z4676,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u91 Z1390 91),(R Z6775 u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z7347,Z2382,Z2382⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z719 u74 74),Z5145,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1538,(R (R Z6915 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2561,Z7480,Z2561,Z2561⟩,Z3519⟩,⟨⟨Z898,Z5452,Z898,Z898⟩,⟨(R Z1789 u36 36),Z7076,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2856 u120 120),Z7691,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3786⟩⟩,⟨⟨⟨Z88,Z4410,Z88,Z88⟩,⟨Z1164,(R Z6553 u116 116),Z1164,Z1164⟩,⟨(R u44 Z2226 44),(R (R Z7239 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3178⟩,⟨⟨(R u91 Z550 91),Z5011,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1425 91),(R (R Z6814 u85 85) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,(R Z7375 u104 104),Z2430,Z2430⟩,Z3300⟩,⟨⟨Z754,Z5210,Z754,Z754⟩,⟨(R u27 Z1570 27),(R (R Z6963 u85 85) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,Z7516,Z2632,Z2632⟩,Z3591⟩,⟨⟨Z925,(R Z5708 u36 36),Z925,Z925⟩,⟨(R u37 Z1879 37),Z7128,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),(R Z7747 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4504,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z6628 u104 104),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u101 Z2307 101),(R (R Z7262 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3199⟩,⟨⟨Z642,Z5076,Z642,Z642⟩,⟨(R Z1498 u85 85),(R Z6858 u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2446 44),(R (R Z7419 u85 85) u116 116),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3351⟩,⟨⟨Z780,Z5345,Z780,Z780⟩,⟨(R u24 Z1626 24),(R Z7011 u104 104),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u37 Z2716 37),(R Z7582 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3641⟩,⟨⟨(R u91 Z977 91),Z5793,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1960 37),Z7162,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2948 57),(R Z7783 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4216 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1068,(R Z6088 u116 116),Z1068,Z1068⟩,⟨(R u121 Z2096 121),(R (R Z7192 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7817 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4578 u36 36),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1377 27),(R (R Z6753 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2361,(R (R Z7291 u10 10) u74 74),Z2361,Z2361⟩,Z3257⟩,⟨⟨(R Z694 u10 10),Z5115,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1518,Z6900,Z1518,Z1518⟩,⟨(R u121 Z2516 121),Z7460,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3456⟩,⟨⟨(R u72 Z823 72),Z5401,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7047 u10 10) u74 74),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7610 u85 85) u104 104),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R Z6320 u104 104),Z1112,Z1112⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7212 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4690,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1394,Z6788,Z1394,Z1394⟩,⟨Z2398,(R Z7354 u104 104),Z2398,Z2398⟩,Z3277⟩,⟨⟨(R Z723 u74 74),(R Z5154 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1543,(R Z6928 u116 116),Z1543,Z1543⟩,⟨Z2574,(R Z7485 u116 116),Z2574,Z2574⟩,Z3547⟩,⟨⟨Z906,Z5587,Z906,Z906⟩,⟨Z1812,Z7080,Z1812,Z1812⟩,⟨(R u56 Z2865 56),Z7702,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4422,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z6572 u104 104),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2233 44),(R (R (R Z7244 u10 10) u74 74) u116 116),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3182⟩,⟨⟨Z560,Z5029,Z560,Z560⟩,⟨(R u91 Z1429 91),Z6833,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R Z7388 u116 116),Z2434,Z2434⟩,Z3309⟩,⟨⟨Z764,Z5252,Z764,Z764⟩,⟨(R u91 Z1584 91),(R Z6970 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2644 u116 116),Z7526,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3603⟩,⟨⟨Z929,Z5736,Z929,Z929⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7133 u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2934 121),Z7757,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4520,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6700 u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7268 u10 10) u74 74) u104 104) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3203⟩,⟨⟨Z665,Z5082,Z665,Z665⟩,⟨Z1502,(R Z6862 u104 104),Z1502,Z1502⟩,⟨Z2450,Z7434,Z2450,Z2450⟩,Z3359⟩,⟨⟨Z787,Z5357,Z787,Z787⟩,⟨Z1648,(R Z7015 u104 104),Z1648,Z1648⟩,⟨(R u101 Z2732 101),(R (R Z7589 u85 85) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3647⟩,⟨⟨(R u24 Z1001 24),Z5851,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1970 37),(R Z7168 u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2952 57),(R Z7793 u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1098 24),(R (R (R Z6181 u10 10) u74 74) u85 85),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2112,(R (R (R Z7198 u10 10) u74 74) u116 116),Z2112,Z2112⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7838 u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z300,Z4598,Z300,Z300⟩,⟨(R u91 Z1381 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2368,(R Z7303 u116 116),Z2368,Z2368⟩,Z3263⟩,⟨⟨Z705,Z5124,Z705,Z705⟩,⟨Z1526,(R (R (R Z6904 u10 10) u74 74) u85 85),Z1526,Z1526⟩,⟨Z2537,(R Z7465 u104 104),Z2537,Z2537⟩,Z3470⟩,⟨⟨(R u1 Z842 1),Z5409,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1752,(R (R Z7051 u10 10) u74 74),Z1752,Z1752⟩,⟨(R u56 Z2815 56),(R Z7621 u85 85),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4346,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,(R Z6350 u85 85),Z1141,Z1141⟩,⟨Z2211,(R (R (R (R Z7219 u10 10) u74 74) u85 85) u104 104),Z2211,Z2211⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z443 65),Z4728,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),(R Z6798 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2404,Z7364,Z2404,Z2404⟩,(R u56 Z3282 56)⟩,⟨⟨Z733,Z5175,Z733,Z733⟩,⟨Z1549,(R Z6942 u116 116),Z1549,Z1549⟩,⟨Z2587,(R Z7491 u85 85),Z2587,Z2587⟩,Z3566⟩,⟨⟨Z913,Z5601,Z913,Z913⟩,⟨Z1817,Z7089,Z1817,Z1817⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7735,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1202 24),Z6600,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2242 44),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3188⟩,⟨⟨Z608,Z5064,Z608,Z608⟩,⟨Z1455,Z6842,Z1455,Z1455⟩,⟨Z2438,Z7400,Z2438,Z2438⟩,(R Z3315 u120 120)⟩,⟨⟨Z771,Z5316,Z771,Z771⟩,⟨(R u91 Z1591 91),Z6992,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2652 56),Z7533,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3616⟩,⟨⟨Z933,Z5752,Z933,Z933⟩,⟨(R u101 Z1898 101),Z7144,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2939 121),(R Z7765 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4530,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6722,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,(R (R Z7278 u10 10) u74 74),Z2325,Z2325⟩,Z3209⟩,⟨⟨Z670,Z5088,Z670,Z670⟩,⟨Z1506,(R Z6874 u116 116),Z1506,Z1506⟩,⟨Z2455,Z7442,Z2455,Z2455⟩,Z3376⟩,⟨⟨(R Z803 u8 8),(R Z5375 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1655,(R Z7027 u116 116),Z1655,Z1655⟩,⟨Z2753,(R Z7595 u85 85),Z2753,Z2753⟩,Z3666⟩,⟨⟨(R u24 Z1008 24),(R (R Z5962 u10 10) u74 74),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1995 101),(R (R Z7174 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2974 121),(R (R Z7804 u104 104) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4276 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R (R (R Z6218 u10 10) u74 74) u116 116),Z1103,Z1103⟩,⟨(R u44 Z2128 44),(R (R (R Z7202 u10 10) u74 74) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7845 u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u72 Z331 72),Z4662,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1385 91),(R (R Z6762 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2377 u102 102),(R (R Z7324 u85 85) u104 104),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3268⟩,⟨⟨Z712,Z5136,Z712,Z712⟩,⟨Z1533,(R (R (R Z6909 u10 10) u74 74) u104 104),Z1533,Z1533⟩,⟨Z2553,Z7476,Z2553,Z2553⟩,Z3491⟩,⟨⟨(R Z878 u85 85),Z5432,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,Z7067,Z1765,Z1765⟩,⟨Z2850,(R (R Z7629 u85 85) u116 116),Z2850,Z2850⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4370,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R (R Z6418 u85 85) u104 104),Z1148,Z1148⟩,⟨(R Z2220 u108 108),(R (R (R Z7224 u10 10) u74 74) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),Z4914,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1421 91),(R Z6808 u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2416,(R Z7371 u104 104),Z2416,Z2416⟩,Z3293⟩,⟨⟨Z747,Z5184,Z747,Z747⟩,⟨(R u27 Z1554 27),Z6950,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2593 u116 116),(R Z7496 u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3574⟩,⟨⟨Z920,Z5636,Z920,Z920⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7106 u85 85),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u56 (R u24 Z2879 24) 56),(R Z7743 u104 104),(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R Z4476 u36 36),Z141,Z141⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z6614 u104 104) u116 116),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u37 Z2285 37),(R (R Z7256 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3195⟩,⟨⟨Z618,Z5072,Z618,Z618⟩,⟨Z1489,Z6850,Z1489,Z1489⟩,⟨(R u44 Z2442 44),Z7409,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3326⟩,⟨⟨Z775,Z5327,Z775,Z775⟩,⟨(R u91 Z1598 91),Z7003,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,(R Z7545 u104 104),Z2662,Z2662⟩,Z3633⟩,⟨⟨(R u27 Z954 27),(R Z5771 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),(R Z7151 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2943 121),(R Z7773 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4050⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4548,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1318,Z6738,Z1318,Z1318⟩,⟨Z2348,(R (R Z7282 u10 10) u74 74),Z2348,Z2348⟩,Z3234⟩,⟨⟨Z675,(R Z5092 u36 36),Z675,Z675⟩,⟨Z1510,(R Z6879 u116 116),Z1510,Z1510⟩,⟨Z2477,(R Z7449 u116 116),Z2477,Z2477⟩,Z3384⟩,⟨⟨(R u72 Z811 72),(R Z5380 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7033 u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2784,(R Z7600 u85 85),Z2784,Z2784⟩,Z3691⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z6026,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1999 101),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2978 121),(R (R Z7808 u104 104) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22861 ok22861)
