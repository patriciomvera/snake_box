import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s37770 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590849) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 1117002668952191000) (lf 1351843) (lf 1351843)) (node (lf 12953575611) (lf 1117010368754810966) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 9445795890026731372552) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 110512261243017) (lf 3211553) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550791341) (lf 1080973872201596956) (lf 12550791341) (lf 12550791341)) (node (lf 647179) (lf 1112479277041090568) (lf 647179) (lf 647179)) (node (lf 1941613) (lf 7674584209669826576410) (lf 1941613) (lf 1941613))) (node (node (lf 14429642887) (lf 3440987) (lf 14429642887) (lf 14429642887)) (node (lf 91882494649641645491191848) (lf 1026930677478359080) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7852499029) (lf 936836688792412192) (lf 7852499029) (lf 7852499029)) (node (lf 141303419117745) (lf 8191147092427720228900) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 121506572230797) (lf 1080987063388209163) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526425) (lf 8855473077860397006892) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 5903588682303826657288) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 9445732873716808532038) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204357) (lf 141304224686305) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 9150593950447406153752) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567473) (lf 1144050658216755320) (lf 70922862567473) (lf 70922862567473)) (node (lf 1053968771944571042) (lf 8707583855704349605900) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 13892968607) (lf 3178801) (lf 13892968607) (lf 13892968607)) (node (lf 33538393350157) (lf 9298239962830412316700) (lf 33538393350157) (lf 33538393350157)) (node (lf 1941709) (lf 1062947927477813256) (lf 1941709) (lf 1941709)) (node (lf 132507057823917) (lf 8707755000186771390490) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 828750302635278472) (lf 3228003) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953460905) (lf 8486511172588747358248) (lf 12953460905) (lf 12953460905)) (node (lf 6510272597) (lf 1112492473865175088) (lf 6510272597) (lf 6510272597)) (node (lf 2023603) (lf 9445669804630327558180) (lf 2023603) (lf 2023603))) (node (node (lf 10551960982613777399830) (lf 9150287705672744402968) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222026805) (lf 1035937877538422836) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 8117261021547782684680) (lf 69825498701855) (lf 69825498701855)) (lf 68726792364093))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 3154452519) (lf 6420223628153316507676) (lf 3154452519) (lf 3154452519)) (node (lf 9445602263833815416992) (lf 9150666042126304673878) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 7305757406889440149516) (lf 1892455) (lf 1892455))) (node (node (lf 14027202701) (lf 3522875) (lf 14027202701) (lf 14027202701)) (node (lf 15906349229) (lf 900814494748737576) (lf 15906349229) (lf 15906349229)) (node (lf 1695943) (lf 891811141905858572) (lf 1695943) (lf 1695943)) (node (lf 8523702375) (lf 6936768493214165762080) (lf 8523702375) (lf 8523702375))) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (node (lf 134702859460773) (lf 9298275998224501112872) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255152219) (lf 936852088599216188) (lf 8255152219) (lf 8255152219)) (node (lf 16712114357) (lf 8117504237917893689392) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749213) (lf 8855193843688383250456) (lf 35736342749213) (lf 35736342749213)) (node (lf 33538661785629) (lf 9298167921729048674362) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194654) (lf 7674584199774221926408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872513900345131228))) (node (node (node (lf 13355901063) (lf 3195157) (lf 13355901063) (lf 13355901063)) (node (lf 3288670245) (lf 7084333436405832597532) (lf 3288670245) (lf 3288670245)) (node (lf 12027664488512300269574) (lf 9372063007504822370404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584129065) (lf 8707854071681992327180) (lf 7584129065) (lf 7584129065))) (node (node (lf 10182836931263069306884) (lf 3342663) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1450159) (lf 8855247895680004816936) (lf 1450159) (lf 1450159)) (node (lf 8855446076609906966728) (lf 792718200235491354) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 925745) (lf 8707755003485306273824) (lf 925745) (lf 925745))) (node (node (lf 51129237069837) (lf 3473791) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564823) (lf 9298023798844391161900) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 1112518863621029958) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 8191291220809935880252) (lf 1056889) (lf 1056889))) (node (node (lf 12953329823) (lf 7896017195049270280216) (lf 12953329823) (lf 12953329823)) (node (lf 139100905971885) (lf 8855446067257749012544) (lf 139100905971885) (lf 139100905971885)) (node (lf 8657838173) (lf 8707709954294892953608) (lf 8657838173) (lf 8657838173)) (lf 9445881521099733975230)))) (node (node (node (node (lf 548869) (lf 70926621089857) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 1080987069293920352) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564941984) (lf 6936669403027247153164) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155085) (lf 3326241) (lf 1155085) (lf 1155085)) (node (lf 15772016803) (lf 8855392004271011168284) (lf 15772016803) (lf 15772016803)) (node (lf 12175328519692063621130) (lf 846751504722788360) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788193594314408036) (lf 7305703371390492999706) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 204823) (lf 3244381) (lf 204823) (lf 204823)) (node (lf 11216124835161333661736) (lf 1135017068535447592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1761367) (lf 1062947929088426016) (lf 1761367) (lf 1761367)) (node (lf 1153054011597390000) (lf 7674692301558441803812) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 121508719763613) (lf 6198808653873847435288) (lf 121508719763613) (lf 121508719763613)) (node (lf 16711622809) (lf 9298239971626505338924) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 7305541231908302716936) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 9445723872015111913552) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 141303956250817) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 8855464059666025971736) (lf 95119098552453) (lf 95119098552453)) (node (lf 96716463925156082222497824) (lf 8412724220483030745172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 59930162520101) (lf 7674584201973245181964) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1450125) (lf 3375413) (lf 1450125) (lf 1450125)) (node (lf 59927477723173) (lf 8265006123018195828766) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480269) (lf 720652909616037900) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 9445669799132769419290) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 50031738740763) (lf 3178861) (lf 50031738740763) (lf 50031738740763)) (node (lf 434227) (lf 9371954888128416448552) (lf 434227) (lf 434227)) (node (lf 6510272537) (lf 936847140595564592) (lf 6510272537) (lf 6510272537)) (node (lf 1859795) (lf 9445795905419894161444) (lf 1859795) (lf 1859795))) (node (node (lf 10805829783) (lf 8855148807692109463576) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504365) (lf 8265105214304626065460) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 6051252706886319079432) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180253))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1543577607) (lf 1543577607)) (node (lf 11342766215) (lf 7822176177757792567324) (lf 11342766215) (lf 11342766215)) (node (lf 15369674953) (lf 9298185957018279116896) (lf 15369674953) (lf 15369674953)) (node (lf 135255434215622) (lf 8707709956493916209164) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 188435) (lf 3375425) (lf 188435) (lf 188435)) (node (lf 130304812916909) (lf 8486276985408123666472) (lf 130304812916909) (lf 130304812916909)) (node (lf 184724396580942) (lf 936847138179645452) (lf 184724396580942) (lf 184724396580942)) (node (lf 8523472943) (lf 8191147090228696973344) (lf 8523472943) (lf 8523472943))) (node (node (lf 981886983952629915) (lf 3539315) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1098979476296319140) (lf 7084360466799689891884) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107586587) (lf 1112511166368432188) (lf 6107586587) (lf 6107586587)) (node (lf 16443547861) (lf 8191345257408394657840) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293663) (lf 7084324427007554584600) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714816837451367415836) (lf 1117002671636545600) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 9445471630853560107016) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700))) (node (node (node (lf 9740061028098481635332) (lf 3326229) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3288670217) (lf 7822230220953321111580) (lf 3288670217) (lf 3288670217)) (node (lf 127008023044231) (lf 135803645329459) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445350457384) (lf 9445795892225754628108) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 10182981059645553131524) (lf 3260747) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1564847) (lf 8412553059507934543912) (lf 1564847) (lf 1564847)) (node (lf 14430150867) (lf 806234503990509600) (lf 14430150867) (lf 14430150867)) (node (lf 8657969261) (lf 8707800039481580060704) (lf 8657969261) (lf 8657969261))) (node (node (lf 6241394717) (lf 1008889885857349643) (lf 6241394717) (lf 6241394717)) (node (lf 2023575) (lf 7896161321232462676012) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 1112510068198965328) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905708437688) (lf 8707854098070271393852) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 123705863938201) (lf 8264979098121896673304) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697964) (lf 8855464081656258527296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010313249) (lf 8191246156226359771144) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841401)))) (node (node (node (node (lf 548871) (lf 141304359002361) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 8265105198911463276568) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1080989268317175908) (lf 17114325167) (lf 17114325167)) (node (lf 6778806307) (lf 8191048000041778364428) (lf 6778806307) (lf 6778806307))) (node (node (lf 9887652997285959254020) (lf 3260709) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128654538801314) (lf 8412724189696705167388) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794255) (lf 1112497968739041288) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314358828) (lf 8707655920994969059354) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 204809) (lf 3162463) (lf 204809) (lf 204809)) (node (lf 12953460911) (lf 8486457129393218813992) (lf 12953460911) (lf 12953460911)) (node (lf 122609976631495) (lf 846775147242684452) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 9445579732637779984420) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853224602) (lf 7084252369413516525592) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 105016045559963) (lf 9372062977818008420398) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265136760400524181660) (lf 8707493781512778776584) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727732019293) (lf 8707863122861712195676) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 73733) (lf 9482770506747171700928) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 9298239960631389061144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744829) (lf 8855473099850629562452) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676963) (lf 9445471633052583362572) (lf 15906676963) (lf 15906676963))) (node (node (lf 1712265) (lf 3359031) (lf 1712265) (lf 1712265)) (node (lf 11879686309) (lf 9150539910550412492830) (lf 11879686309) (lf 11879686309)) (node (lf 663631) (lf 806234502648332300) (lf 663631) (lf 663631)) (node (lf 9298240007368015970476) (lf 6493992592248802672672) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 85232590957988797898440714) (lf 3309933) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1532083) (lf 9298185926231953539112) (lf 1532083) (lf 1532083)) (node (lf 8120868889) (lf 1112511165563125808) (lf 8120868889) (lf 8120868889)) (node (lf 8389599349) (lf 8191201142220318539824) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579287) (lf 6862945483724127797272) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 9298167918430513791028) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424395685918) (lf 7674566185375712411656) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224719069))) (node (node (node (lf 4765048839) (lf 3326217) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 8855193845887406506012) (lf 15503581351) (lf 15503581351)) (node (lf 15369674885) (lf 9372026976508780085344) (lf 15369674885) (lf 15369674885)) (node (lf 1108012517094375590) (lf 8191246158425383026700) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403111059) (lf 3506497) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 8264925063722461151272) (lf 130304812884109) (lf 130304812884109)) (node (lf 184725470445649) (lf 999876089398845452) (lf 184725470445649) (lf 184725470445649)) (node (lf 13503584177087937364014) (lf 7674692299359418548256) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (node (lf 1564857) (lf 9297969755648862617644) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 1153057306910392380) (lf 14832853203) (lf 14832853203)) (node (lf 1040503) (lf 9445732861622180626480) (lf 1040503) (lf 1040503))) (node (node (lf 10625756950164884652056) (lf 8264916047727113371672) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021045) (lf 8855392024062220468288) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051105) (lf 8117360100739585015816) (lf 53332690051105) (lf 53332690051105)) (lf 8523833439))) (node (node (node (lf 1188972293469052932) (lf 3244315) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 101716705222821) (lf 7084387479601361141788) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575462789254) (lf 1112466082901360648) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893035) (lf 7305631313796454940698) (lf 893035) (lf 893035))) (node (node (lf 10268893331) (lf 3211601) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688749) (lf 7896071247040891846696) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 792721503333777440) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 9445723845626832846880) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 4093878285) (lf 1080949679992627228) (lf 4093878285) (lf 4093878285)) (node (lf 3825639465) (lf 9150548925446248644652) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 1112511167710609488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 9445795918614033694780) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953329817) (lf 7896071238244798824472) (lf 12953329817) (lf 12953329817)) (node (lf 9298023808193998979228) (lf 9372026958916594040896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010214945) (lf 8191291192222633558024) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808625)))) (node (node (node (node (lf 548883) (lf 141304358904001) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 9371909843336049639448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356162593) (lf 1117019164847833190) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 7305631306099873546252) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433735) (lf 3408175) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 9298185919634883772444) (lf 1417261) (lf 1417261)) (node (lf 1712333) (lf 1112503466297262088) (lf 1712333) (lf 1712333)) (node (lf 139104127639781) (lf 8707709964190497603610) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 828750302635278472) (lf 3318163) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030833321) (lf 8265105207707556298792) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108007568553951430) (lf 1062947929356861476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007219) (lf 8707755005684329529380) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121435) (lf 8264843990133075312664) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325083) (lf 7896071253637961613364) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976408625308) (lf 6493947543058389352456) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889492541))) (node (node (node (lf 303109) (lf 9482761497348356702400) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 7084261378811794538524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 9150593984532266614870) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134706081079461) (lf 8117360102938608271372) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10805682313) (lf 3359035) (lf 10805682313) (lf 10805682313)) (node (lf 12684992677) (lf 9372026940224896368670) (lf 12684992677) (lf 12684992677)) (node (lf 14027448519) (lf 792710508217499660) (lf 14027448519) (lf 14027448519)) (node (lf 8523751531) (lf 8117306070738196004896) (lf 8523751531) (lf 8523751531))) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639461) (lf 9371981909726180720680) (lf 3825639461) (lf 3825639461)) (node (lf 1549304248956256280) (lf 1153019922709741616) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 7852433461) (lf 8117459201921619902512) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966841503) (lf 7895963151853741735960) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311925) (lf 9372026952319524274228) (lf 68723839311925) (lf 68723839311925)) (node (lf 122610245099679) (lf 9445453616455050592264) (lf 122610245099679) (lf 122610245099679)) (lf 139104664527069))) (node (node (node (lf 13355786375) (lf 3260685) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 6641602571436743295004) (lf 26940786663433) (lf 26940786663433)) (node (lf 125358554284164) (lf 8855473108646722584676) (lf 125358554284164) (lf 125358554284164)) (node (lf 8121098343) (lf 8191291194421656813580) (lf 8121098343) (lf 8121098343))) (node (node (lf 3556974611) (lf 3211591) (lf 3556974611) (lf 3556974611)) (node (lf 4228259887) (lf 7822230227550390878248) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353737) (lf 806232304564568090) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194641) (lf 9445579730438756728864) (lf 7584194641) (lf 7584194641))) (node (node (lf 1946378253) (lf 3539325) (lf 1946378253) (lf 1946378253)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 1112503470458011718) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 8191246184813662093372) (lf 2023655) (lf 2023655))) (node (node (lf 10625756967207516209176) (lf 6862972505321892069400) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557138589) (lf 9150548936441364922432) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010329681) (lf 7305757404690416893960) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985919))) (node (node (node (lf 110511187370117) (lf 3408159) (lf 110511187370117) (lf 110511187370117)) (node (lf 792726454291169416) (lf 8265006121918684200988) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027399305) (lf 1112473779482869768) (lf 14027399305) (lf 14027399305)) (node (lf 16846266603) (lf 9445453626350655242266) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3342673) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 9150449844055423057960) (lf 35737416605737) (lf 35737416605737)) (node (lf 696403) (lf 891800691847618592) (lf 696403) (lf 696403)) (node (lf 70926083956785) (lf 6936768495413189017636) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88521223397517) (lf 1008900880973979692) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 8486529189186280128556) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 1153057308252569680) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255135803) (lf 9445669823322025230406) (lf 8255135803) (lf 8255135803))) (node (node (lf 8265006124671624773784) (lf 1008916277895102488) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4228341807) (lf 1008923977697722454) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490641) (lf 8707854069482969071624) (lf 141302345490641) (lf 141302345490641)) (lf 70927023743041))))) (node (node (node (node (node (lf 90117) (lf 70926889525345) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 1135017067461705752) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 1144031966519083094) (lf 12953575599) (lf 12953575599)) (node (lf 141302345375905) (lf 5903651734897633214476) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7379454317793297612932) (lf 3244321) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772016813) (lf 1117002669220626460) (lf 15772016813) (lf 15772016813)) (node (lf 745539) (lf 806241099449761800) (lf 745539) (lf 745539)) (node (lf 59930565189677) (lf 8117306067439661121562) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7895918115861830975622) (lf 3490139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11216124826914795126824) (lf 1035937876733116456) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832804051) (lf 936847139521822752) (lf 14832804051) (lf 14832804051)) (node (lf 140753663525072) (lf 8707655926492527198244) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 121508719730843) (lf 1080987063388209219) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711688377) (lf 9150620983040286703660) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 6051162634893771505672) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816747) (lf 9445795924111591833670) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1335429) (lf 141304224686273) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 9298167903037351002136) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567457) (lf 1144052857240010876) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876069) (lf 9445453618654073847820) (lf 1876069) (lf 1876069))) (node (node (lf 113261375897734) (lf 3211569) (lf 113261375897734) (lf 113261375897734)) (node (lf 59927477755949) (lf 9372062967922403770396) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679501) (lf 1112518859460280328) (lf 1679501) (lf 1679501)) (node (lf 139104396091597) (lf 8117504225823265783834) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101165808427144) (lf 3178857) (lf 101165808427144) (lf 101165808427144)) (node (lf 16174686377) (lf 8855446054063609479208) (lf 16174686377) (lf 16174686377)) (node (lf 8120885333) (lf 891811144321777712) (lf 8120885333) (lf 8120885333)) (node (lf 2056419) (lf 8707854084876131860516) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615255) (lf 9371648634557661675544) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026797) (lf 1080973873812209716) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451415) (lf 8191047997842755108872) (lf 69825364451415) (lf 69825364451415)) (lf 114852675792889672658419772))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 3154436131) (lf 6641584557038233780252) (lf 3154436131) (lf 3154436131)) (node (lf 581699) (lf 9372026971011221946454) (lf 581699) (lf 581699)) (node (lf 6913024071) (lf 7674692288364302270476) (lf 6913024071) (lf 6913024071))) (node (node (lf 11879587977) (lf 3277117) (lf 11879587977) (lf 11879587977)) (node (lf 15906218125) (lf 7895981175048344272936) (lf 15906218125) (lf 15906218125)) (node (lf 1827023) (lf 891789700019830796) (lf 1827023) (lf 1827023)) (node (lf 7181492271) (lf 7305703374689027883040) (lf 7181492271) (lf 7181492271))) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 9372062974519473537064) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6241869851) (lf 936852084572684348) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 8191291214212866113584) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793629) (lf 9150341748868272947224) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810925) (lf 1008916280579457088) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161129118) (lf 8117306057544056471560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196))) (node (node (node (lf 13356032135) (lf 3227925) (lf 13356032135) (lf 13356032135)) (node (lf 3825541157) (lf 8855220867485170778140) (lf 3825541157) (lf 3825541157)) (node (lf 12027736546106338197510) (lf 9372081021903331885156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8120999977) (lf 9445723834631716569100) (lf 8120999977) (lf 8120999977))) (node (node (lf 10182981046451145162756) (lf 3162443) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11879702695) (lf 9150395800859894513704) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 806241100657721370) (lf 1728595) (lf 1728595)) (node (lf 8657969233) (lf 9445624766435030515744) (lf 8657969233) (lf 8657969233))) (node (node (lf 51131384569883) (lf 3539327) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023615) (lf 9371810775139363586092) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 990906273405468723) (lf 1810525) (lf 1810525)) (node (lf 140754200477940) (lf 8707800054874742849596) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 15100813471) (lf 8264952076524132401176) (lf 15100813471) (lf 15100813471)) (node (lf 139100905971869) (lf 9150593972437638709312) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510321697) (lf 9445579717244617195528) (lf 6510321697) (lf 6510321697)) (lf 1153061708849987774)))) (node (node (node (node (lf 90119) (lf 70926620958785) (lf 90119) (lf 90119)) (node (lf 55528088969251) (lf 8412670144302153367576) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 1117015866312949856) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005126304) (lf 7305604284502109274124) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1206980094170578948) (lf 3457315) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15772115119) (lf 8265105201110486532124) (lf 15772115119) (lf 15772115119)) (node (lf 1695949) (lf 1112492471180820488) (lf 1695949) (lf 1695949)) (node (lf 13429734148749317144620) (lf 7674638252865355120666) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2214797321) (lf 3277149) (lf 2214797321) (lf 2214797321)) (node (lf 11879702701) (lf 1144024267790204968) (lf 11879702701) (lf 11879702701)) (node (lf 5839151175) (lf 1112518861070893088) (lf 5839151175) (lf 5839151175)) (node (lf 140753663295664) (lf 8117414159328276348964) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 121508719730829) (lf 6346382606463792283672) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 9372026947921477763116) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 7674476113383164837896) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 8707863116264642429008) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 89070240841860) (lf 141303956119745) (lf 89070240841860) (lf 89070240841860)) (node (lf 125905692598437) (lf 8855473066865280729112) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 8855446078252865290324) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 8117306059743079727116) (lf 7852630117) (lf 7852630117))) (node (node (lf 1712269) (lf 3391797) (lf 1712269) (lf 1712269)) (node (lf 59926403915789) (lf 1080973872335814686) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 806232303625043980) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 8707854079378573721626) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85231410240267290920763402) (lf 3195245) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483379) (lf 8486529186987256873000) (lf 483379) (lf 483379)) (node (lf 8120885273) (lf 1112503468981616688) (lf 8120885273) (lf 8120885273)) (node (lf 1859763) (lf 7305757426680649449520) (lf 1859763) (lf 1859763))) (node (node (lf 12819112095) (lf 6346436649659320827928) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504349) (lf 8855401024664405458996) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 6493974564656153624584) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180221))) (node (node (node (lf 2617319431) (lf 3227913) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 7895963154052764991516) (lf 15503532199) (lf 15503532199)) (node (lf 14295834757) (lf 8855473106447699329120) (lf 14295834757) (lf 14295834757)) (node (lf 135255434215590) (lf 9445579719443640451084) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 221203) (lf 3408193) (lf 221203) (lf 221203)) (node (lf 103915460010125) (lf 8855211866882985787432) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470322766) (lf 936825696293617676) (lf 184725470322766) (lf 184725470322766)) (node (lf 13503584177088205996110) (lf 8707655924293503942688) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 981886983818403986) (lf 3252619) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1098981675319574692) (lf 7896017206044386557996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8255135771) (lf 1062952878165819452) (lf 8255135771) (lf 8255135771)) (node (lf 16443547829) (lf 8707854091473201627184) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342732825) (lf 900814493674995736) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187741) (lf 1144024269400817728) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 6936768480020026228744) (lf 6510338141) (lf 6510338141)) (lf 9445872510601273245884))) (node (node (node (lf 1188963496369373188) (lf 3326231) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3825541129) (lf 8264952078723155656732) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575865450695) (lf 630578718045208584) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1621361844068073512) (lf 6051252716781923729434) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 10182981059645553180676) (lf 3293515) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1450033) (lf 8855274917277769089064) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1112479278651703328) (lf 14698586323) (lf 14698586323)) (node (lf 7584194641) (lf 9445669802431304302624) (lf 7584194641) (lf 7584194641))) (node (node (lf 33537319477261) (lf 1008889885857701912) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 8265096202707324796972) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 999913472794427443) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754200477880) (lf 9445723861019995635772) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12953329821) (lf 8855274908481676066840) (lf 12953329821) (lf 12953329821)) (node (lf 9298023808194401697948) (lf 8855473088855513284672) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838161) (lf 8707754990291166740488) (lf 8657838161) (lf 8657838161)) (lf 70927023841393)))) (node (node (node (node (lf 155659) (lf 141304359002353) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 8855401009271242670104) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 1117018065336205412) (lf 17114325151) (lf 17114325151)) (node (lf 106993846205060452603936802) (lf 6051252709085342334988) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 11611119757) (lf 3309861) (lf 11611119757) (lf 11611119757)) (node (lf 128655344124076) (lf 8486511165991677591580) (lf 128655344124076) (lf 128655344124076)) (node (lf 1925327) (lf 936823494652878856) (lf 1925327) (lf 1925327)) (node (lf 132507057873125) (lf 9445525683944693301274) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 466969) (lf 3211615) (lf 466969) (lf 466969)) (node (lf 132504104607919) (lf 8855392010868080934952) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631447) (lf 891811143516471332) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 7674737337554715590692) (lf 2056437) (lf 2056437))) (node (node (lf 8117414157133615939724) (lf 900805697581842456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107355) (lf 7084387492795500675124) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344028) (lf 9445363544462503018504) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727732019261) (lf 9445732885811436437596) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 2483101701) (lf 9482770506747171569856) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 9372026936926361485336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557105825) (lf 9150666041026793046100) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 6936768482219049484300) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1450145) (lf 3408183) (lf 1450145) (lf 1450145)) (node (lf 12685025453) (lf 8265105202209998159902) (lf 12685025453) (lf 12685025453)) (node (lf 6375989319) (lf 1112479277309526028) (lf 6375989319) (lf 6375989319)) (node (lf 9298226494919463764140) (lf 6936714450018637217824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 85232590957989897410068490) (lf 3342701) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1466531) (lf 8855473075661373751336) (lf 1466531) (lf 1466531)) (node (lf 8120967193) (lf 1062946276330856496) (lf 8120967193) (lf 8120967193)) (node (lf 8121131061) (lf 8707709976285125509168) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819095707) (lf 7084306412609045069848) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860061) (lf 8855473082258443518004) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195735) (lf 8117288043145546956808) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653533))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 15503515783) (lf 9150341751067296202780) (lf 15503515783) (lf 15503515783)) (node (lf 125358554317000) (lf 9298276029010826690656) (lf 125358554317000) (lf 125358554317000)) (node (lf 7584145509) (lf 8707754992490189996044) (lf 7584145509) (lf 7584145509))) (node (node (lf 14161207443) (lf 3522881) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 6862999535715749363752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948559) (lf 1112511163147206668) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 8117414157129253093408) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 3375485) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 7084387488397454164012) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 936857579513495603) (lf 16846135515) (lf 16846135515)) (node (lf 974951) (lf 9445795912016963928112) (lf 974951) (lf 974951))) (node (node (lf 87046201075363972919820312) (lf 8486276976612030644248) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399599773) (lf 8265105220901695832128) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338129) (lf 8191147077034557440008) (lf 6510338129) (lf 6510338129)) (lf 8523604031))) (node (node (node (lf 11342520455) (lf 3277083) (lf 11342520455) (lf 11342520455)) (node (lf 101716168319113) (lf 8264979100320919928860) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575865442438) (lf 693629112828510216) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8255283307) (lf 7674566195271317061658) (lf 8255283307) (lf 8255283307))) (node (node (lf 10671562903) (lf 3244369) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 8265006128515753967656) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569875) (lf 1112485875721568288) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 8707863089876363362336) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6241361933) (lf 774711499381112872) (lf 6241361933) (lf 6241361933)) (node (lf 4362543145) (lf 8486511174787770613804) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 1062963873282097232) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833435) (lf 8117504250012521594950) (lf 8523833435) (lf 8523833435))) (node (node (lf 15100813465) (lf 8265006119719660945432) (lf 15100813465) (lf 15100813465)) (node (lf 4362592303) (lf 9372062987713613070400) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212113) (lf 8707800026287440527368) (lf 123710025212113) (lf 123710025212113)) (lf 70927023808609)))) (node (node (node (node (lf 548899) (lf 141304358772929) (lf 548899) (lf 548899)) (node (lf 88255274414894044227608610) (lf 8412724187497681911832) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862583841) (lf 1117024662405972080) (lf 70922862583841) (lf 70922862583841)) (node (lf 15772475619) (lf 7674566187574735667212) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433759) (lf 3440943) (lf 1433759) (lf 1433759)) (node (lf 33538393350181) (lf 8855473069064303984668) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832771277) (lf 1112510063367127048) (lf 14832771277) (lf 14832771277)) (node (lf 130307900350637) (lf 7674737332057157451802) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 87971199107208) (lf 3342687) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953460909) (lf 8486466136592473571368) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568553951382) (lf 1112518861339328548) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 8117504231320823922724) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 8412417942723020161048) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845856923) (lf 8265006135112823734324) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 6936669400828223897608) (lf 1826911) (lf 1826911)) (lf 70926889361469))) (node (node (node (lf 9463472261) (lf 3162371) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 7895918118056491204636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545776) (lf 8855464093750886432854) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676901) (lf 8191147079233580695564) (lf 15906676901) (lf 15906676901))) (node (node (lf 14026907785) (lf 3391803) (lf 14026907785) (lf 14026907785)) (node (lf 11611185293) (lf 6420241649148895789096) (lf 11611185293) (lf 11611185293)) (node (lf 14966989007) (lf 1112485874379390988) (lf 14966989007) (lf 14966989007)) (node (lf 7584178223) (lf 8191093047033168429088) (lf 7584178223) (lf 7584178223))) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074917) (lf 9150666016837537234984) (lf 4094074917) (lf 4094074917)) (node (lf 1794139) (lf 1153057306105086000) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 8191246178216592326704) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843104918) (lf 8264898033328603856920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 7896071256936496496698) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 6493992579054663139336) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527037))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 6862963500321660567580) (lf 3288670247) (lf 3288670247)) (node (lf 125358554316932) (lf 9150621013826612281444) (lf 125358554316932) (lf 125358554316932)) (node (lf 7584145449) (lf 8707800028486463782924) (lf 7584145449) (lf 7584145449))) (node (node (lf 5704491033) (lf 3227975) (lf 5704491033) (lf 5704491033)) (node (lf 1360121175547961382) (lf 8264952085320225423400) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 15101206729) (lf 1112477079225761818) (lf 15101206729) (lf 15101206729)) (node (lf 7584194609) (lf 7674737335355692335136) (lf 7584194609) (lf 7584194609))) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (node (lf 1466535) (lf 8265006130714777223212) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 999907980940656710) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 8707755018878469062716) (lf 2023639) (lf 2023639))) (node (node (lf 88521357631641) (lf 8264925054926368129048) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 9298122889031309770816) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332689952801) (lf 7674692286165279014920) (lf 53332689952801) (lf 53332689952801)) (lf 141304358756543))) (node (node (node (lf 11342651529) (lf 3440927) (lf 11342651529) (lf 11342651529)) (node (lf 828755251310133384) (lf 8486367050803601473564) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114362699792520) (lf 806232303356608520) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941739) (lf 6493992588950267789338) (lf 1941739) (lf 1941739))) (node (node (lf 14429642899) (lf 3195219) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446957) (lf 9298023796645367906344) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241820755) (lf 891811143248035872) (lf 6241820755) (lf 6241820755)) (node (lf 141303419347153) (lf 7305703376888051138596) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 103914654638235) (lf 1080958476085461003) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 8855464070661142249516) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 1112518865231642718) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114833147) (lf 8191345269503022563398) (lf 17114833147) (lf 17114833147))) (node (node (lf 1335331) (lf 1026930676404617240) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 1026938376207237206) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490593) (lf 9445723832432693313544) (lf 141302345490593) (lf 141302345490593)) (lf 70927023611969))))) (node (node (node (node (node (lf 155653) (lf 70926889525313) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 1144024266716463128) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 1026943873765376096) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 6051225687487578062860) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 106507) (lf 3277089) (lf 106507) (lf 106507)) (node (lf 12550774947) (lf 1144024266984898588) (lf 12550774947) (lf 12550774947)) (node (lf 876611) (lf 1112485874110955528) (lf 876611) (lf 876611)) (node (lf 62129722662957) (lf 8707601877799440515098) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1253401) (lf 3178845) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 1080973873006903336) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16443482325) (lf 936836691409895456) (lf 16443482325) (lf 16443482325)) (node (lf 140753663525040) (lf 9445525689442251440164) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 103914654638221) (lf 1144046255204073539) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416524441) (lf 9371981911925203976236) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 6493884492663606050824) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816731) (lf 8191345275000580702288) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1204359) (lf 141304224555201) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 9371954879332323426328) (lf 125905424130211) (lf 125905424130211)) (node (lf 35737953509409) (lf 8265105231896812109908) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693667) (lf 6493992581253686394892) (lf 7315693667) (lf 7315693667))) (node (node (lf 1155209) (lf 3244337) (lf 1155209) (lf 1155209)) (node (lf 59926672416781) (lf 8264898036627138740254) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 693631311851765772) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 8191291202118238208026) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1269787) (lf 3228009) (lf 1269787) (lf 1269787)) (node (lf 16174817457) (lf 9150593959243499175976) (lf 16174817457) (lf 16174817457)) (node (lf 5839167513) (lf 891809491229130800) (lf 5839167513) (lf 5839167513)) (node (lf 2056403) (lf 8707863092075386617892) (lf 2056403) (lf 2056403))) (node (node (lf 10805829787) (lf 900806797093486616) (lf 10805829787) (lf 10805829787)) (node (lf 35738222026781) (lf 1144024268595511348) (lf 35738222026781) (lf 35738222026781)) (node (lf 52232909938719) (lf 8707556831907562078216) (lf 52232909938719) (lf 52232909938719)) (lf 114852675792889672658288700))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 7084306414808068325404) (lf 11342766243) (lf 11342766243)) (node (lf 680003) (lf 8855464099248444571744) (lf 680003) (lf 680003)) (node (lf 843847) (lf 8117414146134136815628) (lf 843847) (lf 843847))) (node (node (lf 936845490254872712) (lf 3309885) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 103915728511141) (lf 8264916056523206393896) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1112497969007476748) (lf 1712209) (lf 1712209)) (node (lf 8523702319) (lf 7674638256163890004000) (lf 8523702319) (lf 8523702319))) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002857885867424759972) (lf 9372080988917983051816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255168603) (lf 1112503469786923068) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 8707800048277673082928) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749209) (lf 9297915701458217795608) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810909) (lf 1035937878343729216) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 8191093033839028895752) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124))) (node (node (node (lf 1122313) (lf 3277077) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 6862999529118679597084) (lf 2751766537) (lf 2751766537)) (node (lf 127008023060679) (lf 9150666050922397696102) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121098281) (lf 8707863078881247084556) (lf 8121098281) (lf 8121098281))) (node (node (lf 10182981059645553180690) (lf 3195211) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12819243183) (lf 9297969753449839362088) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 936847139119169562) (lf 6107619411) (lf 6107619411)) (node (lf 8657969201) (lf 8117504229121800667168) (lf 8657969201) (lf 8657969201))) (node (node (lf 2214830093) (lf 3309953) (lf 2214830093) (lf 2214830093)) (node (lf 1368215) (lf 1035937877001551916) (lf 1368215) (lf 1368215)) (node (lf 68725987057755) (lf 990906279244038224) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 9445669817824467091516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123708011454623) (lf 8855247886883911794712) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905906333) (lf 9298167925027583557696) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 7674737322161552801800) (lf 70925010313297) (lf 70925010313297)) (lf 1148555360443547838)))) (node (node (node (node (lf 155655) (lf 70926084087873) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 8855392002071987912728) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 1144037464077221984) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564843680) (lf 7674539165976971395084) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1206988890263601156) (lf 3195173) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15772115107) (lf 8855401011470265925660) (lf 15772115107) (lf 15772115107)) (node (lf 1794253) (lf 891811141637423112) (lf 1794253) (lf 1794253)) (node (lf 13429788193594314407980) (lf 8117360110635189665818) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 270361) (lf 3293533) (lf 270361) (lf 270361)) (node (lf 11879702697) (lf 7896161319033439420456) (lf 11879702697) (lf 11879702697)) (node (lf 6376054855) (lf 806241101328810020) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011597390000) (lf 8191201135623248773156) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 846764701413228684) (lf 6420169582758764707864) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11585104751533025091634) (lf 8265006131814288850990) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053652125) (lf 8117197971152999383048) (lf 139103053652125) (lf 139103053652125)) (node (lf 9372081034554964132026) (lf 9445732879214366670928) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1089541) (lf 141303419248833) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 9150620972045170425880) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 9150593983432754987092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 8191093036038052151308) (lf 7315693605) (lf 7315693605))) (node (node (lf 1319049) (lf 3424565) (lf 1319049) (lf 1319049)) (node (lf 59927477723149) (lf 1144024267119116318) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465223) (lf 720652914179440652) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 8707863086577828479002) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85232590831888008332066826) (lf 3244397) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417811) (lf 8855464068462118993960) (lf 417811) (lf 417811)) (node (lf 8120967253) (lf 990890336124108848) (lf 8120967253) (lf 8120967253)) (node (lf 1728691) (lf 7674692308155511570480) (lf 1728691) (lf 1728691))) (node (node (lf 14966595743) (lf 6420223625954293252120) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860085) (lf 9371909858729212428340) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 6936696422425988169736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067049149))) (node (node (node (lf 4764803079) (lf 3260681) (lf 4764803079) (lf 4764803079)) (node (lf 11745419427) (lf 8264898035527627112476) (lf 11745419427) (lf 11745419427)) (node (lf 15369576581) (lf 9150666047623862812768) (lf 15369576581) (lf 15369576581)) (node (lf 1108012517094375590) (lf 7674737324360576057356) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 679955) (lf 3440961) (lf 679955) (lf 679955)) (node (lf 130304812884133) (lf 9150359772062875484200) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 1112503466565697548) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13503521123394619293742) (lf 9445525687243228184608) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 981886983952621714) (lf 3449251) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123072213014) (lf 8264952087519248678956) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 104576584825608357357961242) (lf 1112518862949941308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443416757) (lf 9445723854422925869104) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293657) (lf 7822194189957278826520) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472891) (lf 7896161332227578953792) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332690051153) (lf 7305703361494888349704) (lf 53332690051153) (lf 53332690051153)) (lf 2089087))) (node (node (node (lf 1188972292462395396) (lf 3162395) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318121824421) (lf 8855247889082935050268) (lf 97318121824421) (lf 97318121824421)) (node (lf 963883583378350214) (lf 806221308240166920) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1621361844068057128) (lf 6493974574551758274586) (lf 1621361844068057128) (lf 1621361844068057128))) (node (node (lf 2080579607) (lf 3342667) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 9297996775047603634216) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 792721498770374688) (lf 14295916691) (lf 14295916691)) (node (lf 7584194609) (lf 8191345248612301635616) (lf 7584194609) (lf 7584194609))) (node (node (lf 51129505521677) (lf 1080947480969019403) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 8855392013067104190508) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 999913478498795600) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523849851) (lf 8707863105269526151228) (lf 8523849851) (lf 8523849851))) (node (node (lf 15100813469) (lf 9371783742546483036184) (lf 15100813469) (lf 15100813469)) (node (lf 9298023808194401632412) (lf 9150666030031676768320) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510223393) (lf 9445624753240890982408) (lf 6510223393) (lf 6510223393)) (lf 70927023841377)))) (node (node (node (node (lf 286731) (lf 141304359002305) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 9150548914451132366872) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 1144039663100477540) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 6493974566855176880140) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828892453707908) (lf 3326245) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344107682) (lf 8855446047466539712540) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925339) (lf 936847137911209992) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 7674692296060883664922) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2214797321) (lf 3244383) (lf 2214797321) (lf 2214797321)) (node (lf 16174686383) (lf 9150539916047970631720) (lf 16174686383) (lf 16174686383)) (node (lf 118211661586583) (lf 936847139790258212) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 8117459195324550135844) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853224588) (lf 7822122132363240767512) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16845873339) (lf 8264979113515059462196) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811278492) (lf 5903651732698609958920) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889558125) (lf 9445795937305731367006) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 106501) (lf 9482770506746634698944) (lf 106501) (lf 106501)) (node (lf 8412490009117514285188) (lf 9372062965723380514840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728433) (lf 8486511197877514797142) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369789605) (lf 7305703363693911605260) (lf 15369789605) (lf 15369789605))) (node (node (lf 1712289) (lf 3424567) (lf 1712289) (lf 1712289)) (node (lf 11879686285) (lf 9150548917749667250206) (lf 11879686285) (lf 11879686285)) (node (lf 647239) (lf 792710503654096908) (lf 647239) (lf 647239)) (node (lf 9298240007367613317292) (lf 7305649331493499338784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 87421711769747) (lf 3162479) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466515) (lf 9150620980841263448104) (lf 1466515) (lf 1466515)) (node (lf 1549291054145634328) (lf 1062947930162167856) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566565) (lf 9445579739234849751088) (lf 8389566565) (lf 8389566565))) (node (node (lf 14966579355) (lf 900812294651707416) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977645) (lf 9150666023434607001652) (lf 35738221977645) (lf 35738221977645)) (node (lf 123710025162911) (lf 8191075019440519381000) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653501))) (node (node (node (lf 10134560903) (lf 3195149) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 9297915703657241051164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 116561924391044) (lf 9372063005305799114848) (lf 116561924391044) (lf 116561924391044)) (node (lf 8121016421) (lf 9445624755439914237964) (lf 8121016421) (lf 8121016421))) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 7084360464600666636328) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1062947927746248716) (lf 15101206733) (lf 15101206733)) (node (lf 925805) (lf 8191201133424225517600) (lf 925805) (lf 925805))) (node (node (lf 33537319477275) (lf 3391869) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515671) (lf 8264979109117012951084) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 936857586157355078) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 7674737350748855124028) (lf 2040055) (lf 2040055))) (node (node (lf 10625756967207516225564) (lf 8855211858086892765208) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021037) (lf 8486466149786613104704) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838175) (lf 8707655911099364409352) (lf 8657838175) (lf 8657838175)) (lf 115457138711704186634616894))) (node (node (node (lf 10268778629) (lf 3293467) (lf 10268778629) (lf 10268778629)) (node (lf 6789194545579406164104) (lf 900825489059872796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027399367) (lf 806229004821676040) (lf 14027399367) (lf 14027399367)) (node (lf 1007723) (lf 8117288053041151606810) (lf 1007723) (lf 1007723))) (node (node (lf 10268893319) (lf 3260753) (lf 10268893319) (lf 10268893319)) (node (lf 62125695688745) (lf 8412580081105698816040) (lf 62125695688745) (lf 62125695688745)) (node (lf 981902380739747986) (lf 846775146974248992) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8657969201) (lf 9445732852826087604256) (lf 8657969201) (lf 8657969201))) (node (node (lf 6241624093) (lf 1080956277062172683) (lf 6241624093) (lf 6241624093)) (node (lf 4362543129) (lf 8855446056262632734764) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 1112518864292118608) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523833403) (lf 8191291226307494019142) (lf 8523833403) (lf 8523833403))) (node (node (lf 123708011454617) (lf 8855301930079440338968) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 1080980472224153684) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 9445669789237164769288) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808577)))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224751857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8486511163792654336024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 1135039060915486832) (lf 35738222010417) (lf 35738222010417)) (node (lf 15504007331) (lf 8117288045344570212364) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 3457327) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 9150620974244193681436) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513101) (lf 999897532694511624) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639725) (lf 8117459189826991996954) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101165808427158) (lf 3514795) (lf 101165808427158) (lf 101165808427158)) (node (lf 132504104607917) (lf 8855401018067335692328) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108003719927611542) (lf 1153019921904435236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023651) (lf 8191291207615796346916) (lf 2023651) (lf 2023651))) (node (node (lf 52231030448159) (lf 8486204919017992585240) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227824150620029082) (lf 8855301945472603127860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 7305604282303086018568) (lf 69825498701911) (lf 69825498701911)) (lf 68727329366109))) (node (node (node (lf 11074084997) (lf 3195139) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 8855473100950141190230) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16443547813) (lf 8707655913298387664908) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879587981) (lf 3440955) (lf 11879587981) (lf 11879587981)) (node (lf 15906218149) (lf 6641602578033813061672) (lf 15906218149) (lf 15906218149)) (node (lf 1712335) (lf 846753699786547212) (lf 1712335) (lf 1712335)) (node (lf 8523751527) (lf 8707601881097975398432) (lf 8523751527) (lf 8523751527))) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337380) (lf 9298239969427482083368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376104027) (lf 891816092325429308) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 8707755012281399296048) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 8412471985918548705304) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 8265006138411358617658) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 6936714436824497684488) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664395965))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 7084324429206577840156) (lf 2751782921) (lf 2751782921)) (node (lf 1630279) (lf 9150666049822886068324) (lf 1630279) (lf 1630279)) (node (lf 8121016361) (lf 9445669791436188024844) (lf 8121016361) (lf 8121016361))) (node (node (lf 5704687641) (lf 3260743) (lf 5704687641) (lf 5704687641)) (node (lf 11879702695) (lf 8412526037910170271784) (lf 11879702695) (lf 11879702695)) (node (lf 16174948553) (lf 806234503587856410) (lf 16174948553) (lf 16174948553)) (node (lf 1056881) (lf 8117459193125526880288) (lf 1056881) (lf 1056881))) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (node (lf 1466519) (lf 8855301941074556616748) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 1112511167039520838) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 9445624781828193304636) (lf 2039929) (lf 2039929))) (node (node (lf 10805829789) (lf 900818891721572376) (lf 10805829789) (lf 10805829789)) (node (lf 139101174472877) (lf 9371909865326282195008) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329633) (lf 8117414143935113560072) (lf 70925010329633) (lf 70925010329633)) (lf 1153061709118619870))) (node (node (node (lf 13490135177) (lf 3490079) (lf 13490135177) (lf 13490135177)) (node (lf 828759099802173576) (lf 8855301932278463594524) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 745551) (lf 1112477078017802248) (lf 745551) (lf 745551)) (node (lf 1925347) (lf 6936714446720102334490) (lf 1925347) (lf 1925347))) (node (node (lf 10671546503) (lf 3227993) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446953) (lf 9371810772940340330536) (lf 62126769446953) (lf 62126769446953)) (node (lf 761941) (lf 891800695136108576) (lf 761941) (lf 761941)) (node (lf 141303419347121) (lf 7674638258362913259556) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 121506840682651) (lf 1080958476085649452) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 9150611975841031946284) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977949) (lf 1153051258992459884) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 8707854103567829532742) (lf 16980599019) (lf 16980599019))) (node (node (lf 10699552943005363372067) (lf 1035937875659374616) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341883) (lf 1035945575461994582) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474257) (lf 8707863076682223829000) (lf 141302345474257) (lf 141302345474257)) (lf 70926889590897))))) (node (node (node (node (node (lf 286725) (lf 70926621089889) (lf 286725) (lf 286725)) (node (lf 1859747) (lf 7896161310237346398232) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 1035951073020133472) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 6493947545257412608012) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 221195) (lf 3293473) (lf 221195) (lf 221195)) (node (lf 15772115117) (lf 8412670146501176623132) (lf 15772115117) (lf 15772115117)) (node (lf 876635) (lf 846775145363636232) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 6936768489915630878746) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1677910025) (lf 3195229) (lf 1677910025) (lf 1677910025)) (node (lf 11216124835161333678120) (lf 1117002670025932840) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134155184283858) (lf 1112503467907874848) (lf 134155184283858) (lf 134155184283858)) (node (lf 132506990543024) (lf 7305757420083579682852) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 121506840682637) (lf 5829873772398985314328) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622825) (lf 9150666019036560490540) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 6936606350433440595976) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816699) (lf 8707854109065387671632) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335431) (lf 141303956250849) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 8486529178191163850776) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 9150548947436481200212) (lf 70922862469153) (lf 70922862469153)) (node (lf 6778806309) (lf 7305649320498383061004) (lf 6778806309) (lf 6778806309))) (node (node (lf 1319053) (lf 3309873) (lf 1319053) (lf 1319053)) (node (lf 33538124849165) (lf 8855193846986918133790) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738445) (lf 806229005090111500) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 8707800036183045177370) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 32437673631771) (lf 3309929) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320616) (lf 9298167911833444024360) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967255) (lf 1112497971423395888) (lf 8120967255) (lf 8120967255)) (node (lf 2056371) (lf 9445732855025110859812) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326811) (lf 8264852997332330070040) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 8855392017465150701620) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451359) (lf 9445426594857286320136) (lf 69825364451359) (lf 69825364451359)) (lf 141304224768237))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 900812294920142876) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 9150612004428334268512) (lf 811075) (lf 811075)) (node (lf 6912794663) (lf 8191201122429109239820) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 8412490009113151242280) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 936825693676134412) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8523669551) (lf 8117360113933724549152) (lf 8523669551) (lf 8523669551))) (node (node (lf 981871590655615122) (lf 3506547) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675520925874) (lf 6862999537914772619308) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376087579) (lf 999902483382517820) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 9445669811227397324848) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793625) (lf 6641602569237720039448) (lf 53328528793625) (lf 53328528793625)) (node (lf 95509714830349899919622172) (lf 1080973874617516096) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371950412022486253726) (lf 8707601867903835865096) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212))) (node (node (node (lf 22541666164743) (lf 3293461) (lf 22541666164743) (lf 22541666164743)) (node (lf 3825606697) (lf 7084360458003596869660) (lf 3825606697) (lf 3825606697)) (node (lf 118210990497927) (lf 9372063014101892137072) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621361844068073572) (lf 9445732841830971326476) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 10182981059645284696068) (lf 3244363) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1433767) (lf 7084387486198430908456) (lf 1433767) (lf 1433767)) (node (lf 102157552558725185994768402) (lf 1112503467505221658) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7583965233) (lf 8191291205416773091360) (lf 7583965233) (lf 7583965233))) (node (node (lf 4093911069) (lf 774702703288090648) (lf 4093911069) (lf 4093911069)) (node (lf 2023591) (lf 1080973873275338796) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 990906275217506384) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 8191345264005464424508) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805813401) (lf 9150395792063801491480) (lf 10805813401) (lf 10805813401)) (node (lf 7084401006900703232156) (lf 9371954901322555981888) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332555735073) (lf 8117459179931387346952) (lf 53332555735073) (lf 53332555735073)) (lf 2105473)))) (node (node (node (node (lf 286727) (lf 116061638510494949099438144) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 9150539907251877609496) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819226783) (lf 1035953272043389028) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430625952) (lf 8117261023746805940236) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1206988891270258698) (lf 3227941) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 102266259734690) (lf 9371909845535072895004) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925325) (lf 891787500996575240) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590572) (lf 8191147086930162090010) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3825410057) (lf 3342685) (lf 3825410057) (lf 3825410057)) (node (lf 132503030849705) (lf 8265096200508301541416) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839052823) (lf 1112485875990003748) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 8707709969688055742500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990879889489084556) (lf 6641530511643681980440) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819341499) (lf 8855446057362144362542) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344076) (lf 8190984947447971807240) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2072701) (lf 9445795929609149972560) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 9482770506747171700960) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 9150666008041444212760) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268019740704) (lf 9298185950421209350228) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 64328745918501) (lf 8707601870102859120652) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1450121) (lf 3522869) (lf 1450121) (lf 1450121)) (node (lf 90673421238059478307602444) (lf 7896161313535881281566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6376005711) (lf 1112477078286237708) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 9445795899922336022554) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 85232590957989897477251082) (lf 3260781) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482931) (lf 9150611973642008690728) (lf 1482931) (lf 1482931)) (node (lf 6510256153) (lf 999897535378866224) (lf 6510256153) (lf 6510256153)) (node (lf 9224480056518695862450) (lf 8117414165925346115632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365609119) (lf 6641584554839210524696) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064438813) (lf 8855446060660679245876) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 7305631303900850290696) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224719085))) (node (node (node (lf 4764917767) (lf 3293449) (lf 4764917767) (lf 4764917767)) (node (lf 15503515811) (lf 8486258964412544385052) (lf 15503515811) (lf 15503515811)) (node (lf 15369674957) (lf 9298240000213807661152) (lf 15369674957) (lf 15369674957)) (node (lf 135255433986214) (lf 8117459182130410602508) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 1812127763) (lf 3473729) (lf 1812127763) (lf 1812127763)) (node (lf 130303739076749) (lf 9371720700947792756776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756686) (lf 990868890009886732) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13503584177088205799470) (lf 7305757417884556427296) (lf 13503584177088205799470) (lf 13503584177088205799470))) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (node (lf 1515699) (lf 8486313016404165951532) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 1153024870713393212) (lf 14967087323) (lf 14967087323)) (node (lf 2023543) (lf 8707863098672456384560) (lf 2023543) (lf 2023543))) (node (node (lf 10625612834976808796184) (lf 7895981166252251250712) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399665309) (lf 8486457142587358347328) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329693) (lf 7674638242969750470664) (lf 70925010329693) (lf 70925010329693)) (lf 8658083935))) (node (node (node (lf 9740061028098481635332) (lf 3195163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 9150395794262824747036) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035941177416278150) (lf 630578722608611336) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1925227) (lf 6936696432321592819738) (lf 1925227) (lf 1925227))) (node (node (lf 84023517438318590189256710) (lf 3178833) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622125) (lf 7822284270745919422504) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 806241101060374560) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186193) (lf 8707854082677108604960) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 51131384602653) (lf 1080947480969371672) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543157) (lf 9150539918246993887276) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 999913474472263760) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 9445732868219250393148) (lf 8389615707) (lf 8389615707))) (node (node (lf 123708011454621) (lf 900825488791437336) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298010295745849426076) (lf 9298239982621621616704) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838113) (lf 8117504215927661133832) (lf 8657838113) (lf 8657838113)) (lf 70927023841345)))) (node (node (node (node (lf 286739) (lf 141304358969569) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 9298122867041077215256) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356260913) (lf 1080990367828803686) (lf 35738356260913) (lf 35738356260913)) (node (lf 15772459235) (lf 6936696424625011425292) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302663) (lf 3375405) (lf 1302663) (lf 1302663)) (node (lf 128655344124066) (lf 9371954881531346681884) (lf 128655344124066) (lf 128655344124066)) (node (lf 128657491869900) (lf 936823497270362120) (lf 128657491869900) (lf 128657491869900)) (node (lf 132507057873069) (lf 8117414153830718210074) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825410057) (lf 3277151) (lf 3825410057) (lf 3825410057)) (node (lf 106114751766697) (lf 9298113868637915480104) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976533143) (lf 1112503468176310308) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 8191246171619522560036) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 7895909108658213191704) (lf 1302559) (lf 1302559)) (node (lf 138001394393243) (lf 9297996781644673400884) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 6051225685288554807304) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889492573))) (node (node (node (lf 2483134469) (lf 9482770504547611443392) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 6198817663272125448220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728417) (lf 8855446079352376918102) (lf 141300197728417) (lf 141300197728417)) (node (lf 16443613413) (lf 7674638245168773726220) (lf 16443613413) (lf 16443613413))) (node (node (lf 1712305) (lf 3522871) (lf 1712305) (lf 1712305)) (node (lf 15906250925) (lf 8855446048566051340318) (lf 15906250925) (lf 15906250925)) (node (lf 778319) (lf 806241099718197260) (lf 778319) (lf 778319)) (node (lf 7584178279) (lf 7674584212968361459744) (lf 7584178279) (lf 7584178279))) (node (node (lf 102815008792731) (lf 3211631) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 9298194933431208296488) (lf 1482805) (lf 1482805)) (node (lf 1549304248956272664) (lf 1062946277069520944) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389566517) (lf 7674737344151785357360) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966579351) (lf 7822176175558769311768) (lf 14966579351) (lf 14966579351)) (node (lf 35738221977629) (lf 9298239976024551850036) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 8707583853505326350344) (lf 140202833862815) (lf 140202833862815)) (lf 141304224522429))) (node (node (node (lf 11208302727) (lf 3244301) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 9371702679952213475356) (lf 1384489) (lf 1384489)) (node (lf 125358017413252) (lf 9372081019704308629600) (lf 125358017413252) (lf 125358017413252)) (node (lf 6913040425) (lf 8117504218126684389388) (lf 6913040425) (lf 6913040425))) (node (node (lf 945853788618670227) (lf 3162439) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3288719399) (lf 900818892795314216) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 1112518859728715788) (lf 16174948557) (lf 16174948557)) (node (lf 8657969261) (lf 8707709967489032486944) (lf 8657969261) (lf 8657969261))) (node (node (lf 51129505521691) (lf 3416479) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023609) (lf 9297996777246626889772) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 936857582130823238) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 8117459208518689669180) (lf 2089207) (lf 2089207))) (node (node (lf 10625756967207516225560) (lf 9150359763266782461976) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100906021021) (lf 8855401031261475225664) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510338081) (lf 9445525674049088651272) (lf 6510338081) (lf 6510338081)) (lf 141304358985951))) (node (node (node (lf 11342520453) (lf 3326235) (lf 11342520453) (lf 11342520453)) (node (lf 828759099802173604) (lf 7822284264148849655836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13490512009) (lf 693629117391912968) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 8707583863400931000346) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3293521) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446959) (lf 8855301938875533361192) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 1112492472791433248) (lf 1744981) (lf 1744981)) (node (lf 7583965233) (lf 9445795903220870905888) (lf 7583965233) (lf 7583965233))) (node (node (lf 51131384569869) (lf 1080956277062393896) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526453) (lf 9150593961442522431532) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 1153035865829670992) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8255266875) (lf 8707800060372300988486) (lf 8255266875) (lf 8255266875))) (node (node (lf 15101075617) (lf 963880281621315608) (lf 15101075617) (lf 15101075617)) (node (lf 8523358271) (lf 1144030867007455316) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 8191345235418162102280) (lf 123710025212065) (lf 123710025212065)) (lf 70927023743073)))) (node (node (node (node (lf 1106053) (lf 141304224751809) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 8855446045267516456984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 1144046260170244208) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772442787) (lf 8191075021639542636556) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695919) (lf 3522863) (lf 1695919) (lf 1695919)) (node (lf 59926672416805) (lf 9150666010240467468316) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810637) (lf 1112511162878771208) (lf 1810637) (lf 1810637)) (node (lf 139104396091621) (lf 8191246166121964421146) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 101165338640520) (lf 3195235) (lf 101165338640520) (lf 101165338640520)) (node (lf 16174686381) (lf 9150548923247225389096) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553853078) (lf 846775148047990832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023635) (lf 8707800041680603316260) (lf 2023635) (lf 2023635))) (node (node (lf 10551960982613844549654) (lf 8855139800492854706200) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1548349) (lf 9298023803242437673012) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 7674539163777948139528) (lf 53332690001951) (lf 53332690001951)) (lf 68727329366077))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 9371657643955939688476) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933327044768) (lf 9150621006130030886998) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008066820260004) (lf 9445525676248111906828) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14027071629) (lf 3506491) (lf 14027071629) (lf 14027071629)) (node (lf 12684992653) (lf 7084324435803647606824) (lf 12684992653) (lf 12684992653)) (node (lf 14966972615) (lf 846775145632071692) (lf 14966972615) (lf 14966972615)) (node (lf 8523751471) (lf 9445471644047699640352) (lf 8523751471) (lf 8523751471))) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 9372026945722454507560) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869907) (lf 936852081955274803) (lf 6241869907) (lf 6241869907)) (node (lf 16712114389) (lf 9445624775231123537968) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022470681) (lf 8486258962213521129496) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311901) (lf 9298023806540972556346) (lf 68723839311901) (lf 68723839311901)) (node (lf 8265145767599913156766) (lf 7305649318299359805448) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104127525053))) (node (node (node (lf 1630343) (lf 3178773) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 8855211860285916020764) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504854511682) (lf 9298276031209849946212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8121098341) (lf 8191345237617185357836) (lf 8121098341) (lf 8121098341))) (node (node (lf 5704687645) (lf 3293511) (lf 5704687645) (lf 5704687645)) (node (lf 12819243183) (lf 8486313014205142695976) (lf 12819243183) (lf 12819243183)) (node (lf 16175079633) (lf 1112479278249050138) (lf 16175079633) (lf 16175079633)) (node (lf 925777) (lf 8191246169420499304480) (lf 925777) (lf 925777))) (node (node (lf 33537051025421) (lf 3441023) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564839) (lf 9150449846254446313516) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 1062958375723958342) (lf 16846119067) (lf 16846119067)) (node (lf 991349) (lf 8117504244514963456060) (lf 991349) (lf 991349))) (node (node (lf 10805829785) (lf 7822230218754297856024) (lf 10805829785) (lf 10805829785)) (node (lf 139101174472861) (lf 8486511185782886891584) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510321745) (lf 8191201120230085984264) (lf 6510321745) (lf 6510321745)) (lf 1153061709118619838))) (node (node (node (lf 13490266249) (lf 3178785) (lf 13490266249) (lf 13490266249)) (node (lf 828759099802157192) (lf 1035937875927810076) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 876623) (lf 806234502379896840) (lf 876623) (lf 876623)) (node (lf 2056427) (lf 7305649328194964455450) (lf 2056427) (lf 2056427))) (node (node (lf 14429708439) (lf 3277145) (lf 14429708439) (lf 14429708439)) (node (lf 11215908654132681343016) (lf 1008916278968844328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 958549) (lf 1112497970349654048) (lf 958549) (lf 958549)) (node (lf 132507057660081) (lf 8117360116132747804708) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914386186381) (lf 1080966172667043898) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526441) (lf 9371972904725949218860) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 5682227753418909384712) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 8707863110767084290118) (lf 16980599003) (lf 16980599003))) (node (node (lf 11208532131) (lf 1080973871933161496) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 1080981571735781462) (lf 8523341871) (lf 8523341871)) (node (lf 123709890896033) (lf 9445732839631948070920) (lf 123709890896033) (lf 123709890896033)) (lf 70926889590881))))))
set_option maxRecDepth 524288 in
private def p37770 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ddc346892b12a2220483cc5d703a9406e25b8ede9d4312c4830901b1d42059c8314ea1a0c212c4750901b81563d52750d061096211fc84a88c3032e06d483c841f203642d4750868d1256254444090b0a03712c484a847f2186120423e901aa12f010410090a8a0f3230c0cb848108fa425c83c901b9252253c436901a918712c4830909520c6107c461509585464252461c4b1118602940558de4918712ac23f88c321871a3484ac0ab1eed230e495892f12a224e445188c3060a0c241e382d504be0e2c05180ab004e3c4c15d828ea0c7418425880ab1db5418683090631d9e0594720506382e2059c70c5061890211fc8308f5b1c820a948315061896211fc85f9061083e42540cb90c31c9a394c346892b12a222040e7811501623622861d0bf20c2107c258848108fe023c42d88551232254449888810d1a073c7bb8115016237aa84ad0bf2129430649c88c2a17f0a8c1508e52a12b12ac240847f212a25444519061083e0c1416a80a300a642fc6c490631bd542fe84a8951114609a418450618902425c8308e18a17b231c42e50af832e42ba84ec481213942ee0a890b9890211f480d50b785760252442c939110942d60528d9ca16705ac0aa8e0a920f254448350b18216073a857c5ed03a942b602d851ca15717b4268508d9256254484650a9857608c2853c54f0b85429605180530189425623f892b0d1a4252851c54f0bea170a850c16f0ae5427e017908aa12b394c2408855212a023c0b580ad1dc142760b5808ea137156c0a3490b921624e447a84d0a133217446388f909a1425e23f8ee11d9e0a8c346509590aa24ac23f868d1bd6394c849c02f011942462688309211f414447b508d91e21342845c47f20cd42263ad87570b8d421e3ad87570b7942160dc84110145420e100802aa1030d6c395864aa0ff022c4298855129e25444368849025a0034036507d805e01b283dc393029141e60d681b51ce141de2f68edca0eb054c82280cb202d21ce49c8872a0e7080414b5071807e020a837c05908ee11ba836c2611fa541ae15c9069840208d2833d05b011941963d082ad02ee418e34690619f5e023a82fd03f1219417619a83330055416e7d7868ca0b3177c2f68eeca0af177c72f4fd1805e09a47e85055820a073404182570611414e3c7868ca0a32464453504f835a16fa826c8f9121e132423e8570a097412c82685d30bbe3e4a826d04b1f12172c7c6504b8baa17ac2f08f84a09312a404a5047894a3f12822c085006a05940455043807e115a820c03501223ebc345503f923224c281ec4a3012940ee02284588b8b0e1409045c18b8a12442e05039892612542df503781f6146a3f0c757081a1f8281ac32f06f60d1a819ce1502c23b1a818c5f70b2923b64768488a05f0234816c4c92057217446388f8a053215c03690279296212a7f1c7551fc51dae3aa876aa04b25444955023880e206421f502182da3a32455c8ab0855407e1b0843ea03b07bc21e501b819604b280cc8d71251405e0968fb110a54056274851c92b724444a788ee91a7234c46a8958915b253445648b992b622e2809c1611b2940461bc827c8ecb1d543b247678eaa1d9a457c1751c1d210e42188aea01f1d5c3bd87dc8c9b1d643264841908222ec1c6434b865e0d2a806c32f06ee0d1a805c6a1046d2be60ae8e02927f074442a89511101232e3aa874106fa1d92422c845127e1c3a326c6150c9910a61a68af9085122ae465895711551f863c387e091632114458834ca013094432750078e960d22802c75708221f8a1a2c32f06890d261978348a0070fe4800c771071b0cac1c64fff8ef61f7a7fec67b1ff708041484ff7870a3fda7fcc9d70a5a27327fbc0f7023d1a164e88a1f0d0a286a7fac1ff04a9219649c88648f9715540a34343865e0d0a3e3c7cb0e261f1a7f9ca4515aa0eac5734ff18eb603dc274851a9fdf27d44f283b7133d3fb63aa873d14293fae3a187c91fcf1c8c31f4fdd8eaa3f9a7dbc7450f9110be1f9842f069a2be67db88c895e31d547ee4aef8eb2093c30e864a88832be4578852315dd048e38987250a0d046e0918355023510f6220835108793fa657e8af30fe62be27f3c3870e7e1da27f2cbe718a2202462a4927870a09f241fc83f124d3f8e1c1876a9f47010c7d1489b869a226c4a688b49fc31d541c3876a9fb33f641b087e292c3258444ec93d11393f663ab851b0e4a1f7213fc24b0c9d09e613c835304fd28561c38768941f3f645078a150a4228827efc3890ed53f761c487689fb73f6c58f8b250a422c527edcfdb1632148c5874fdb8a4e14b45864fd9940e28442918a08940f149c2968a069faf094430a864a9fab1cf43b14fd3806e0a747e8c08d1f9f0c0c7e6c85512a2228a7e5c8591f9324e44854fc7806609940364fc58cf6125a7e1c2070e5d224e48c88929f5b00dc7d6808d810a02327e0c04d00d91d9e39d87669f7f0e1413b48d7929e235a7dec6db0d153eee19e8fb9869a22a47dbc95b11613ed608581d09f6719145b24fb1929e21b27d7c9311232216a7d6c21d1f57215c447c94b111d3ea6316868a9f4f1d64125836a9f4b10343c3839c845b0894116802a9f47128c22b4fa1870207c40904f9f9f3e31943308b349f3f194c32b8b3a9f3b194c60d4f9b8496192a7ccc0f70a353e5e11182290055) (ReplayFast.packedGroup 6 0x45563228666a2a7110c3228462a29b00c48a65151805e4542428c8c710a14546045885d90ba231c47c84caa29f05f43e5514d822201aa8a5c7430f8545263d08572a28f013483e5145822a178c0ec423b809a4422119c23b004608ca8a1c1b106d545062a8872ea27f003c0345063896a418a45bc34d11aa22da437c95110dd44f61bf8438a19719f4865513b86d6017417380a2a27322040ec5137890212d436d84b11eed44d624c8454a26709a40385131909244be4a88854a25b08ac13c512b80623f02894c0312211449e0228456a24b00bc4a04fa586623e92891c54f0b2144863d0868ca23f00bc134808d1f9a0c2283fc02f20fd2d165a08b270fe62d1288ec4fd01c5446e7e68304a2330ba41b55117909201aa88ac75b00b6147a80dc10b203627521cec33108160e725f7c4df17dd444e198839ca223137453a451d8eb61472887c283092d21b643680e3129e217a886c18d0b29442e20f8304a213045403551078cfe1cba240c4b50901441615d910384020a5284ec17102ea395a830c4e90e5d25061348fc0914f2504387487d814600940a6461f923a21f2240c481016a4272240d09d114e3d6c30f8f57090202ac7204481854a1202498c4fd0ae1120623f8ecf02da1204047885b123224c4345885d118e243c311847d093218b4783804508b613dc2f185709187137c26d8bc68c3f229c461878f1eb6427430f9060a20309a487fc11500e143f60cd90fb8bae3ed230fc0ab0c3d43e6086803101c5187e2f9849b0a9e16540a78ecf090211fc72082a5011e216c42a891912a224c4440868b0c3e3d7421385ef21cb04340ec461f8be6126c2a7858f0b2a12ac2828503031a18b40da8f07008a187a86fc571218f241c47850b38c4613dc22d492b92562544478509d914e12c47aa50798a1214d280dc38108720d8408f48a7a0f202ac4534f7f81c63586424886192a22182425c94b109601c2453c8c31ac241e445390df1efa05dc86f90bf090202d404790e510b6414485f841f061209a405890c6914f230c6b087a121be41e445380b51db93b8e16a8fd0914f126485f847f083e427442d89191262229c34583090c4609a4863847920853a7e1b084389ac3358405590789ac33a7c6b084b71efd3a7e85f8d6120f2230c24087991d3e17fc2fe8ee31caa3e0420f816b011e21544a88881216a02c46f64e9f918642fc6b090790f1e02d480d841f090243e424a8555216612dc74f8e50a1f3126c240847f0b2a053c25b8e51011e410442d86230c5a246478b88a7008a0c2422b826908f237a287bcf1721eb011422d461fa11216fc28e80fb0c3d43ce08680e28c3f42242df85c30a3a1f5c1ae81010e5e125c30f802aa1ab252c4314d61a0f202ac6b050af84d242b60888071806201c26b0d079016a42fc461878f20f217cc24d854f0b1e16540a784ab090242bc7708e53083e023c42d8919114e0c1416a90d51ac2153c2f985bf014613a485650af91861e3c83c85f30936153c2ca90d5215d43c61008236a1db19f424b50af91861e6485f90790be6126c3c7854f0b2a163c25585bf21da02c485750ef8cfe428a857c4e90956153c84484f7029e0634857841f090211fc16a8305114622944a8894b12562154430884b0d16023c3118d89021600c407180eb018e003419b833b029a01a4713825704020a0411950ed895617cc2a785bf09d2170c844849b19f63b8c3eb850521c3125c851c67d0e5d41e6461878f20f212c47bb90e105461e648519062a1d7073c874c86d129e21fa851cf790bea129c2a78595030e3b6c20f81811d36053c2c784f70956428c0cb90b910da253c43f81cf021602946f250a383023a6c06581871db6053c6aa80a5214637947d2810b0062038c431894b114a0c1416a80a30126439e013828ea1cb3b843d08edca063153c81850e391f222264638888a02b1d6c80a5079918641e425890e19eee1e847b950df9ca61e8472750db883e075283cc8c320f2127c86d90629d3f3a7c047885b10a624644a788a710da12ac240847d019642e4098819707160e9c18282d521bb0a5c01380a2a1b742fc3c7848108fa153c2fb85950b1e053c0be84f70962393474d808f006a032c4298857129e252c436886302620eb407450d9818e03a2857d0ad014541e685f90d9215e42fc2578edf20f2394286cc49f217e230c3c782eb0a9e12c47bb8e4d1db61e6484e841f1ef2216c2fa89190b2a229c18282d50956031402990d50145435e0138296a15f393476d907982d60bac0628053095612048578e4d1db63dd4047841f10b6215448c8951114e220418282d50146065c83c50af80a612ac24084af1dbe42bc72850638962418a857c41f011e216c42a891912a2229c440830505aa42bc05150d5836a0632869c0cb01c14346134806ca19f0e2c14a50cd8ab60522865c207052d432638a87230f91431e240847f1b1237ac8328de68b07160c24b50b7808242da862c2bb1ff5430e100828ea16b175c08a81d8a16308041184aed95da0e845725095870210e2750c5cf0ae5230e46180a71d41418e25b8f749d433a847ad8e41054a00d48454ea1918612c485f80ad016a3ddc726909f1bc9230e75088c320c312dc7ac48c39d42230c0b3901a918712c48308ea120c6230c0cb80ab212942a6010814aa12b107c84a847f1eea)) (q (ReplayFast.packedGroup 6 0x45960539164a34321cc244519f8c461aba8cec2e11ff94596721919d1e120a748b2519d820e466e14c9199808a18ec33d8201231208e411a919786f20d1a8cac5430261464e29e8570a1af14f486b5191a17a022a8c7c2d51ff946362049112a317245c46e4fc3827a15742af8fc30529462625086370d661d1422d42138cd6084c33351878d661d143e251858a9e12fc823518389ee038a8c0c50308b545fe46b8846820f041c0538e42a2fb13b406b517b8196057409651798f160e7207ec36b01f203f401551778f1e1a3a8b4d113219545463a4863ea1af172c2b850b38072088485980e8a1730164015495f9fe211b24a4c03304be01b24a3c0cb02592516286884711ae1182473c9050ae108fe3ea81fd918e257a083c1fd020e08fc7b1810701663cb425580ad1bb6120402f80a305aa25147e841079ec625140838f5f11ce065c0d28e9502c2251c429808e928f041c7af81611ec60214338896491cf041c7af8f6301663cb415289851ec6041c7af885b207e214c0598f2d054a0214338868d0f221e7447380ad1bb63f4416a80a3129205844a349499d2a021442988e711ae0094023805f1eaa110c435853b0a7a051c7b081ed1291239e26184c11ec23d5429e88e6928f34fc6a1897f12ca0fec4a3509f8982017c16a80a2a0eb07fc01550418a8604ba80bc68d1fb3121c2b94f9d8c6a18f43974ee38e7a185431f4ab98b9615ca503c93b0d9925967d8854312ca04b24c2c173011d25fe7d885430262259600c886a92af13f42bb49558a8625460658130929f1b344a6c93b11bd251e7d8854310d6111c00c844502621c3c460838c923f00bc045423f835a2532083c1071ec602cc36d8f2c820f08fc7b180b3015a3cb46ed891f0f1e08fc0838947129b12dc7b04947893e40c249ac547126908fe0fe823e91a70a9484945a5854a1dc211fc9470b4a069411f8e948b4b251c2d29093015a376a2d2c8d30bee18042e4916505d6041c4298f611eca3d8c0428d450e1219c43e7894d1d2a1f2c2aa8149206e1f844c28ab918861694435494d90a623ec85e854711da16bc4b88985024e1f844bf48d3928e1dc48b28947020e234c7b149498b7e142423048d390b640fc85e8563010a06f4338868d0d161e3c39a88d305aa25243e58555004a165424580a291a724ec828830506061b3c1fb83730fde1db421688d30f49252674a82d512923d842a388ed08863d544a5c4c100be028a4a4c54f0986170c81880a31f4a123c86b48bda25e1dc601a808c84b3143423041fd8daa3d8a083cf630daa02b47b1814f006a251c048885b207e07f423f868d12721cd44298fb102fa3a54065847d02621dc485c83fb032e252479684810956215c86a90511a7e350c6ed805f01460b54182830306e6097c12c838d117a22b41a6833d020e03820fec0ad03f9239e221886a8c2319c449c4243893e410a105c05922d107f64a48f2d1ec6251c0be8e951bb607f4105823f832e06b449a85471ec1082e7aa805f09823b8c05141fd829e376c0be8e951a7e350c33880350122216c8288085009a214c0658443107608fc42b9027127207f4105806c83fb00d4048885b207e42f4042868d127223b439a86110ede15240fe88e6847f090c11f830292930bac8b249479ec62516152916492870b84051493d810e41d249cc085208124d601a9016924b12b48a84921895a132a48fc2a5213d24763ab8fd891d314cc50347d58ea21f52099c087026504ae043812a8263021c098412f810e04ba22fc44308bd118e221846291ab19547ce412d810e04b219ec32906791186221846081170214045408f810a023a048c0850121230646a88c0913f235444f48c7929a23a21a6c94d069903be46380ee912b231c44a4877918e21da434c8c710d1184e4a8861289cf254427348b392a222ca00ec951003922364a8888c8a9b24742a641fd927a07f2453c957114d24664ab89549177255c45d491192322592462c919118923fe49c88fe91cb252c47249039296249247ec94b11f9236e4a588da90d7253c435483b929e20ea480c94f126923ee4a789108e1f252438748eb928e1c3a474c9430e1d239e4a2870e8c27247c30948e59242184a2a6c9030a99238e480854c89cf23ec273448991d2122245ac8e7091122ce4728488911723ac244486b91c612221a6c8b5069920f6459834c83fb222c0fe40ef90d603ba00ec83d003920ee41d801ca10320a47f1503789e240da7ffc7571ffd40263ac90089fbf1d547ef4fd58eaa3f5250ac75514293f5e3ac8fd684ff1d6413f47dd8eae1f723f2c7570fc91f7e3ab87de8ed31d543b447638eaa1d8a3f1c7570fc5035e19a80d6868f0cbc1a346518eb21942324c7590c913e6e3ac8f9a8c971d64325464f8eb2193a7ccc75b1f3114663ad85188a371d6c28d451f8eb6147a390c72121013ff615e8ffca2eb13dc2c849179272245a80bc08502b2032c80b8090a2e70ac47fd5171856208d288bc08d10ab21544a89116a2df011424f850522db18f422d516b8f9e319a8a0c553228145a601e9082a2cf1864015516581663cb2431c4f71296218c071493b923224ea8b1c49f22c311ec22b515f8f9e1b3a827c4c30a9e17dc827515d85aa1b328adc7810529015e02a8056a2a302148a8405780ae0daa8acc6710d9d455e3c786230d21) (q (ReplayFast.packedGroup 6 0x115427b810d01c6435442b920aa38f390c06c8ed1098624f47b051818196390c227803701b23b448c091c71ebe0434921524ba48215c28e3d1c72417482c72151c781b23b440ce810d093e00fc0658e43089e00dc1048d411a8a214c42b8fb121aa488c0718f6109ee153c22d8597092e471c30b92338e8618fa8c0c0cb01b23b442618f61244640ee43888db23f9113e7218035242e06748c084c124963c2472180d91da20594919903b093e140c2279042a497460423b819ca0f341e423952498a9e411a923c4b710d548ce8c08e4301b23b4474a8153006a130478490452466485a922c1530a8e066c2d68913122a21bc46d812d001a1182921c54309fa178c2b880e3248321a4487523f8cf648f615e91d4a3034604784523b832e0e2c095511985ce4462916c1b703720daa227cd411a8a113c7ce855f245a125a81dd1cf1ec6390c0ce80af1e5a0a9481d86230c231bb4308523589e2147289bc5431ec6390c7aa8443033a02140578f2d226e19c447651938ba2464a8c0ce43006a460490bce431ebe0364768816d011621647e4888510ae43542f184fd021a15c40e8853b0a86065c90b8e94a303390c06c8ed102ca4602918c0e3001a454a8c0ce43006a3d54918819d093e45bc01e8d411a8a48d442d885310ae2164919905111ae43544428555092e48e431d918123d548e67b1849f0aaa125c337819d1eaa014c72180d91da2043491580a305aa02bc79682a50dda44dc49c83030c46195c22d846309ee48de00680e2a46b022c721523390ae43544298fb11d2a067424f916f007a0364768818d021a032c91180e31ec213dc2a785910b2e116c24b85f50efa18ec3e152319c86130c7b0850d23de23648979229806a022a0cece4301b23b446ed802f022a06747af816d0bc6022c42b8859204e221411d81d11eaa065c260805f245148ae06c8ed1032e06d40e885d71ec134fe69f823aa44b017c84149458476013425989449a87153c2c7419d9c86036476881651bb603647688e43022a067413280711a7f2124289d12f123d13fe28984f4833b390c784922b1eaa13046ed849f244a155424b85551e12011424f80d91da204540178d3f1a86059448f885710b2409c86a8885221201c40068049009609ac07180e109ee13fc19e845b115248b445880d509ea14447b085d7033a0742912c4c1244948be28884f4a45b35046a2867f1f39489672180d91da23a540a98ddb022a00bc065818d244a13dc07190d510ae247a912d16f008a127c6a08d4508b618ec31a9141244a125c2c885971ec217d43be87c2a45703647688ddb242300bc908823aa453028c17080c4a44f03647688197036a07442e88f60a44b03647688e43127b066c2a3893c9183230438752238336151c09651bf82ca46fc884522195de11ca90fc05b00ba0daa8a9c4b522a5450e0d99142a43b411c7b1521b8982411a90cd1eb092d43a687481d0a42f390c06c8ed11ebe05b40ca8147018e43ce27e90f2a42b032c0715171840245c2909c2651f814846424920fa25e4112905c0d9208a3b42808c043020f0b0c81e40d9820e036480884a92416010c04a520d8522008c04a520b820e0b0c808520989520b3c0208094a40f038c902c08b2407219442c5201853a02328ffc2070c4147f628691eea3f714343228bfca3f30dfc13b51f785ba0a428fac4ed0a0d477e27e850d21ae477c8f751f38c0216525c0c645170147c63208472a02302b480851ef896a191422f51eda25e02328f5c67923d319dc39751d5894a47528b5c76122d5479e3a5834aa3cb1bf43d986b0a3c700a4063823123c30cdc07351df91b624228eed0510605476e17480a2a3b34504397867923af128424b51d58d5e1acc3d9870aa3a7157c1cd814aa39f12848e751d1805208d28e7c63b224d46a614e825f23514736849913120f9472e33d82b7052140467218ddb01663cb413490111e120a748d4d093231f215c81390aca023376c79681070c760114808918f2351404614c8ffd04020b9c11c9011046947260d280a2a38f12843188637089245042cb8699092d47162ae872ea3871acc2bf9046a38344c404651a78f72469a8ded1bd22492156026802f02e6044442a808aa37f44c404551bda262424a8b1c0450c76458a8ddc45708aa125c318863709d6156439740d9815a03628ccc2bd233146e646c91b7a25e02428dac4a50f661aaa8d9c4a108ee18ec82140d9814e03628b2c3790e9a0d1a06ccddb22ca053c0838e43005e036415b82bd1e5a3c2412f809110b641448d98f550982017c8d682d50dc20c0a8d9d165029e00bc0488857204e097c8a351b190a602428d7c0450c76116a3bdc839106e1dec3f251ad83ba028a8d5c40d0f0e1f928cfc6d3233d46a63708fd0a34b185432540d99bb6390c0179165029e041c250867b23323c2406c80b31e5a097c048885b20a2224c260805f092e46a416a83030da6469435751a98526028c09e9178a34b097c33d91a503f61b84148902985aa0c0a06cc10723323c246ed8e43005e45940a78f55009a0364796825f2052024206cc10723323c2433d80d903f60b8414840d99eaa03646ed51a7a282125a8d2c62304ca087206cc265009a110c017808522ca469410c84b50c8a118c46c88e1003a214406c806ea34b45940a7888f10ae02428d1c4e90a35) (ReplayFast.packedGroup 6 0x10ba97dc34f0ed14be62e992f7895e133a97ac03d00fe43c2979c26904c2371a4acc84312b14bc632e8a9aa5df199432d8c1898731254246809500460a52613cc27060930b6030846e984f22f44514a0f941e23a4612cc250a5214946164c25984e14bc61c48e98a6223a42958c2496032c049778c110cc6306a977c6610cca304a580cb05160e197c58052ed8dee2482975c6d909994ba627e92dca5cf19c4258886aa5cb1bcc26652e3832e14242d852e1854a1b6c34652df82c2150c09652dd82e64af496dcfcb0ae14b668169044a5af14f425788b28b33174c26445938b2612342cc52d58bbe1322969c153054a023a968c49502820a5a967c88503a1416e82d8090a2f7150c8bd52cd85864b2e33d8294a59313f486b52c7a0561332962c48f091a0e4c961c14b258300a414a52bf91e244bc95ec03502e6022a95dc04d08c14ae61c9814a8d6b1f8c3ee83510e261d92356c6ad091e1ad295bc2510c951dfe3be877f092d4ad624f8496a567129c0c38590a5633fb47ee8458a55f20dc41a873b14293a5601b862d1d29145639483650a2a1942956c1dd03754aae2088ffea5531d1c3c0911306a210247fe8344a54f0fd421652a58932410a951c13707394a869508b071606195458052a1a542198c32e8c0ea543306432b8c12a53f1bcc4904ea18a7a3a8294ec7a924154a6e01b82ab01194a6625886df09954a5e3168faca4b3110c92c52958c8a4a3a949c6230cd14a46026928da2a61b7c946528f8cd220fc46f528da42e24828ddc16d2376496a945c4130fc94a262f286e3098d4a1e3c7858ea50b124c81c85bd08261f7a941c6d912414a062a78f60a4ff1254357527d82fa15542c8527b892a164293cc0c70f9549de85e904ca4eb00bc939c16d011549c6813823aa4df3d7c264526d82c2150c2b8526b891249a67e4856ea3d31ad4357877d23d1499e86b853d2305497e897925f11e21322932c6790cee498e28292618a061cba92fc04d10a6215c46b902708c214a4035525d8222038a92dc5e70991225644a8932a3db1bac8f65259a2a619c445a522791de131a8f6c033242624847afc85111f124962568f5f124946fe01791be9eab1ecc2c74ddb895a00bc6ed91ed1ea9485e46d88f2a37740ac0454f55809a212446c8f54a18f431c2bb4f61898616fa7afc04d0116214c42b88d7204e3d56231865b228d3cb6345892b12413b460178e958d163ebc0464ddb805e26b64908619a0560232115c5431165067630c8615005611c423784bf206d03660ce80d9014a376a06cc22b01b23b440ce89ad094e05a47af49ad81b23b447aa822b02a23a54032819d029e46ec0b48f5f0aaa010c81e84c1092e485c0da8f610bae026c0cb811b022a3cb49138071109a22140eb925904f226b417b89c10d2e1c1a92cc19d0456053c85b4f559eaa03640ce822b029e010c81e8ed102a205a40188e951ebe25142aa8f61098606d490b8496a4af223c10e4a07940e222a92ac00f00d9494e23d8fa2a4a300cc4a2524f801a01a27b1c5591ec549362ac85572415490e81f888a916b236c45a522ba456038a4d1c7cf134548e62ca85910e8a1df4397522b801a01aa913c19d04d202a479647878196488a206c787081a1f7a115c19d014a08aa89bcaef005535060cb81d091ff23fc46e424d89d2141a115d13700be130406c8ed11bb6042c0188d411ebe0674021811b09fa178c8dd8f2d045609a40c8807110922134430888511fe038c9138535018e028c284802b049a11cc30e864aa43b157c2ae920b8c6218dc39751839f92122289bcf551bb603647688f97809a00c48848f09908e351646b91529a83067402184a31a82351489b920b1e12016423b8fa308aa11bc28285030c2a45043978f638cfe125a784c0d91da20674905810d02363c240c0805f015208ae796819d0086128c04a8ddb006209a40388989109209e44308f970456031c8c1845a9e133a540658ddb006203640ce920b02363b44086913700be46ec796826900e22124427886110de20fc07192231ec2153c7b18f0904f2262404989ab053e48727b1c19d0086128c27b845b0c460364768810d0c763d8c376866d0cd21d8429686411eca11cc2fa85110a2e26ec06b822ca417482c052819ca4173d5489b819d0086128c06c8ed11bb600c4085920b1d2a06042aa8095092e08ec42688852456485e1438148a417376c06c8ed11eaa042c018819d0086128c065823b1092218407184f7238f11ec22a42b583020ad28ddc0a9033944de260819d014a3d5406c8ed11bb600c426189451ec1390e25190b6889f060402184a3056b0ad404a419d9c86113c01b92171c8603647688165226e1304227819d00a635046a2803f08ee127c23784552086185428285030c4602bc8a0872f1e5a125c14e866f0cf23d8c36d8938a26f390c06c8ed102ca44da8c0c0ff0a3d3ef63388fbca26f390c2278037242e460489b8555243a06748c0920b10b2221442b90d510a6235c42d90511c86113c89b803f006e1a0491c51819eaa036476884c31ec2390c8fe920f11b144de06c8e95031a471c7aa91810196067406c8ed11a82351401f92431ebe44dc25084fd11ce3d8433d91ba91cf150c91185d11f62239a89bce43089e00dc7b182ab012242f489b5243833a00fc0658e43089e00dc06c8ed1093e)))) (q (q (ReplayFast.packedGroup 6 0x4f960b2809087030e0408e4fcd86123f3404747db8e7e2bc20d7c7db035e170a1edc3db08794f8e0b6808ea7c300f419f827304614f7e2e485c2a7bb0afc52d53db83164f129ecc18101294f5e1508177011d480601b9200a573155495c53d58f6e1c129e9c7bd0e5d41ee2aa818320f54f461b59119071e0a3a9e7d027215d22c602488b0a79b017c01553cb85364dca9e4d02722994f1602093c4a78f179c26653c5859602529e1c1691f694f061bf93bf848e09f29ded02711e642aa9ddcf5f09a14e6e026939aa7730d9413a539ba73624829dbc37b06854ed6479902721fd4ece08681d0a763483c266538780be23dc9c3893b090e1b2a9d7c38b22094eb690784d0a757191458153a9a41e132a9d3c41503a9483e90788f0a74b04444da53a3804e2bbc23752138066484a9b3c4b526cd253e25a894f26cd4e86324864f0e46432c876835f0ab6444a8bfc6150c9101be8bf806ea73f0a3c9cec02902954e6e7af806ca73324849cbc8f3204e44a29cac04d1e123f027e7cfcf011d068e06881a3028d4e4e1bc8342a7230ae47fd538fa42e11829c6c26f03fe08c29c5cfcb011d18e6166867b26d118ce31c86330e5d4e2696392bca70f130447b88ef127623ec2d785ab032e1424051847305aa1904368538583c6028a9c1c5cd25ed4e0621b84330e1549fe246927e88b300fc22c537f8f4219c482d537d87ba1f1a975c4b125d54dee37b84d0a6f30e4c1495377857a440a893c499224d4dd625884caa6e7107c184537182d602429b7c92b0d154db62f584c8a6d7126423a8452a6d308041c98294a6cf01342315365823627fa9b1c2a501194d867b1872ea647109c991535f8d3e4d7631886372282163a9adc555256a164428193598cfa48e2845c2a521154d5e3c187de9a7f05b469f535589d24d4e07f851aa6a304544da534f893211d422a534d8ae646468c8890ea697156c288934981aa13d29a3c49d0bf21bec27053458e8a141a2c6c5ed022a16342684f558a9e17d47aa534382da4b6e96d808ea68316d44fc533f894a3d5299ec4a308a94cee01a808b2056248299cd33706ca249a99bc07b0b894cd60da814ca66701f4998c1e702352f0e2968bc2a65f05c40b28ed6a65b153c25f85bca657010c22d48b1809622c25b5cb770a622daa992c6d309994c8e2f781d8a21f2214816c8f509913bde816808a899f45347af84ce9d5f042c4cdc33b131d16367af807080ef017c260846c80eb1ee43a287430f62163403b80751c0101de03b858d00ca07cc08d4079a4de01aa03bc58d00ee1ef43dc87b10e8e1d143a180791c0204147b8899b1cd24c8c01793251dee05ac0488859110a443c2a785551f2a3abc0cd81cf03a2107c2ed8f53016e3e3a887cf711cd23bdc0b58e01005e4c8c048912f11e24cac9968f8f1cd200bc7b8932302d6024442c888510ae409c05b84bd1ea6107c0e7819700e201ac12f80471e52028c8878232a65b4c9c77b532b9dee126c7c793278962278a992ce69005e3dc499180b501663e3c7a98a6f811a29a689788f113cf12c437384ca9337266c0538ef6933738047b8899b083e02a47a9499b815202ac7c78f7102ce06f42538f53087a266c79482330126164453c854f0bb63e524cdc33b04be2b5203cc58d0e8a1d0c4cd807913bf127c22d499b8e8a1d0c52e407580ea01f422c458d8f721ec43a28743133616344ef8111263a38024efc99b029e1ee43d889df030e39a401a87430e8e1ef47b880772646024442b90d502fa3abc065932701c1266e4ef87bd0f721ec47b8899b02e2029c734499b8f721ec43a380770e86279c4c4898f1336085499249e78f721ec43de8f71264e1d1c3a2873b14d214c453749df8f7a1ee43d88f710e8e3bdc4ef816713ce04344c749e78f7a1ee43d88f711dee1d1c4ef816700ee1d0c39d89e71c02042c4c4899b0cc62682985c31b0879279e9858f7093bf1ee43d887bd0e8e1d1439d858922de277c79449e38bda13224efcf7106763bdc08689df13ce14b44f15329805208da985c33b26163ca2993c33b264b45bc794532385320a9c1198f2880ef1ef43dc87b10e8a1d0c03b5321893e4c7601f845a80ef4c74700807f00ee116298ec2571ee2127c87a845b263a3ca4016804310b6215c19d8e691126409c83e82a7001e0862425c84b10ad4c7624f90f508b63ca401680431cd24c1e0b892ef854e024252ec49f08a5296e253818b01290f0637986ef1e690eee7ce90f4875f0eec1e083af1725296652d911714b20e8452e511794b60e941d58b4896a74bbc5838659160516662578598968f032c01a93070261296e52d8b47076e2d4a687c331065e4c725b0cf0f1c792d5e0c483ec96a3343c5b08b5107422d5a687cd0f16a60eb45a44d0f874e0ee45a348cf805e445a44ec89d119d03d613482651a1d03c607a80f100554c7e0c487b70b254c760c484370f6e0faa98dc26116594c6637584caa62f21cc47a5315811a4c4e375885ca623098419d8220a61f03ec015530d8666081c8a0530b840200f411b5309809a4532983c87310b20242982c74d06914c0e15682ab1df13c3e7878f33054e3c0a787c2a1053a3c3a980c29b1c5d4bfe39f8768a5fb1e9448c895c9803300497e89f90a4e280297ec52b0a52302a600cbf913ee14cc600484390861c3a217c2f30482) (ReplayFast.packedGroup 6 0x5cc73a51d180424742a54c5b908e5529e0b581771dc952962a181610ae5528e24684950d6152863ac875b00be11caa4fc1a5029152760b981711da5526e258936c8c33186426554998b9a179477a54978eb211caa4ac2c927cd524e0b69192a923129435584950b1d516e245945aa91f12c436f84c69f4f2bbc11a82711f4d52366cf87871be1522e2a3886aa9130c8c1195487821644a400680e0a90b150c29e8ea4a90719ec1708292a90319ec1709378a8ff0cd4198814aa8fb3ae40b08e6aa8f7176c2f88f92a8f304c40958547033d246633d86aa9133246444c547784024632a3ac64526cd47162af91c4a31b0a548c68290a8e7056404552a984724aa435952f78bb64bda4adc67b12b551c60148144a8df123424a86b2a8db23c49c1546b8ec214e2a34c4a50f7e165aa33c5c928cb4b1c04554638c8a253aa30c4c30145517e19f8232a893122c24986b2868b1d2c1a253fd894a1efc0c49030a6ff2404477515f896e457a079c0f302391aee23f86baa6230ab49bf471d80724c42217c373085d067638e819c9f8712547e15245896649124bfc08712fd25960438964a22f403c9fe43af875e445a5a3c159168d249601789249d2b0aac74a528989624a22473c15711cd41960429064a71b00c4a2441af8bf606ba9b8c02f26e14c0e152930291d3041447448e5888e2392309c4470c25139e22284e6871f0b041c7476d807a4e321fbc3f70ed94d1e25d9346a6d30ae49b4531f8c024c7a954c3d1255125560ae8954a10b130c84253db894e4f6a9bbc67b26ed4cf6021933ca657128c99551ff8cfa47fa982c37b2609517607b9014a06f1d6c81b545b89261ac2a2cc72f068208e29f3c4a527cd515e3d984a50b2951562aa817d0b29514e3df8f64a8a31b6c36651958a7a16b24adc3932582051235dc53d0b9a1aec362938312b616ba195c32d06564652a27c6151f3551362a785f70b21512e43488f8a07b010c81e5449865a0ca4a23c10b01c1511623b9042a54b11e495254438aa6482a7b2c5550306165a725c1a70ab605ec0a3438f8cf60e3c1494de38ba214f496e40bf9c963d9405f80b11bc551062eb850d096616b276cd3c720564f8a725c0bf1bc6392c0568ed8a873235c8f74d459a8a23ba725d4391c9650fe9079326a87b17b49d9543b8bda4deaa1cc0bf014a378aa1bd40f262e1e1a7e2c55b097e3f12a1ac4bf092d50ce45888c90859212e425808ca85b12bc2e684c8a81f12bca0754258a1214da992c53d0ae5254e42289530f4949de2aa84968f0f05443c34f71859e1aca79ad04d10a221a491540bf9e6a49dc79a9325285a045405f8f71284a036437984cb286323cca17d027226550b6a12942b89620362a14c1512429509e39f8762a84b02ac79a5421911e229279ad4211c9600bc05f8f71016e3cd49b18857204e50948808ed8a84b02d4a1054238c463ef2a10ce4b005e02fc7b894211e6a4d8c89788f122620362a10ce4b005e508c04581652841508e06c80bf1ee244bc47886d909a217b4a10c0b31db1507e017941785564b46046912f11e244c62589318a24b00bc892913126c5470e0269153205b2384428914c9ebb110c29e84b310d502fe81680bf1eba3c260268f08a05b02fc9848f5c9ed7013412c4f118ae212bc2d9cfc9205902fe8e18e4b017e3dac2d980d90bbe4b448d78f1104ca507ca0b8ed8a83f02f479a941da6f6506e7af90aca82f4b448d78f112386392c13280bf1ed616cc06c85df022a01c481388f326f64c960548f34a5a302fc7b585b301b2177c27b92d1209a21444348031022248aa968d1c31c9602fc7b5816924ef029c76c51c3817e3dac2d9918781b235462ef8d4fa57a05cc27e92768b6716cc23a84b9017e12846a88d4f274619ec14a849705221284204878b22261574905918708a545e633d82908b6711d425c84a1053202dc79a85b30da61a8434b93a308ae3e8c00f8e4b092e3f4416a829701464b448bc45b3858602d425084b9017e11d405b91cf0cf6125c7b58e4b09c23c4479a825f00ca3b640b6805f08da09e427785b31f3206547b7c10b131102fe7b780b70942506c7b784b908ea02fc2708579208d02fe7b78475239e3c4479a825f0942506c6a88d4f282e14148f584b9017e044403286a104f2115c00f89b508da49247f840bf9e22044403291c30dfe3cd413c8269158226d414e811b017e392a8e1c4e10b0a1ac27b7c4c12836505c6a88d4f0a0a47ac2508f6f04d2099479a8f110c760b1c8e14f6f81b235446a7850523d6128424b8553241642b47af854f0afe3dbc35584af0ba64c92a0dd1af1e220994a0d936b01b242b481388f30b3246147b7541ba82e12846a88d4f0c6e18c48f591412833130424b54178aa2486a8d7c4a1235d505601f847708a9504e19b814f01c150460a09178a81f176c264540d89d21462923c53d248d502e31682ab006e0234a04c85b207e501e33886d50d15501642b902724a9500e42d903f1f79500614e8090a0eb018c83a4259896609629ffc17302e237729fec7e30fc2101c1f650358e9a40d29fdc74706894fe60c493f0a7ef1cec3b1476d8fde1db43ea4fab8e7a2bc210fcfab043d4fd62fb81f8a7e718cc35753f18f6e16529f6c74127d94fbe0918fb6a7db0df43b453eb86fa1d041a253e98f6a1ac29f3c7bf0d61)) (q (ReplayFast.packedGroup 6 0x8ec15591c0abf71edc7b253e5806a4f92afcc5270cd5225644a868aa89717b408684c72896578243bc8770f0d4b3e42c85ed259d57de0b989852beb3f2c964540fa25e23c4a0755f3807e4172a41c2b7290530d63038c34abe300dc9774c358bae143461a54bf91ea4e0a48dc45f0d6e4be243bd4bf10ee246aaf7d02b253157b625886df2a7957ae36f9523aa4647f28dcd1b923f94796249848b23c957a646b91fcaa47236ca914d45896218640008d451241579e01a92d0abcb127c2ca55e38c5a2de2ae2c62d2b89578601c816706760382aefc50d186d2fe607b851e923b303448e8bf8a5b317b496c421f82e20cec10f8090abbb24acab755b58cd2240e48188f2922b14340cd94bf0a8e0554489891510de236cada812ca3970b848e555db8f9e310a61fcb1b187a199461f55d98c8a1d8436e8c648b5f21bc48985ae97031b7c5c055d790ca2242aeac5e70b9a387aae9ce0302ce38225bccb79158e19745be4e9782b23a5aad3c16d2b4d56c60b995b0aba3401c1f455cf81fe11caae6c93b0d95572e0b286df2675572636f8618ab8f1efcab155c585564f4e33886d512711eb63d693d2a8f7179ca3d55c38bd23e12ae0c16502b239c2adfc6990b1d404e809816d02a636825a9cb531836305c32e8b04ab7b05c40ac8d9aa8d717aca354e4b818e392aaddc3cb029956e637180beab6f03540a555b5801a0962033c219001a019c070539f87264e7aad9c393029956c60b88f68ab5f05c46f055ad832e41ea851c55503120e4c5ab814b0f5a1ef401480d521460a528add15b231956ae15b86b0a4bf12b492f55a9892a165a891c5f32245569e0a98eaa93c73bbc0b08e76871f022c89788f113c50b7e16f838eab4b1efc25286b2a92b19eca4a5013a02636caad1c32f066608c295cc18325714e761c99379051e12549ce55a1a98639caacfc7b7031956762fa9280ab370b844a5520fa41e44c2accc33106660a5a50ac17702be3a8a3bdc77b255e285438987e48f331e64a815597aa6a24ec47b9130ab2b1e5ca81559385660c9aac8c1591b3d563e7e48574ab1b0164238558b8ce21b5c34455898ce21b54344558782e20362ac2c53d0add5336a669130ab0708047fd828f091e0f442cb5581865e0cc41f3557f890e15baabec53d1bbd55ee36b86712af31e6483355038dae540aabbc7550eae20daabac1a702f655ce1c990ccaae319c436c868caadf19c436c868aa38b47140a6556d834e54da988c177262155ae94581f8aad31d7429c556780be11b2a6ac15303365352ab2c9ff09be27e23a8c7510ea61b2aab1c55503061652883c2972196441a6a1c49b0be6350a8f1c02123c555860a98e7aa3630564a4591b0aabf12dca5f53258ba24c92aaec2d51fa552ee0be94baa477252c91d828eaab705f42aa949eaab305cc3cb905aaaaf151c5a3555584d24e52aa9d143129555464a5954f827e00aaaa6c42703b1552e101802aa447054c9115535896254d22a6c0cd01961532aa4c1591d11551e0c48592aa8b279c8159200aa8719fc148554182b23694a9fc1a52a6d54f642e8770a91712dca45553b8222057407153afa75e2552a9cc4c3035a028aa9bd369072605ec24a8148aa6b19c436651958a12065c8ca55338bbe53e4913c6d90962489aa98d21704b154be3ad87570b8154b615187a10d2154ae15c83ecaa5319143345527834a41ea9bfc7a102c615ca367d37f0d9d205640a8ffeaa4b06948a7552391e64be2a90c3f105020faaa8fc92b0d21434e0aa810b0676434aa8ec671248d546e2108eeaaa3321bc9114841908220f2875c19b21d61e1aa8bc16701c54ebe33793aeaa2b0e2c09855138ce212d443554c58ce212d4459548d821a53128d0cdf11b3e4684a465053880e1f8a475c4a70302155404a90530b2d15362a688eaaa2347fc397550fa4de08ea829c29920a5495692a8218aa1b0cec10c550b8016491a9b9c6f305464dca310c2030c4154260e58a50aa0f05540ec54f9810e53e2a82c5cd1b6904be0cb812eaa0719c4346506980820aec83455018cde4312a7fc5f50b1d405e15187a102de405a9dad3b513cd53f610082b9067e08e286dc41f02aa436c29781cea9f7148c33354f98a864b9aa7bc0d1005553d61978333046d53ce2f38f48a9e3132ca77d08f060509ce139826f06d553b628694be95a30be41778ad0a2170a8c885413f81f204faa75c19b21b553a636c90aaa9cf181c60454e5832e427aa71c1b520f5538603e8a12a1b7055486d54a189825282890c2a32241537e81b802aa9bb504414b494782a2251aa6dc54329b54836253818b057e4832a6dc1570ae153660128181012e1f2aa6bc4a727b1468604385472341535621385dd03a9530e10094c2a9a70a3c04c802aa9a30aec100809b218a0a3c33f92a2a99f021c2a193c7299b4b9c47754cba78e259447753df8ce223c449b92eb27be1b3aa64c0d102994f7e3e693dea98f06042aa8596a98b059c0ec54c38726530615c828ea97f066c2a385aca58b021c2a391a10f0d42a64478015043930e615f839302fe4b1461c90a9012952f63e78bf0a97715540a4548b810e522aa5cc39307d952de91c8496a96b060c0a4413f881604fc0dd54b3884e0c229b7d36f25ed228648088a0a96305ac0ea54af88460752a56c053007a4172a55c15902ca) (q (ReplayFast.packedGroup 6 0x216c81f805f0982528401880712456521c27b86bf08e61c84ad086710b921b5474a90e70bae3c7235fc257015e046cad085c90d7e252c18a83110daa53fa35fc49f0ce21a040cb80ff039e146c20a87170e4a13bc945858f0b221e3c17095ff0f6e036495182ad0742416c4f686bf13b157fe38187c307ca0c9aae6c8592b8f2214ad0d59f03a1512ea2580d8ab3f065cacd48d1834210ac30f88d0ab3b567c2c755958f96060c06c550f832e06d485d8e9aaa07065c0da89651d3553fe4fa81c9135152067c485d11f19510e8228859110a059402f84c10bae510a2d3c5db02161b6425886712a6a1b2c1ff85a70f9e22c40e881d71192059c215546d82ce0544720939f1c15084610a82112add4ea625893a8a89738349cfc2e105664e7aa21c1d1032e250a9ccc19315354a267e58576a50f00bc968502ba0564dd213fc27f22fe2bbc11a52158ce21b647965193ab9a237a4eec4910b2d253e96b946c8f4b55bc81f88f72531199e0269398841b02a405789dd041a386c7cb8d8a841b277410680af0cce36c40578165192a326422e80450f4a37bc24f9163234237cc31186710daa24e414c82ad05c2080414780d9072a22667ce8503238d1e96057919d1be6021405790450ce2110c42987a5248e130c6f847a58daa19c432284b50886216c429893b11ae544c92386cd22a6150c6f882d5008e367c398c1b50145199e4ee820d015e0bac8c992110ac6021425a845d0c8a51d446c88df204a24ec41f91631dd219c436a960b129e1b2c1ff87732342188cac486670cd21a2c39887e904ba0ab43d2889905b5468623d8f60a32701344ee820d232646fc338802f010a3b9432286d52c164c444a7854301b20b54ad0519393ba08347cb919d1dd13d86022849f08ad27ee2ad81b51ec12776106845d015e277432286df107a046c23d85ed021a27e44fe89ff04fe45fc3818827136a27ec3318a0093bb277405792911b01439e24f916f008a277c31186350d12450494349ddab9627726a0c5e7271131be22e883c98d71e3c2bb49f7805e543a4eec20d08ba02bc9488c7d18f6011441e8db713ba36cc24f847b2bd6115c22a8db50a06130c7b18f9c93bb1b64495c173267520f623d91ce90771294ae3420d815e083441d8eb71b824844714483b896a02bc9488da925b2360a3cfd289125656523cac551288518be01996088b5f45347af9130841b562c106454d8a1a27da230c54f29fd106e17082b307260a3a186c30d01450ce60cd87870a8e16ba106c461067202bc1068d811aa236ca1c7c67b23ad0836106845d015e046c1c78d8d0bce043423d86df13f227fc37e860e871f12d401b8165071d0ce62308339015e360410684a108ba046c086841b05921efc23d864513fa45fc32486770d65106e0578d81021a046c106845d0f2a361a19cc461041a572c05795eb1b6a083e2619248841b02bc106820f1b0236446c685e702d21b6401c84b5021a13f426388f111de218446b9230841f02bc4ee8d511bf10836057849f21ce36046c8854d015e361c36c8039096a110c2f6810d098e23c447788f910c221bc444820f053257fc170808702a2032c3c380e11b1e0834261883b008e3504051420f896a1b642f684c711e623f44789025021a361c6378c6b0ac655c43c7820f1afe3d9427b85350a1a538c6c7420f896a1b642f684c711e24094ab7862f0c5255c447c888910c223bc08680390886021c0a880cb25ce03843b785490672083c4a988a710760144027841b107915366378c6b0ac60aa436c84b5088617b4a2584c7001a004c47888ef204a531446b95712ade1dbc12c879f0c521532873c4b5015e277464bd2d91b6d277601b961288c3117405784611be6277464b50cd8716053264bc0af1b1637bc6d88165006e046c08684fd23260b2423d89932902063a4eec0af13ba37ca649c19b126927760578db108ba046c08689dd059211ec32289fd22fe192433b95a493bb02bc086845d01b21e5619d847b094227741a586370e9a114a230c0af1b62362c0b28037010a324c64b84b5088619c415593e510b6214c42b8859207e544c86a88850a7643342b1849f0236043423080d9234248542cd8df50dae540c2f789390f1e1e543b786290a9a03840718339041e13dc27c883b1eca1c3c028804f1b3e22dc20dc41b0332074a230c2ab27ca215c86a885311ae00dc25a957b1bea0434af0800d0196118412c8d9f0a1237c40da959ca19b02bc6c58db105564f9442d88c510a619c40b280851bde491c2a18df11b3e130c0da90cd05c20acc1c990e70145433606c81950f420cec866838b079148563db85f50b1e558c27b92151b3d4686086844308ba46846f881830a1a265c8c090370f95297615593e510ae43540b2803706765784075801709ee087c3118a5cac2b17c437184d0aa1f17b4a8756138db20aac4d65611896a14347b587cf11ba245c2d551939bde362c6d8816501b2065419d95f110ae216486a8fc901d2464c06380cb1be2367cb07c55b036a051aac5c0332b1558361649480ac17013492cc4b524b1562e1329394916b22d47b551c1806647029b3c7972b154a3e9479366ac130134132806f80de454a80cd15320321a2ab03d247120958161c98194ac0705d4b00c7a10aed57fe0578d7f05c24e7e2aa8183273d57f63a3834aa383) (ReplayFast.packedGroup 6 0x169ea08894a89f7045427d454580be13041fc44fb864e01c2271c26500e110aeabe8ddc87f3559c9d194de86e3055ca65430d8016004497342718c4645dc2c7426d80be1304a50826d04e20c3219fc16f2c010c36916830c86170c2c4a541d3836a566a070c2ad0f31017610680af00ba074c070920f1b1103860e9805d09620834907810b006217b42d784c9001a23c4479902510c2409c03880e11c9e05a488e40e1815e127ca3680e101c6084427b8e27062301148e341d380ba1b6405781d306e2046c907810d062217b497588f311f223f4444833e862302bc0a88311036a35fa1b8c1d300ba19c4057811b241e17b46c7810d06e23634303816907f10dc605781d300ba483c0868d8f0bda046ca7488f111e623e443788fd11121e1c6bf833f02ce4e7c6c3433f80be130436c812b03a20c9c0cb894b061a0c544e041d7862a252a0e9c05d0db202bc085920f03ae046c19f85ed03a605a40a88311036a383a19fd20f015e017c08d810b09821b6424f854f092e17b497581d311e6053c0a88311204e23f40da81b9036e329cae990ad04ae09947028045058a0cfc1b8847315de1ef47d3823105c61124ac143718a9e14242da91750a690cfe26093412acd075e02e920f0216017c26086d9096219c405782eb023617b497588f711de23cc47c893b204e23f4444875103a605a40eb86071cbe333c4b589690b5e42b413592e70b4e0c9e320865d284a11ca0ebc05d0db2042c057811b241e17b40e9831125d623cc81388ef0982127c0eb9129256a002c008853b25cd0c464a58315062226a40e089f483af17b497588ef11e6409c894800b00224b9c29d810b00e2095c0e9814f11f22224478902500be13040cb81d7082a0cfc23980ff0a3613a42c8859705c218343c788212ae20a64193433f8bda4bac4799027021601c447c8889032e075c1b988ef2252002c00892e70092012c2b181d302a2059c25886d90ce223dc49d875111fa0bac32087bd2a6a1b2c1b2835f07e61dcc0dd833f19a222c41a688c911c610ac27c946a867f1b6433884b10ea20bac2d3939f1979074e25886d90ce24bac47b893b0ea223e444488f3204e23c443090250062042c9c681d103b2065c1fa894b062a0c2c894922b00e2521c4ea804b00920dcc39c8211076a3eea095c6d925d623dc47c888912760744a72953480bb0834057805d1b16379401a81650982017c82295c510b6215c42c8dc1207e435447e8885008a04ac08d810d03a637bc27e85e301c6031c0158aef20f1074e057810d008a1b542608c95193219c4340849f0a9e125c2d88197036a367c06580e309ee439c4ef85c90bea16dc31181d31bea1c0c51987ef2b1104ae057820d1bca02bc6f8810d28850176338820d006204ac6ab8e4d1aa6059436a90451d2a214c789804506e23dcc98880d9058a138c7ba84c309f6250c8228857204e35546ac80310216009c023805d00b601a412b8231067e4f4227dcfb12a1e540a271d04510b23f24442885721aa409c4298165010a00c4085867129261744923932509f614040ec8447002200643c8884500d20384454837306790dc60228d551ab202bc24f91a105c245cc33f8898825700c4085812b06e2395c0b484e309fa566c0cb81b51c1a032c436917a89c7395c0b48671015e39642e8811b0c0e0fe6964896b12d2581a1b8c12b021605948228859110a0dc4acd80af02361a041758197036a073c0c7809b131a0fcc36a899f0e060c8c18f87e71312262c1b98241055a10ac44e82da86e3411442c888502ca042cad085d70bc63e12095c4c1021602bc35f86d50236138c2a792b50b6206d470681510d7e02bc340810b0daa046c27184c10a9e4ad42d881b51c1a032c0cb8ccb198e127c02f80310ce21514239864115de186c3de8f9b047a0b8c2dd81d11102221c441886110de24ec81380e301c2251c09590bb0d9a01c4894873909f20cdc1b8877907f2099400780491c5222dc02282370e1e188c30945bb89823834065854f0062042c2e485ef0b7a39742dd831f102648ec2c7886310e116ee4cf818d086a564a2d8c05f0982252c18682e3062a0c444e087bd145653fc32b865d143e28a451785f51fa9151628885170982153c95a80af0236127c02f94a1036a16d42dd80d70a8a11bc3e885b10e0639743e9c5ef143d16c626092b500be10d42d847d1999206349ac45b1893e1edc2c78833106a112c9f6831f00560a341f4454595de119430d802b1f3601144da82651c51138e271816702a2512a271ce591996331c02f84c109c611cc32085b10a8a43ea2d8c4c1032e066c4a58e0d05c615542d6c7bd2569151625b86d50062042c3388881110e220c430893b204e48ac36686cb00e244a4a43873909f209043e987d104d6003c02488b70e1e189430944e39cb21b546658cc7021619c4271894b062a567c4d444e38a12175c25b80310216065c07f90fb0a36220443f888309c6218447d902711fa48ac2d685b100e244a4a4385370e7215143e9825d06e2003c02486630cba22dc472870e8d7f042c0b2904510b2221435f95a08f7b186c32546bf8b92566c35f854f0d02042c0b2904510b2221442b90d5204e127c2608031032e06d40e7841500e248ac12b84f70b1e16443bf818d0f7a1edc04d95fe8d7f042c0b2904510b2221442b90d5204e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f229d9c35d0e5a146a9cdcb5d17121fbc5c553978c961c8c8c6538d8bae4eca9acd2bd02e657d2816c04d205a3daa9a0d14125694c5612887bca59b14f42e992e8a597511423b8059254f06747aa529faa6213228c5c25923165102937c70b27cd48ee0b2893f208947ce3d991f2a343188c9955177a65640f43548596a21317b493791088eeb19e42498059282a1dd4274846ca2eb02cc106514f8cf6156c25d91d6a23b156ca1a50bb85a2296a79ac4fd1e6942e693292b480c7007c03191a508ad41e633d867d0c7d412633886db2241405e0d3914e9fe7108c2f8948c9fb306d42e14fa78bce1bcc9e388f1120e409480b4f55a88a4544a0a4f2d8bc64ba277bc161123d355e25892d49aa700bc0484a7182fe4f12533c4a51ea9299602994608c3b093c30e865094b33f64347480d90521d92403c1c5254d1fde3b1876b0e2a0d4c32543af94b20ebc3fb8a650746299a3fbc3b5075229c23f8c7f10fee2f8c3fc8c548fef1fdc4068bf28fe3202440387f117cd34f6722815d1c111dd69059444871b1dd41c64d2d8c76011411a4057807a08d41bc827300ae53da688c161011533d62f4954c99d313c407d80d699c70ccc19882b1051d337602f84c108dd2f062ad8331066a2f02668c26504c2320a667c33b15c132f619983352799329e0be87388b6f0d6c1a785b7197e0b1c13e4c8d8d42071a35fcc8d0d7e32f46534cbf86660cbc31d8236997b0ccc19a802b013222a2653c6bf06660cd401580470b6204646508d35194e3464019825f00da21248979201014e3352653c6bf06660cd4015805f1abe16c46508b4d0532376c15d8cd4969b0d6c1a78333065e2d32646c0b302312f060d3814c80cf003c0334bb185aa22a633d95988d7f011401f80430d7e31b46508c7f1152551464146bf808a00fc021811906b60d3c1998331065e1afc5d88cb12396071c4ec8275196e32fc373825f06762b8456986a515ca0e9c1d98ad503d6290a5d8c9ed115200b40468857204e0114857889d1a191afe08c86bf016634d25adc33306620a64170828e8d7f010c66a804523523462094c8bd11e1046608c82eb098a04a435f4b5585d60d6c1a78333065e0a6414f8cb1008a2d3613e823094f31f944174a738dee41b24f6c299038d276616081c786660cc49654129838e04a23bcc1512879071e15f8b54838700c437b8269273506fe0e181c7037e29e20e1c9f303862642094c9f7023227641758359069e10e44a38a730ef2014c08c841f092a19bc175835b069e2d5414c82bb04ea27b40948ca104be3462094c119083e0a641a7835b05d609d44f6894700be2d3422184b106620cd404b8093029a2d6c66e929f010e05544788a71025228e25adc41f065e097c63a81550676299a5a6cc8d04be344a3bcc9f70232251c6a586f30ef22d5415d8b4c96ab251c199833101320a3a5a6cd110232321c12f80332736017c69e4a73928e0cc41998099052d27de1998331259927b6198832f157e024c7f949d993b219bc3388d0906660cc44fb49d999ea04644a389ed19d229ac68494ad13b20a8c379804305d60d6c1a78333065e3cb4311827d046d29ae02182cf0b6d27b64a389ed00a631ea4f6c947023200cc37389ec93ef0b0c14a49ed8232097c9cd89d980be33ea4c5c4870ae9251e021905c928700bc98a48e58076218a458c4b12b9116de199832f0c7608e210bc037282d04662db8119042d227613290ac842f131410b805f1139085e0578c7b069e0d740908333066a00ac0228ce90222085a44ec20d19f504662db80af113a22c408c8c6d02ca411442c85ed021a571a08cc0af06ba0d3c19983351162017c0158119008a04544728217808a1c641ad834f065e1da413d8265042e11344da48e5a87e32c210bc265138626bc4de865f042e270418f89aa91630ccc19a88b111c63304822810b237e215c0239027005601c402282651a25238e262820c919312b44fb48b1815e31b4ae58c8c91530ccc8e5489d815216da094c12911652266a1688f1120e05a49644887806a022c42c8885276521b601a8ef690c70ccc19a90b8908b12b4026939724b5204e1a7835d024116de2d885b70b9213141998335018a320c021802b008e017c69184ad09921f469e488f28ef30ccc19a804300a600aa2dbccef069e0ccc1ae8331066a16dc69685e70ef20294641811902d2042c4cc80430126534a3ccc2d120911de626286be8b6f13142db86bf8b6203122dbccef0bda16dc1ac834f0316129c39c86bf0a9e16543db843f057e560235fcce319de054435f47398aaa51fa35fcd2f19de0d641ae8ce30376066c51e45b799de17b468f8359069e10e42628331065e16dc39c8b9b177a0eac1d48a790d7e2d6a39cc331065e1ce45ca83b7076a29cc35f8b548e730cbc1d083a507462d3453586bf81260b4ca5680c48b770cc419785bb0d7e2f041d08bb08d7f0cc419783a707722e522ddc331065e2e6c5de83ad17c916de68f8359069e10e467784c50e4e1c64198832f0b6e34e42118b9b177a0eac1d483ad14f22d6c5f280930f8a162c3549321018916de198832f0b762e6c5de83ab07520eb453c8b5b0b6e2f922ddc331065e16ec5ca83b707720ed45398bc10b6e2d52309c093032916ee19783a1074e0e941d18b4d14d62ec42dbc0930f6606522d8c0532be5) (ReplayFast.packedGroup 6 0x12647668d391a761b4c26984dd09be4d7c7d19127254a114c71f8f051bae140c28281650216046c4c98581092e19bc8f5932f1ea54d7e26f84dd09a61b4c24c8d391a764e1c89a933d007e011471f8dd71e0a042ca02935f1ea55016338932ea70f34e469d85030a0a47d4382532f806a05941558a5d27ca416c05f893910ae1e3c31190d52ac6114c74984f728514ace959883b017d4c2605f8299054e4c22993c10d28514c26a1e8f050f524b6e33d9476a59700a40a652b39ea650f415580bf2ada3c1294fd02721aa392291cc4650c9e0d9480a523787f640025c9c3c307622e4a91ac1f70871441e25e84e0972f0e6c883478d8922124c3c647f990361f8a1dac7f50ff22cea1d1c3a3077a0ed45cb522b86a60d9409051f58c6247628f9c03f2595459602f9539018943a601f847700b2020a83fc26904c236f26efc19b1bbd41c625291f28b6f01142db480786ea201a7b4c03528e53cc60de820c92b70b044ad4c258bce5262474c8e9184932fe2fb8f30901b0e0c40643fd808a32fa1c6c3fd071903ee07d92349a0704646814d738d7e35ca799c08720fd3b5e25b93869c9300c49154de1892a48e26a5c55312631e0c24b484ba2fe449a0d1c84b034602ac06c406f84d20134018806e90973b5c6f089311e6639240178d4b04d23da44254f6da80a3eb27b4ced7022237827add0d5246e01a26a5c1a301b2126449882991e1e01141008d4b08b6353611a91650471352e0d180d912623c3c0228ed71bc200bc79984991a9a352c31e8635097a55547ad847500ee4d3c2a284e926c13c262f192da9daf068c05880d89d333c2411d4931834602dc06c48c989fa1b3c920953a8d9f177c49841a38d9e127c0d18f6d1bc2505428185051a9a352c01f8059288a11dc0ce91410e5e19fca0c46cf83463db46f086cf1dae3da44648e4920e223c4483816908ee4cf427b805909463da486b83f9097e11b42748e98a0e312c4367925b1dad3db67b686cf264e3b5a7b6c6cf1dae23c48978f6d208a39227b6c6cf1dae0454479902700e209a40548f329ecf44bc7acc8f125a93a66a0a8925a88a1d2428346cf8d9e029c72446cf91923a640d1892507f212fc2a785f7035a54e495a80b30b860b543378f330f9a12c44f386e70d9d3a6602f81a2924b12bc2e980ad1bc213244799027016642bc79941a38346392449285ed1eb612b42648f591d3237827acc8f3204e4c247ad4e99834602947244925814e3b5a0d1cf5b0346572c76b48c99aa23da20d1c1a31eb602b44928de08347068c6f080ad265d068e0a78f5b11923b5c74c95b11eb615540d1902d07f2405c91a904e9d33056474c4f318a9e4aca786c4b3009a391e2e9929e9bbf1e1c2ed8151021643a26a4c6d92a69351e33884b728a1257e22195128eeb133427b90de87f3377c1fc80af1e610fe61fc94dd1c8e51fc06c86e705d6377c49088f111de44bc46b920122a63c3400089ad26c60a647b685658cf6080401e80530c7646bc8c4802b23aa47d21fcd4dd1c8e51fc06c8ddf1a92351c7ac8059007e11dc1fc84a1236651143ba8f0d0c460984539829d1f5a0b540fd8297015a55421fccddf1eb211dc02c94dd1c8e51fc06c84b11eda0a941fc90710aca55bc311895e8acb51fc06c903f11ee4c621fccddf1eb2159423b826f07f2469466e43f99bbe3d6423b803f00b2511424583f88acb53747238f6d054a19c46ef8f5928fe036437382eb0962021478682d3240200dc42d912f217a419c81f88f12ade4bac3119445093e3d9c2b288ed0e0e25f24afd44508b2122c4af54e5853a1862a6ec0a51bbd240e3738261124218b44819528a34f00047e0c00d1dab05a48794ddf9bbe391c0548f31014e53726efd4ff1bbe4af47b34ddf9bbe00bca7f808d05323b547b68fc1234e3c34252867b1ffa0804359809f24ee456a8d3cfc129d223cc8138ed51eda12946ef802f29fe023414c8d491a8e4804a728f31228e19ec8e58f590d66081c26091a69f8353a447990271bbe00bc76a8f6d1a92351c31d86370c623c348a094e51f82486c7ac54ffa25e23c4a74d47f25320362a72c2651bbd537e37e87b3294647caa59c4a7030e42da76aced51c8e377c0548f3104d251fc06c84b10db2377c76a8e47099623cc81380a729653b5604494df054a3cc4a3f80b300ba3b52a6fd47f01b21b646ef947f01b2537c017808d225e23c426880b30bda3b52a6fcddf005e0234a3f912f11e203644f38f30a9bb3b54a3f80d91bbe534e13493b480f312b403c4f358062177c0888f34a48719c49218fbca9971ca431f547fa8fe02ac72354b3a1fe3b52a49c427017d51fe0588ddf005e51fc37095551eb212e423a93a329263db48e78f0d20da0b5433d894b29ba475aa49d47f0162377c01795551eb211d437082a50ce24d8c74a885b1e1a508e81f9423224d4b8633892e0a90f1bd4a59547f816e3cc2a36c7290e2a141aa30c475239d512e30b869f2465510e07f814ca88312e4030802501aa146c236406180c2034423680ff0f951d1623a849b0972125c2ca85910e8a1dfc281872f0c363372881c2b9220550f615682a11ea550d629589fea85b05dcaf854258a1a1bb461b494d929a4f3636a86450ce212d4366530388221f7a787d3031e1d4f2614e82a51e454f16396851c979314c44ff4bc39786)) (q (ReplayFast.packedGroup 6 0x40f49ec81871d0e50dc7604cbf8086174c97588f311fa409c47784a708b613dc088914d215a14e429a830d0cba1d162d18ed68e1b010c06c84a71a42347c36f84d111e6409c386845b24ca42b48ea826526bd1c3631d889d1df114de12880d903ba0fe40958e330086174c25380b9288a3b0431194371d0e4f6414c876b0586068a1e0c12b014a38ca0eec3c10bee3b040ee8f2b025638cc7cb80a51b950f062a783c109864ad21e0cd211a3e04ac71981dd1e56153c12880d90a6e068c36c80a7014a3b043338dca83bb153c0958e3304a203642538d211a3e12fc24b83c10a6e068c36c81dd288a372c3838111014e3b0408d861b8bda287a0eec12b1c66094406c83c10c36140c2a784a71a42347c28284bf092e14dc0d181dd0c2e3b046f0872f0bda06043c192eb1d0e170c47c819711121de230dcd1f1a42153c25384bf092e14dc0d1866f197e4cac2c78ec10c2e1d0c2f6863f0dd642348734537894e4994adf932a878304ac71984bf094e153c24b825101b2348468f85f50bee02fc760810d0782499499e932b22ee56e4385876126663f5451743c1817e04ac719825101b2068c1e085370b0e4cf499593330e1a3f543b08a2e8a6f068c05f85c90a6e13dc97588f311fa51aa29bc4a72656165c3bf914a84a304ac0558e328257022412880b102550946128849b1b9602246908d1f016a12f4760853707f2153c2f984971f2e3cac23a874519ba063430d81b5256e252a29bc251016a3b046e58537119e3caa29bc251016a11d403b85091d82372c085904510ae409c47e80710236175cab286650a6d0946044812b84a202b471980d904a23b040b2810d0256572c795412b8bda127c6908d1f08ee5114a0a84c119ba1414281864123ea04ac0d141dd8bee153c24986171bc21cbc0ee87830b85094624f8e3301b2348468f80c504a2153c26192b5202e497c74350178bee153c261817d202e03548768de0a4bf57bc7b44f0d91e24a62128c3f90ba638cc12883f9095e21b40ac8e872a4a3c3481b80771e5509461fc84af10da05641288e869e1b117401a80ad1b963c3492f891f07f23da40a7854f209e06b474380fb028d09461fc85d3095e132447888ef225e235c1288f2b1e1a09646e58001015a50640454251898a50f42aa84c100be54948e4903708e609442d6543d811211dc062541982ca3b02a02cd511e5d4e1e3b08c64a6bf0b3c77c53578ec63f5439d86aaa65f09140155309a30240dc28c84ef02994ace3c187dca4ff12c492d527b8676001a8b9c045040245cc1589543091e19f492acf9d07761cbc3a682389137226c16d52278c021ecc2c950c78bce431c92d5219891e49ea8c6c58907be1f1a8c5c03311462294446902724a9088633d8292843700cc03440078442001c10d51158f164632879d0f31dfe09a46e150f384c209946e84915896624527f3c5d70a8e066c25994ed2316244c00695189ea71c4c7f34f518b6a46027a6c7290e46158252cc907204a29625efd58f125d2f3e5ef8bcf0a422f52597c65b165d3d1e25e849696572cac7a38b2d0caa2cca7a3c6630cba3162595c6650cb2197c5954f3f8972125a234d037005611a488a4f0586be0d4413a4e93857e0a4271fd24d2431375e926927e9a77055c87e4d39a5ce489a467c02f128902ee8978f6880f301e405680ba80f302ec05a8f471bae34e471f80791e7e34ec7a688cf017601dc260805f1d2617dc2a781ad0b8642149ab92b49d2702ec7a89037095e174ca92886d02b23a4a69dc0bb1a763d1c6a880a71c7d34ee05a80ba9193032c2a180311191233e6eb88cf1c7e34e605380ba919f3c147a380bb1aa23d344678f51095e174c436817102b202fca938e92919f01e479f8d511e9a127c01880bb1a7234ec2fb854f097e125c4678f5324ca49f42c8858f09621b7c0c493090c31233e6a88f4d0a9e127c03c8f3f097e125c05d85f70b5e011c0d685c30f0642143ef40799aa23d34088803101760134816925f00f2233c7a8891f1ed217240b892b31d253c1623a91c31e7d3b3693a885721aa409c085816509fa392252ec1972b651daeaee92ea817702ec7a38ecd14ba375c06285ed0236042c018870b0dbe3e5c26889ff143e3cfc47888f30c1a183c260805f10c2409c47e854f09f6453485692b51456003413284650f7a3c14509835327b61dac05f8a2f0a46545a52ec0a5287e38fa468c1691e6911e68d28b5281773b3452e80bb1bae3d342f184fd021600c40b480ab1c7e4af49ac92e910ae21642a190d5110a3f2487980eb228a4f0c2bb80c907720dbc1fa88d08177126401f8479254a02ec22a8e3f0e923d3495e88591f92221442b90d5006a13dc0b48d391a7643cc08685e30a0e031c06580eb0aee07440ec87291d26065c1dc91c5072602fa52eca5d0162375a52ec0ab14ba3d4c766932f08ea3e5c79f532f9d9a042c03291cf02363c1413c8265136929769978ecd1c7e059452e8f05008a02c46eb935f1d9a375c0858499220e11542c3811b132547062f984bb09c129767668e3f208a215c86a8165006a12648e08dd7007e11e422a810d09ee29740719429017e031c95c8e92a38338fc9978ecd23824d7e23a92111e7d4706085904510b222140b28499220e29742e485f3017e07447a891c121fa065c79f8e930aaa060ca208146a65f) (q (ReplayFast.packedGroup 6 0x27b4162431f858a0a640e3831f1ae602ac66a431f861e0b1414f8cb7063302ac383431386660cbc0228230861f2d6c162c3fd015e0c3c1628d730b6e0b1418786bf07fa35cc37e8d77069e1c643b283590e4e1f7c390831f01b20b2405785bb06b609ec68a826515922b3c56686c70fea2aec1898abe858b1c841628d3f11510b161fe834f0e321c043b283590e4e1f7c18f830f0dfe068c6be87210d7e02bc2dd872b0c8a160c18e8319058a18fc68c92a104ca13647f48b390fea2cd22c1cb65170a2e0c26c87f316e50c7e1cf830f07fa1c9c38c8331065e0c7c19280b701660ebc5a88d73041a1a5435186fd11521f14260858291530c3c35f83fd1aaa1bfc6af4841898617dc0d690a6861f0ff418f830f07fa02a4059805d1a051fb6311956e861f1a041fe872b0e320ccc19887ed0c7e011418747ed869e1c641fe87010eca1c84057835b065e522413d88410fda578c68e484196fa2b3432b8b828fdb0ff4057835b069e0cbca44827b06b21c9c38087df15060ff4057835b069e0cbca44827b0e321c043b287210fe61fb495084d910811fb61a787190eca2de2187d5a3061e0a3a2ddcc950dfe32821fec34f06b622a41fe80b104fa137437d87190eca1c8464692a087fb16ec3f68cd507fa22a45958d5f166202c46504b31805e5552595c8a90e422cc23f6c8a90e4234fc2dd8b2b18c20ff46558cfb224a1fb2655c0b51151318645480b519552cae454872107fa2cac1ad834f01621374636827d19ba09a49d58cc0965722a43908b2b1663137466e4b2b8ce20ff445486d306b60d3c05884dd04fa2cac65f868b126642f49f24b2b91a6216c81f8fbd0c4619c474a9125224e344a3f6c5b118f516ee05588a887fb22a41fe87270e320d6c1ac834f066219c469a86fb26ee071c4ec87210fbe01e43b282771a1a1a843528d1f08764a8426c85bb0fda16c469e47ed96561fb21fec5b11906318445486d306b60d3c390827d07fa34346688d3f1a462cc49474d3f88ea33721fec3fd1a6a1a2c494804511ae32f4a3a8d2298c322a438c835b069e0cc46308d350df61c8403c87650b6209f469e93771a1934f631192a119a211d4631cb310ec22cd2630c8a91683188c1ad834f0c5a3434952827d18c52cdea0190929663191469148a991520d6c1a785b104f922a65988b3711522d041348c9496832cdc4548c610e0d22a64548b37966234a2454c8a916631afc340870695f721647e486ce95db257c42948a991521c1a573c03520b522a657386d306621c844fb89d91152071c9bb80d905aa1a943508d1515da0c0457d85b1114644bc6648037192a02441e2918a95f72bec5988b37105219545a04aed86620cbc5768d2186620cbc1d383b915a52b9e38486810d7e35dc6948359069e0cc419789d9038e10ec06c86a508422b5457383ad15f532fe311862d18fe318e02294f498c31a0435f8333065e095c1308d15007a402c1184c5f86620cd429d8543266a339262ec02f0c3130be31b8e3e96ff37440b98d84962f3b246178ec695f305647474aa1a0f20a4a543ca89152a159c5504a57a956295470781511c391c7e38f850683ff00f40ff4a5582d22be2524c15d1c0d278ead389e28adb00d4543456b8ada295a2b4c56916fe15ac2b38a488ad32c5c593856914a9304e9e48e61053e38aa5bfcc13149909be2aa855101ad00ee01d8a5a83ff09bc0ff45a18b42293254ccd8504ca3892548c4a108b52a1e0b992bd240603aa52bca99150e159c54841f180fa07c426e80c48b43295c2d08a3695072b3c3318b7e948f291c5414c4980520a5a617c5d10b9a3b1251dc5550b1d235646a8a3a93bb122c4ee4c298ba641622b6c56d0ad215ac617456d985215b46244c5b82e204aa623cda11b1a057c6ee4c13961e15b45934c11880a06ea0ffc1ff046922be4578c1102e63a5a608c8af1a79303e1068dae96ef083470c4b2f891e56a254fc2b121852a76577958c94a71d543ab882e949f294c54e8a4f0cb2294254ec66525e1294e5298a9f0cb62a72523ca470cba29fa595c7f30ffe318a545c47b093243d246ac8d51832197c60b48af82e2056c4574a3f8fd22ca251dcc13181e19646084841958a198c5bb47ed98c2317c3f68c468b3f2cac7cf8c5d165e316a2cec59d0b3e2a2c2d48a968b3f16842cf8a8e8b3b28f451d859d147d1f4601a93108eef1ddc15082ad1e9d1dde71d82a31cc91c36124932e8a6f0e1499b807b277113ee01884fd2a7510463bb884087833ec443f938c84a31b743b08c6683bb12542e39039082217e43ef412b83ba0294719812b1e5e4afc0ee80b101b202b4760812b24fe3cba0eec1dd04a20364719812b280909466e581dd1c6600bc0958f2f04a249cc42b902711fa0f04795847500ee14242f1811500e214d413284f71df201149a743c19b960774719802f02563cbc69f8251816a3b020eecdcb015603640ee8f2b095a04ac79792d5009a1f420eecdcb0062130402f812b1e5e02ac06c80a71d8204542f381dd24b6442447b88ef11e6002c008893b204e23f403884fb04ae099477c86df04a2121c29e85430d9a0fe474382d5036a252a128d2e7034618ec83441dd815650aa095c3c11b9604ac79581dd205a0fe2095c1dd07f204ac719804304a2036425385d30a6e372c38681a30db232fc311876b0532) (ReplayFast.packedGroup 6 0x440a204c6f7008a08042048eef08ce00ac02f892b1dc1119e77780d508de278c2a18afb1ed1102637b80451a12342c8a08503093e115420480d508de05647b4933b10ae3b848139415215e36da204c4f50056142402384671dc212b49c7892087db0a8414e82eb0532102433d81c70d3e18ec25086310c6e33ac7598eb70dee0fb43958eb90f7e450495a850313ba12ac2c7814f006a519a395c63b0dee071c33d872b23ae12ac4958eb5097e0fbc75d472b8c7633ac926872b1d750fbe2e6938887db18ec75b8ceb0c6e12840e3867b24160e5455083ed07de3ae404f91d7185e14ec75d93830b9a23c4477912f120e235c48f85711b5213dca0a91fd1d690fbe31d8ceb0c6e47d499d84c11d690fb633d863b19d6071c9058395052a00a425087ab0d6218dc0a783ef07da474c1bb902328fa1e348fa4b078a2211ca395d2bf27051a7e14c8409053a18ec34f47198976155c24b469f816236a401795551d6a34fc5778fd722f1102614c829d05421a7c33d87191d721024359849d1aa23ada204c719053a0a64150869f08123ae43da8ebf038e33ac3dd878f0cf600d40b9872b08de0e4c14a8029040e471404588591f923a840da8eba8e5705cc01a85430bc24d3238cc299053a0a8434f84090c7318e457444098cf63b4c75984090d6612748c3437984720de43a3834688130bac67b867b0402456c33d8ffb26ee102410081c7008a34b411c8379048e015c13e469f894a19ec35995a50f723acc02282011a5a134e8cb823888df11bc3958e6d09a6365438c8e77054a1a7a38cc7191cd611bc14c8ae88e331cac73684d31b2a11bc14e869f814a380a269c72b1cda11bc2698e77054a380c05584d31cee1cac736846f054a380c14c804305462d02269c72b1cda09a4032846f0532336c66c84a10cf62ba47358279053a0a6c7018e6f207a010c52d814f1cea2c1c34f86b10e320e549058b3509ba134c99e84eb23ad1c6623782990cf612843958e6d04d2019457482791cd60a6c737829d1c06010c583869f0d620a545ad84dd09a64e8c38c4b5b88de0a643958e6d15d239ac14e8e0300860a6c5a0ce6f14b639d481e814f166b3cd4739469f88de1cac736829915d239ac14d8e6f0d3e1ed473c86f516692c1e33d84a108ae1abc35984dd15eb1ed43854ae98cf612849bb82010c7601149544a019f5a1ffe007907c88df280473987ff08ea1cac736846f1cee1bb45748e030ce22bd46ca88d31d2a216ca118e6a8fff2ba4701846f1cee2804739872b1cda39c489280b11b291a961af81bb129511be5008e7301621cac7368ae91c0636545988e7108ea473c13c84bd0dc209a402f846f160a2b0426f86fb0d4a2bfc73c8b090ffe1fdc5834b398a0647d259ace7916573f543b08b3a95eb28040588e7295d328040558e7295bb2d9c8968b04959b0ee42bb4abba1be131a541c2d5058645e2500c72b1cda1bdc8158a010ee2380a500ca01014a3652500c4b10e5639b413486f72836132a48dd4d1216d245e534909291eb49a449748a981e20472395c8a90e5523760b8886c915322a40548e02916310d441848a9816e39cc01788b1115239c405b8e7301120a6494c88f1225e247c52b88dd1cee130466d8cd90cf6566ca4190472822154c2a8920b2b49237605b8e7301124a64478912f123e295c0a788f3204e23bc14c88a91ce200bc66d8cd9282e0ab47358e6f008a0804856914d04ae011c18690b1005614ecacd809b2b0613b48b948a9816e4a4473947c58ce21b5480c472b815e365238cd58b1ce11c061328ebc8d83552c39746b98ac652aa351c0710a5619aa34ac32907ea3ee432f440faa12270207ec40f01f9197e39b83b9067919461b2827c820304049874603a412129c31d91af24ca162c7b845bb89ee46822dbc50d090e11fc2e985b7122e16ac35c86c125f2485c22f45b78a1a11fc46e88f51235160e2ea961082430c3c057812087fb150c974433586620cd42ad9334874300bc1accd11063f215c86a8313819613ea13dcc5f0a7a35b2090c30f0e320d3c3b482c50e560d6c1ae80b7016604646818121192a045413d8cbd0ca211ec50089ff0cb227f213dcc95058a0d6c1a7804504f6345413289b513862704226865f13790c3e18f8d2902320c3c0538cb6861f0c3c686831f1a5216c464183591a460d6c1a7827d1bb60a641894359861e34340228cbc863f0c3c686831f0b6e0d3c1ad827d06260a6469a8b4119060aec65b86710daa3b4218fc30f295a3432187c5b1061d0c6624d91c0861f0d6c104834f04ea1cac38c872d06ba3344187863f0d021afc694831908ea193422487690a3a348c7ed831f18c601e218fcc83069e0d7430185f919de048469781150a1a26e218cc35b069e09d416283190e422d4a18cc71925f50c3e1ad8209069e09d41628719061e18b435f8d2906321da45804319858a1cac38c835b069e11d43b486510b3d0c3e668835b04120d3c13a82c506b20cc41978ae915ba0c3c35f8d351a52127433d89d90d56347c1d08af50876207c390859e861f0d6c104834f04ea334416286d516590b161628299038e0c6418782c505320d6c1a7831f1a6a0aac2c18d0c863f0c6418782c505320d6c1a782a5053a160c68c4319861e0b1414c835b069e0c7c1fe83191962160e18994ad04f90c66187831887fb)))) (q (q (ReplayFast.packedGroup 6 0x34f601a91b09a6b1b64a67421f854e087a653cca7214534be01a95789a5300d4aac4d23891e378268fc4a529bd347624f917696ab0a945aa4d198dbe54a2689c031288d01760de805c9a1b0ab4abd4d0b8066434a684c15121d533de22194c48e3b0a6c38e431d863a10f20f0c1e10145197e1b7865e99a31b9c30c4c4982d62172617c74d0695005e00b8218984714bc2988b24980712846174bfd86aa407a47fc8ff0a692fee706815d1cad2fde2a785050a061f825e5c54302ba1b3a5d2c67b07260b049658294972305ec0d2895a922b0e4c16092c28edb175c48a473f86a60d1c3b643738e7e059c1b94aad8eb21d545a94a85817e0a8403c476790221d9c1a88ffe94932fec3268bfc829731240a54a058e7a1da2455c2d3093a2462061c0c3149238e2414c2cb20791d0610082b927c11cfea4e837302ea3872216cff90a5e14cc5b743899d8e177c762437386e605940b48e4486e7527470b405580aa53da0f4c0b722e903ce2ad84c31fb1037606e8fdf0e7a30540f48b0b01e62f2c4148661183d07a639f8bf70e822e940f480df150907a606e81e9266103ce06e80f31fbd07a603d80dc81e703741c48741174a1cfc5fb80df150a07a455681db01e507a63f3873b18461d045d283b906de105406e873f17ee0fd40f48c0d039210b446688ad06e614845c88b0a83d30fd439f8bf70e822e9406f8a850fce1cec61183b906de037439e8c15104e07a460f8c031616085417e88ab0cbd03763a08ba5140a1cfc06e8bf698c30dbc10a865e980701ec08d4bf386a646925c8cc0300f63fda1b9cbcb06e6308c32f82151f56305218bc37f062e10e2406c73d10192d5e2a7859490bb21740474b4383ee20b49854a35a43e028a40cd5e5024513ee46583251032414c3c2878309f61c2a465c40710321f7a457c037260d1f867b190e08d4f128422a45af8c3a00aa1e9c3d3052d10a620f816b1f990c8e16686ac82273134627880117c10236046815918c222bc6cf8c7718e656f4061816508de00d40b8814f19a212943df93fd1b461a9c175843305920fc45ab94df119652543f08da70bb21f3c19183150b5e07cc3b08a3517e62d0c5c8811302120fcc12084288d4f367c6cc86f7006a33449fe8da3095e1efc63c8c750c320a6435384eb2892411a668cd9f1b4a1bac0598d99054a1864257908b093e33446d14cef8c024fc2675d2c72401337e3f2883299b71bcc152861894e73f54a1389de915f05940ac80ad08dd1a9e31d87bf053a337c275867b20e249ba061c15902e605942378089115e02346d08c611d461a9c01a8cdb01863a346758eab239e1284741904314e60a74130862305aa3eb40fd82c122f133ae746902b26c5030e0b9808d02b236840b280c308dd336e37b80c31d191a9e35380af1d191a9e01a86f708ee3a744d68299053a0a943538e82929b25348fe4cd98c8a464ca3a4cd18f1e40c265fc67b05824f9a65bd141296d32363ad875908d52ba615e8ae889d71e54a37408d89d605940ac846f011a31840598e8a98c71efc9ea4c6182ca056405a846e811b13ac0b2815908de02d4175803504d242b4424912f26c63a9c046829915d2318262bd3cf10ad2be613c89b489d705940ac846f016613ac63145af98aa315c4008be689d757b414c817102b205942378cab022200d425880b31d0e13ac74893fd15f2174c26488f111e62184813914d00e2003412b8c8d09c639ea275c299022200d42d791310556011c02688f111e639ec7448861204e011410084c100e200ac12b8ce923a2478c858847309ee3f5c2754cab822250c44f34c8da35e18ec27b91e10465320e9e788f298c705640b98089115e3a348d48e83006a12c4373861905320a94353c6391d551a6634c86a7092d3186745829d1d01134e15d820109a641a262fc45d0c8a45fc6324b8380024a325bec4870d112de610282e722f10f5e782913c86f30b0c254867b0d6601049049377040241a41eb837892a30d7c1a8827c8a9315244a848bf8b724d4a30fc61f117d2d960bd895a96b714f425b926a968312642294b358a9e4fe257dc10d0a71278e2e6853d1e2124ae25191f292370adc8f290468e570a7c095469f8cf612a424b44fb8976135c24b44f18932011483594fd21ea4a94276870d04f90fb60228f9d28b10d061248e2105320fb40d1829b1d7a02ac774903d029e128c1008041014a246c6db826900624e5477084c100be252c01582e709e206041a044f199d211cc3de939687db0924710829907d910268568d6109f50fb60558ee9207a02940a7818b1b6e0d0679a8eee84930a6414e82a505420fb468581a31d7a342410084670812092401e81ff27c208e41a084f108de4da41c994c30cfa03f439780d5238913c60ac8125254a3ba437b933b1dc2511402c820b08ee122c674846c89d7430c7fd83cf07a22cba124c2a507da0a6415081a3053a3af42048db705d62cc477082491ff60114a7e93bf20d509266848d0b008a19f42498467040253f4835823904fa3e6c1a0870d04921cbc255c4f108e5102615283ed0542068c14e8ebd08ce34246858409008a12647ce80b11b6e2cc477084b908ea4d3c27484eb09da11ac79f90750f79102614e82a507da3af477484ab0e521c5c20444ab854a0fb415081a3053a3af42338d091a163e72233c67f072a) (ReplayFast.packedGroup 6 0x3cbe14c8a5b0e553cae6458e9707f100ee15f803a9e0b17b46ea8ed18dce39d620f84d121c65232711c10d13a9108e20b8079084604aa6a2c4a71a6b153c261849699e712b42218d351c0933c60638ed499db0a7c657c5ed0ed532b60b486ce99531e848504c19823604344cf4c0f883e541a588c10d13fd29268eb855b1c09255619d80e49247107ca4646758cf62552313c039264d105e20f949284b320b4385422b810e08aa008c6e71ba1002e00580111b5e02bc0058ec304b2002c70c84b1082d002e008800b098a303a1b6d39107f1002e00882590016189c33a8053007e12b408c84c5124633cc6768cf10db219c4898821711ee3ac449d8645251a57ac9e686cb000201440278ec905aa0ffc30c84c3214a226c14c81b9036e0db413f836b04e63fd2491c6271e0a002a33acf051b55189e00582590022189c26289230cea10747654923895a19d47658eb1094200dc36f84cb11e244bc045867b2bd63b24261820f092e156c73a46758dee3512313c4ad1b56105e12486e72a790e1e74b90e68017105c1c382590ce238543798681195e00446c084ad0886046426287070c8a4a0c94688f111ee23bc0058cf71276235c29d93cd0d9647bc16a87cd0a12168c70f84c314ca16f40da846f29f2387424f916f1d2e17d43b190f51c4615963b08c5e882f0e1c12c8e151206384a1c3c2591c42105c31c841704b238540088d810c8a128401f8e1304c219ec1608b790c9e159413b8fbf06aa0e1c03f845708aa27f460c8623202a14ac52445658c8a385437b84a1098a2ccc581870b00fa1ed44df86b30c46112468c8b1112461494a1c441784b200446c084c5082e107615e8564882f096470b80111b0238547098ed113ce098425686f70c8a32a465688f111ee23bc4469051107e235c18483030cd619a48a991ef23fa105c20e82d505ae1d7c313800f0002013c2858e1f116e299410c820f0e1e065c0da83b71c3a19d44b2846e9e230ae48614f058de635161248d449df3156cadd909a9de330947784ed1854e0a6c70a4ecf8dd63ea244ac6eb250618b4a8f4485a18a19bc345401b8036121444a821c9d834a64478890717952d9e5b3809315013afe88a829484b302a412c4bab80864f72087c62d04c2043a5d4c53d0b9a15cc7e494be968719141308b3289e7218444690b284b300440528dab1b5e13cc6db80431d7e36cc9ee8dad0546279c12c88f122de4094ab7862309a5096600880a51b52010c6d78ebf1b664f746d682a309461b9c63e811913ce23c4477902510c2235cab8956f0c46116c27b85051d2e0d2c6da940d00720cec12c85d30a1a00345d58ba9169603a45a183bf17313afe22191310ce21b9c47888ef204a53e4890846f19fb30e46d644f38022029427982c30cf62de467e4b4f8c8a2d3a67ec0111b5212a46d586e71b5e1314327827904c24bb432288f715922ccc41f829b0e1619a46d6862319f31ed435944f3814a31f408c837980823ff49bb820106f2027c04c869f00561e2c279863299a311ec99e4c6ba45a28d25bbc5510a064d22008d29100212556161932b09ee12a481e86b3029e31aa48bc177229100465bb80108823065c0da917b08dd004648b8eb51d860044aa28e1880233b0c75f89171d6a3b0c12f8065098a12c4161804304f211ec0088ac11dba0a6c85d8ece821f1a4400383b90611004648b8eb50066334470c82c3207a097c4f388f111de23cc437888d204e3f1c038800f0016003400880490096043c14d950c821f053c67e8cf91d9e05fc237810f0a8604b44aa886b07f61042668c24919a1245e7608e1916ee245a760cb771d86351c75fcee10de612c464184ca9a8f18ec1bc49179d86092448b4b778152351c2628b77041a4a64478912f123e3afc77082ad042e3b3c75a82e12986570275fc4c5041a3afc8ce8eb49d7f13145bb929911e244bc48f8d47041a0a9c767960d2b81351e2628b772bde424a607c0af181d08d60bd8393293d08ce11a823304061d3439748a19a8e228418143e18cf60a5a0e0c3e127f506fe0df81c9038a07044cc4eab8e924182075c5870b0a0fc2072c0eb000a0392750c1651d3f17b4a3242538a061642127c24f04a600aa408c8111ffd3a765a98fd716013a5e24f84c317ed3a1e31695b525053a0e580864d16a52e0e01a8b829cf3188c9e94e779cea054c8104e75a06611ba5c1c08d012126b64d686d50ce23a5477e8b8325a126b67818f45006e1b7c4d64e7387fe226a738c47700ed39be1c9817b28e20a5a031c4b9093211d4236806308d539b624d88bf09762fda735c26904ca3c0271fc4dd0e0d197e1dc865e9c6710dc41c4e0387ba10e26f0c8bd11b11cae154872a8f031e048824ddb82d60ab404749598daa1b847a547a386aa3a7a190c07f064209f239bc0f30319197e39b865f12b21e8a6e5c17f0f3136561a9835f246935f61ab836308710c76411831c9aef191479b4b6183463c3c9808b608ca30d543284d2f8a3a03fc2e1421f8072087a677c49525092cd61568d2e922b19ec48a4a6b831233ba301c5f516690c96535860283e30c940f84b93877a2e4a464c15d11912d565aa81209a1b00d46864639859a18e26afc3b1200522fe24d9122904b20948c647f9880e1fe240ac4ef117d0cbe203881480af0cbc02b4d558db24f7a033c00100cd)) (q (ReplayFast.packedGroup 6 0x1bdc0c0903d05321c1c33a92f30a1d19d6262845d002e02f405292530c46199e0c0903d05324852287c47b15b9070e28788b682f30a6402190bb24a611ec35086a915ba2d9c5d18c1d04d209841e28dbc82773c0cac58dd4802f02940bc88a50276005c22e84a314e2029c00591991fbd05e66b080a5114a005c2518a7108ba05e409d86812006002c02084c520560aec383827f038637741518b8082f322940bc8e43002d04ee0528d61027513ce06a814c827704ec251801708ba19d42798a710016211422e800b23323c1209dd28311de235c47b893b002e19d425180410576080485b9153279a011c16a802b02760a3a2a5c2a31b7913ce0bc8e42802f02a405280430946117405e8b4f0cce029c00590f309e6152c6e88df90dee00e46e580171bb9152eac5866689e71bac815829f0a95005e14d833b2796059c451888d002e13ca333c4c5014e08345a78eff08ba2d3c053800b0cce02946e146678dee199a5a7c45d014e002c4b1c4ad24b623c4430889fa34e4a322a5cc3920151216130907c817b1174053800b1f2e152c24284c5017a0834242854b1d2502f605c80bd1b31152e05488a5175612140958b4f19a250dc04384ad25061bac47888f711f224ec4448671251a33dc9e6864500a2152c36583ff05b6227c4b18ff30fa933466688d61969e238e0de88e299a302942428cd1169e131422e8dd5202e3582668c0a5090a010c45290bb02562d3c0de82cf098a1174929863706963e5c5d0c45d22fe13146dd833b0c8a11ec5d04b4f88ba1fb6053800a890b2294256845d014e002c5a786f3099623c48128667090a334405293db08ba13146cd925305461fb2668c8a5014e12b45a786f3099623e4444845d001612140218fd927ba240c73e4485969e1bcc22e80a70016199c25684cb11f2222447b905111e221bc812868102320bac4528787211e4f6c242903107f20544262810d0bda076421185f50e0e287c03e8c08890b4f6c37984c508ba494c31184851e563342847c4ad0de6132c478902510de11740058787111a0294379845d0016199c02184c524a6188c85093dd1b7a0fe414f908f1d9d4286151871d0d163714847c66f1a8940c622e800b0de6423a742c26926e52d3e5a780a708ba39d6a69800a969f1174053800b05d622945a793db059e068c607c6f71ce92d3e0218b4f08ba029c00588a50dee303c8188e84981f029c22e80430016229485d80a5181d39d62f68e74981f1bdc26292531b2e366c31182610e3a50849e54b4f814e117400582eb114a2d3c16793db034612b408685ed221e303a167d3db098a48248d7863b059e0c942c3858b0eaa1d5c6be86ad10661c2a5a7c45d014e002c45284c5169e3c340528dfd24a6351430b915119a12d3e053845d0086002c45284c521763c3433d80a50586083c5bc9253231237141fc864d06962d3a847c10d0bda42ac8718c0e969f0a6c19d8b4e9e1b176c7868786a11b11ec58248a5814a2292357c6af15eb2bd4359502b8cce3742452c8a508ba029c005867511c63e5c6e848a588ba029c0058043094619d426282eb0dee2294340928311ee24ec81582bb216e064413f87070c8a4f345c082d505de430c1e58beaa0571bdc33389031b85229622e80a7001619d44528ae91fbf3e5c6fc4b03a3ba213a452c45d014e0bac33a90f304f2002c02184c5114a0afc7cb86451bf22de4327847b1605229622e82eb21e61bdc0058191020e068c452902a9e1b4c5c9bd46758152117433a908d1e1a3f7c00588451d253f7e05c92911b313c3625684431fbe3c32846c67525da070c47b893b107e423c84680a52141428e03f8b32a1430aec37b8041098a11746d2870704fe19149e68b8105da4a4c929508f95d219d2846c67525da23c425684431fbd422e0ba8f349fbf21bc7ef5059830a20a233ac67520b24a44749c0a51b3119d633a80a51d2541862f3800a9d27070c97688f720a223c444690250dee41846d28d97053e18b401c82611d9e043c181821d0cde366c16a81fb1d2541860e18443211a54cc6e34675814a12a40e192ed11ee20fc478888d10c2241c22e8043211e365c130907d1b36418400585e7211619d283ec03902ea0a6c19d801720f9423e34086bf0952070c97688f110de241c256844308ba08ac337908d1902029c00585e729b61e1c27b8dc52656130c9268496a11b4bb447888f7107e241c22e8261014e002c2f394db09ee4cac845c6231a3141f614d833b216541860c28798a0b312b42d9474b8e964caa2d9c5df0b662f2a81ac3510685391e2568e46a0671bdc818c2611fd34f747f481a2914b2294828902711ee4a0c79192131bf140ae9e593731e453fa67f493caa0470aec10090c51d7e408604f8496a03f0a7c14d81a2a03357ac780501789ee3342805d28323da23c447b8ddd204a2234828810ea0071bac37b8f4a9fff09849e54ff98a76125a7fbc7a12afe44827fac559092d1cc626187309fd3423c8554d61809a00c40858d612251121688582a305aa12125c6c2ed17193f7e9d7822a9fb317b44914d619ac250a25becb7d067f16ec19f4fcd8d5a1ebc8f44fc7807a08043a08fb9a986015488c4fada0d640d48784fab8a82197a7d4c55b071d32a629d838e96fb1e845be8ca89e0b3c140d14f718aaa3dc27cfc67b058256927b8c1831229) (q (ReplayFast.packedGroup 6 0x28ba166c2cd2b49190e02381bd000e005c26286430bda1b7c106952309a238e472f88f711f2534c49d88891b1a107473093cd05aa29940cb81b50ce71de4707464392c6011a212c79d0c561a22133c267084a0c2202bc057047118868b7804513be188493045c18b9a56122dbc54326fd0e5e28f820102010e1e0bd83970291011e023845d001616dc94880ad0dbe001c00b8c6d18e23644941867104c623c46c790250bee0e1a2dbc1e9015a4a4400b84ad088636346c28d910dbe4a643388263108a23c22d1c503235d142e932923c89f3153c85c448d80424ca216dc6791fe9011e02380650427001c2628c6e808f11740058007098a57ac02380af0839011e34086bf000e005c25684c518e2363c32286df098606b494c928d11ee23bc023893b11ae54e48f782d503d2142436886cd0f9a19bc2e085c70bf612342ab8559057a1c2c9f94007800e005c10984f90a1606f400b8213000e0b6c717928311de235c47b893b0dd632cc65884ad098a19143388263279a4a348f786cb1c5a0b5418685090f9a299429d820d098616f40da870719e600fc715849f0bea3a5c22d8a730aca38c2285c0170426001c22e800b015a13e69488d8285b7084c00b800705b638acaf5820f1c59139e4e0807f13fd0b6e22e80170426001c9488d832bd638b4056800b098612b494c867b11e2110c52485e7196632c416d4007ab16001a194c4fd15f501468aa85231861001e00384ad0bbe1324478886108ba014444f800a85b71284483822b29b619bc27b91d7249a4c72027c67b009d0ad6a36864880a302b40f480070bbe005c109845d098a11ec6c282790dee098457f8b05018a084c00b84c50e1616dc2fd8d8e809f0b049bc4007809e1174262847b0426005c0038d8d094a31c434086bf0c8a1b7ca918d8f0986153c8eb867724ca19242298693182d013e00380af0dbe1174056800b0d021afc1098017098a11740278e3919761914a91803f1c76130c2a791d70cee49943248a6700f21c2c5399386809f17b426888f7107e4144109801704c24f2c2509523009e39143228d190cd6188c3b0867b058233e4731404f84c23464311820f1f3e0fe2003c213002e001c0278d91015e005c1098e3d25da23c4430845d251a000400680ad1daa002a027c0070c5a013c175928311ee24ec47890250dd612b43228671251a098cac49367279a1b2c028879107fe1f544b082da809f084c00b8903009d001e1098017000e0ad40578d90856b4a0c47b883f127623c481288ef0c5a1bac25686452a4619c494694072b124f348aa86cb061a0aa43b0875f0ee60ffc97e87d484c74a0c47788d711ee24ec37584ad0c8a19c494691ef0d96168c18640078426005c0038e3d009f32d465c86eb0c5a4a0c47b883f127612b43228671251a34649e686cb00a2013c1318e72800f084c00b8007056a3982003c2610dee4a0c316829f112a3a1c47888f70ea6190c812888d20a220fc087868b000e19b4243867306521ccc3b089530a1613e406684e6856b098437b8213002e131422e870712061afc6c88cd70c8a127c01f95231cca130c2a78e9721da115432490a284274a446a882b504263584af582b5042612b422e8645253223bc46b845f0a12199c8278e46856b354415a821308ba26b46e18b4fa5324a344788001225e022c0568ba2935b084c4d6820f203126b697688f1225e1bdc256820f2bd64a34000861901160a845a7495b91e220ee89785a4856b084c262845d056a36ec77f8f0322624a344d695eb11e200047878f01225e022c05694e32ac2002a15ad2ed11e244bc10984ad251a57ac0008cdb01161afc6e38f231a363c940a7854f09863a5c24f859721da48cc9904213a52235440f482131a3a12b47498dd1095a3a4c01b80170dbe4a64af5861911e23d24153912f015a04ac0458e77029e06d44ad42139a3a20ec22e82b50dbe12b401b89210c3223c4153912f0116053c14c8d1f124223dc41f8213017e4ff405795eb1bfd20ee68e86df095a3a4c01b84c508ba248430c88f105320a9c897812b01163c14385883b17453c167cf863720f24f9a41dc83b0119347668e8f049e5741140054d1d81663472109c7610c8a084a782c4ad1d26085c7a58dd5042e12b47498037098a117494c89ad2bd623c47878f4f225e538c056808b1d22054c005483b8c0220ea749c0370dee539273ec0cb02b603a2723c0af1b8935860578dc29a3b117415a4b4f969e0fe2668c55514d5307619d817101c92e8e0b2800a97434b7c0cb85c097034afc9ba4b67aaea04aa3d3c7a710612d3e7b8808c916f0a843b845b78b6e22da422c8451b1d22de25685df099223bc221950b1c8d22963a68506908b409411591211afe55d46c34675a04a241c3d0912102ea262a333d2d900150ad6ae5800a82f358140a6413b854a1bcc42e40bd806a336a00bc0170276010c25382b5017904ee0528179002e02f40c08555098a117402180a7001604ec9048d1d21761414095811b08f60d2c92981671742042c4c9413b88ba005c053800b017a06040bc84c502764f6c09581670dbe1c1c23d8a80827705e409d84c508ba005c92986230cce02f2287c00d2bc105e600b80bd0302129c85b8017017a02940c0903d0086131422e86f724a6143c85d8637069605e2287c45d002e131405e80a524a6) (ReplayFast.packedGroup 6 0x121478e40738086128c7c586711f0a3d0c3768e731e3a0a7c130862d280e40fc15f8c3912fa25ec5658b7b290a222c13c807f00e64a9c8314e73a0b23b9c7c28f430dda02946f8810b0c0e046c2f18a1e9cc73e2c3388f851e861bb472c940b1e3a07fc83283f883ff3d0c72c82a51f0a1bb40ff80ad1be246f47e88f7505aa130402f91c9235a3a9415c8e6283ff3d0c0628e59054a3e1477393e310b640fca03862302da01143768d711ada014c15c82010e8207fc52f802b031e03449e847c98f923edc8b64e6382c2297a723cacb26722752722c2bf159535563e78d549c1f1f3c36e8d558baa044a671c7e70ec50d1631d834482271f9c6289053201e1ad408943a5874a37da66cd2b30fba1e1424b49ad82ce26b2633c43d08462f822d5c4c100be1f3c25785d911de16ac76b88fb05aa19044a592e308e52fc60b09464956f17546284a45a90a151c75145ab8982017c37185d9096e1f3c47b88ef1dae24ec47d864122be11cc24385aa9017001c6e64129825213323fdd1ab200a08821dacaf7076a2cfa3fad45b29461a7a216c42d14891fce6288ab70b5230da3f8c7f10fea1fcc40587fb18cd1fce3fa87f117e21fcc5f64c5382f656da612d04b0c0a1fd2355c187241118ce25284950aa6154431986aa83df163c0f7859697ef19ec15e86b097eb13dc8d744ab9f3612ac1164be3a942554a5e4c4b519b10de64fb8378882306b4208471b8e4a1c6a2f8c7e70be12efe3ad8eaa977b125475f432186fe0c825cfc557245d0c761ee831c973718e48cc44ff8aae13fa5cbc04524a92e562588d54972740249d04695893e2fda214c2a108510dbe1b786948e371c6c5cb44d38082134a550d0c315412e36671917283bb124c0ee44ff81a613fa5a2cbf51792306a568cad1171a2bca452c08d16891236452848c96d7002c76d4b459c9e057470541f783d607dc2ca4a4596d62742520ca450be22904ae18ee6962f04745074a63836a3be2401cc4d1006313a530cbe116ea0be45914a459c1e52047754a418bba173c77245f18be230942ec8eec90132c5c2ed94f28fdf314462787ef17c10ebe1d780d8900b1da441848038fd231423fed09d01b10e063d1838085ef00a427a42f599d200aa179c2f514fa29441798a6285eb1ff417b82f514891ff652082fd14c1044e08987fd18a620245f247fd900a200c3fe8be2947f2d1451f8b2496a31d6ca4b4a15942a0ee41d68bbc942b2e541d38b9a8cab2fb432a8bea92c7036450a89631cad1fd63f88fe5189a1fd45f043a387462d445c98b9f07522efa1d1c41507462d42718c5db1b65383ea3d8ef09ac311245824d1f883e176c8484d1d8f0e367259ecdab0f0e36621d9d41b09a10e960858eec83832b2c575809314a20eac1d283b315c22bdc59e83770381346e2f3950493db0a644f684ea9293003c4a44d1980be47240624d11884217648484cf98ba65072679d0ad1ebe526a66dc7bf09d516ae28485aa913b23cc813889c99a70984a434cb3853a57da658c7611cb931be14c86ac989300dc25791ba8a6b043429a4c17883e52c257dc4fd15f5303e14e89348e3b223438e4bd395763bfc1508f0a97472aec77d82a11e0d2aee1538aba969f43a413b83550a352bee2e6853d21be4e0a55dc29d02552ae629e8175157529a601c833b0e3a575c074470d8e1a09da524cdef0a7a2ae24d6c5dd295d258e0b18e0c92c3040428f4185830a03624a9c023020d24560bd89148813032c20449219a2249cc237490388f61a9a471c4270bd22f8244fc16d1e1122560d881b303fe450c139945e8ef31de442d43d987b2425a191c3230ebf09846c143999e9a125a02bc03f0c762ba415e820126ee0e6402b43298bc604340b4876119ea1d7c1944845a43a125a3bcd051290d1dce1328f028ebf23f44414753a0fe04aa321c0d90846546c76244ad8a1a2f4a1b6c36d1b9e09846e0436d84d2099477e432384d22a62176d02d1c75001e9488006802f53f488c939080230ab43b84007898a45d400b912f11e244c400b912f11e20db41918011000e0db435f8017225e23c449086d3095a18ec8d78a69190a49949b682ec80230db400b912f11e2248400884ad1ece005a191c9e71ba9084e31d8322802f005c10986430ee21cce15682a50255190e3218017000e1174131421386da005c10992292b5e001c00b821323361dc2109c73306da005c003864304265502399c01708ba3caa344d53f0119190e914801686db005c22e8b4e85db46d403c426382ca0234a9f800a842718e4003405185423122023c689077a523200bc01711c6011a00bc051002e011c0de84c5018a44c447b88f91276222410993cd04c60b5471d8a65032e06d43bc8e068427190c0038045002e011c0de80510db2117426286810e0e031489888f711e2409410989df0a063d8447788d7127619c48b78119095a19149e68263251a47bc36582d5061a14243e6853b05da334c60790ef06d90bb64ef850300a6130c53285bd036a06dc2fa807f01ae29cc2d7859e842719c4311868b107e24ec9e682ed1a31014602381bd098a083436f8643008e06f408c8007002e131410990ab11ee23bc41f88d719ae127c22e87070c8a47f48f78e650a9e130c74b90ed21ea192431180508427084c00384c508390c8e3df83228da31294a29467780fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b603980810b4e1ca430385d700be20ec588822d09ee112462285491302260c6f782cb16ea1a0c3438b5a845b181c615932b16222c741348b230ca24cdc7f6822d143e40dc4744b1d89fa37ba588c27906da2c8a41dcfa3267a1d2412680768e5311ec99e940d0dda2ffc596811b1621169e052808088bf18b498d40db9626270456580db01262942165c2cb012603640b78a94810303143be808101890c0613c912d21e9020603983010b4e503422f8e1b1c9a1bb4286810d17fe284c22487db010230ec62086631639117e36d940d054a13dc22f8b6b0bae1dc401a8165021a214c42b88591f624354442878701c64e344918e9b018e065caca445f896614345ff844900fe30ec58e865708be20ec46c45a7860201cc2d38e1b093e00fc22a89df1c9a1434376810d29c2146428f87170e520404100863e98b34a548fe45a786020a9401f89df0c4650243b8430180e60c04303940d0b4e172c62c94251c993166a0685a70b9613dc30382a50dda30dc4bd8b2d8a1a2daa2d3c6ed0b4d0c061808072950333dc46c91fc8603181c18085cb0dda13f461543018c0e3b9437683010bae04345fc8a1e875f0f9c1d74a6fa7b6134a530c53d0b961e842b7499b82ce266a0c2c2990546061481e4777896e1b6c12f803300361dda445c2a5111525ee29e889e911757dc6f748638f1e51523bbcfbd248642a449643a59b1637941d28dee8e3b49444678e288d4743bc24b45a78c0e0c0223fc4fd1cad0e9629e808512be214c4c243019dca3dcc2eb95de83830a7c1528e2880e701cc0e08f4f06020e947a780a71ba61bac764847f0bda045426888f111e6218481384e31e024f6c1fc8dd31d92045408d81672252287c4cf800d0126162468989d5078628c223fc6eb1012374c38e8ec8874b374c3758d31024201e471d802f042e3c041d2840f1e921f2430083f90e66424c30c81710222216c42b847f207e409c86a90e709ee3922207cd511c750e9671d93a91d910c067a783a50172128c7a786eb1d92001c79d8477282a103c18093db07f217b40b38c090b0e2a02207c4a3000e47cc79d43a59c76085c7808007062e3cea180c0071e7611dc375888a83830704053807306020e946fe8d731f2a07042078e65005e35ec94c8a6f11e21ddc89781a32a7e1f247568ef71f21103e6fe8e65005e3c9414e8a6e87672b747d143018602029c0e04143828600aa180c073000e0e941d98301081e0702255c4c100be1d7433591a323e1103e260805f008a1bcc100802b206e11cc3208d6b1cce363c13484b1099619c447b88f3127620fc8138d490d961a8c16a87cd163a4e140f092ae87670e9403981c10de639dc13c8b050766399c716829f0c5a2b2c59682d308924c7c82b8b7a87670a9410b92871b890e9605681c0862f11dc02c803f0416218c81b958d08da1d64245849308ae115430a863d1fae4694276872f20e60d941cd80d6838325ec03981c11de6029462c41c180e607044bd42279f464cf466e861522a1070605284a3074a07046da82690de60ecc61493db07f20a8c1fc8db50236044472389c10126254411383171fdd0ece13486f30765070600584c11b6a09a437982791d760a7c56582bf07f207041ecc2870502169c24b43a5800e02947318e730bda103c0038e632942017c26086f309a223e444483a527b635b21d2c6f309a223dc82888f1120e001c73184a30232181c742903d16ea053c15183f90236287c1d28e87265618d41008467172e12ac1ec8a609d0f13dc22485770d0e3112742c6f301260b2c54a83f902de3a146fb440f84f239dc2f680430de6134447b905126e62c8c1fc860714b6062c14c83090236103a73bce6b04c23712739c0430a89398ea698de89adf01647f88ce9045a43a26b6c92307f13166a698dfc92f701cc4bd86f71cca4ea4779497b80e625ec62c8d6b854a579a62cce1f29a6363a4bdc97b00e52dee14f897d8c5a1daa4bdc97b0efb11dc01f8e7109821df466e497b800e002ca1f8e50918f0a94130929691172024a7347938a0643ba3c0c123177d1c763038549822a143e08d8a1e860339446f482a5250d08de87792b48437143c10d407380e63d0c7c58f8d046e2eac053871d1e860fe415186ed1e860fe4773841f057602945ae901b1be108de338849f1e861bb46b58d6f1cb20a94a058f1d008a1e041fc82371dce18040b880351272416c04886230c5618943c7879310b6214c42b89df28aa41447d890d509ee3a9406580e901c60cdc1dc83ad021243c42a48257118e0c0443d82d928f108de1fc940b1e3a45bc02282a50dda107c214816b04ae023c42d8201207e501c31189df046e3eb4806810d13e91e0672c940b1e3a35c46b687810f931edc8b78045093e10dc535931f0c02154c2a8914110723e7410193ed1fba08da3c0cf431cb2502c78e8045054a1bb477382b9040203143a088a91c451df69d184688e3b3e2c78e862d04c20fe415186ed1dce107c184871d1145121601a932680e73e147a18f8b0dda121403990c907f207fc72c84a30efa3c747f582610c5a2cb413c8f9b1eaa31643228f748efb3e2c7a18f8507f207fc72c804309461f243be878083ff19c4376906480e73e2c0398e5903fe502c78e44859f0a3d0c7c586ed1cc6128c021807307f21e841519049171224b486a888f0576) (ReplayFast.packedGroup 6 0x4f6c02f84c1008632f4a5084a305760804a6b802b09a6408c674863521de11cc32580d3262a1a9223fc06d017a1d14614805f0982010c3798073095e4b943038981130611fa3a2c0a7017b01b403980bd0e8a249c445800b000e254437992f711e240943ff495180161bcc97b88f9111223c443780070bb604644918e41198a00fc10087410f0e3ee4705492780da1d1403984af1116002c2ed867491171df405e483b9caa180472747ff9c4e0a7c31694068e8b02b405ec0bd01890b2e2e68e30817b01b41658073017a364c1348cf8817b01cc05e806c859701b403982cb017a1d123e4c25f28351dee03b919512951d16379827906462c1423d84c100be1d1430085d316451d1625786f3099623dc828897512ee174c591938505aa0c0c609853d1a711c76186914c859701b403982cb08f601143798007017a362413485d3160a30240f98651256227fc28f8c1b0b8314ac5ff42cb808a01b43798073095e0b2c30084cb0ba626044c184c100be11fe100802b206e30dc23986410e8a5332165c06d00e612bc16585c925ca23cc813871d08fe172438e84af25ca23c448386f30ef614f425784fd0d9e2f2c2e08ab9029e35fc3c78d87072610dca95477b895e172464192e485cf0ae45a694a10982017c9c2845f05ce11cc8d287bd20d6194400b471d895e19d64ad92e4859701b43798073095e132c4799027017a0b2c23fd0af1b190b2e37985cd0a7a08b64c081c19306533205ec4af017902060ba8ba880db0204052806d00e602040e0822d1dd21b84165422d814a08b21d2c05909da13a454e802a845b3ba46f984a304d2175c08a8071109221344308885045a3e1c9ed892301b108b608a803109fa50a44918ea714e2068a0f5cf6b11c2214489541c1814e02060368073010207ac0e083a51eee396c7748f1f053a098423f8f871076175c28692451d4e0594086822d0306292c29b899688ff00dc93983f3abd2214a1d2c1c11eee3ba438e8df2845b0364169833b15864e4c5a541eb80da01cc7c7808103d63e1c0568f1f1be6396c24f829d0c0206140b8808d03461edca2a41eb9cb632cc78f408180da396c03980811dd207ac0e08f77119e37cc28686e104590e5e4918035236e2202116cee9045a50345ff810d29c108b624f8ee9008a1154086839729c107ae370806d00e602040e08f771dd23e1c2e880450c0e14341cb8c3683831df4062408180da396c7c7807301023e1c0e08f77006a12ac06c82a102e246e20e0ce5b095603641508171030a0c5c6f9418584d2036e8c78d52810301b403993591cb501b636d81c1010201b4a5981c1010201b482c80d901b601cc0c28def03d624bc7e48175259107ae06c90491bdd06160e0808100da416406c818501b607ac7c487c70f420aec5c441eb83d6128c0f690b683d706142518269057642dc56581eb08fd01b604080db038201b41f9804500e60e9411680d9054611ec7b0826915b908b611684ab1ef244946fa44ab9a1e10dc30095770f910fce03681c101b602041f980d9054612ac72e8d8b0222180413487ff00be13040f0894b03be06ac3bd89c0895701cc04080db038201b41f980d9022e37d43008201192a32640b882a3006a024442b90d510b640fc24f804500be00ac063867125c2439c3c784f728aa03a46cf83ad2aad11fe4a8877a87e708b408b8df5193232543e4422d9992397466687c8822f315c469406d8382036c0408073045a01b406c82a3022e362c6f787a102ee023c42c8fc91491045e039808101b60704116806d022e036472b853d04d2172c72b87a1213a11fc2b98111006219d448488491eb5045e039808101b60704134822d00da03641518fd105aa045c260894b1a32065c52289631e663a8a08bc8d310b23f2429e85cb122d01b60de839f095609a44458e571ace358c152911f005e234c7e8885707e6409c038806d022e50ca445c4ab0a7a222c15285cb2a7e38345fd847f118f492c189488b8956172c08885330fff0b543bbc269160642b2299c05f09824e144a581df143d12ae4458d8a88bf0804a9f82f4845b01cc06d822d03810e966f2847b0a1a0e5c5ff422d808a11ec1d28269160a1944958851f17fe117c152822c88bf306c5828add11aa092c4939434874b362c15283a483831b6c04080a714de036c1b68279010201cc0e08acb05a61ddc0c48a510ffe12ac72e8e29263e358422f44ab80be13041b6827911a63f4442d82d5107e252c9c281df03522c444e0852f0a662c4c2558b3a8fff127c6fa8d8b14d61554ac8477783820db43ff853d118e2c74714862d0eed2c7602f84c11fa20b549c285cb1621231eafb8d8a8fff395c6f78f1b11a6215c46390270ffd29be06d836d04f24232474c33b1e3517160bb85c49077503428c830126411ca618b848b88ee016401f91f3091611b48379037049e1ca4274830108b11ca67cc8b4e8b8b4e2c48b45a78c021edc71943018e2e532a116c50d1c99036e05680818db601cc04085a7045a36c413485c501b6141408d8111138227fc13c844914dd036e6d8826909461ca49ed80d902360a8c08880db0602391a394cdb104d209e475b829f0236036a2e2cdb104d2181c77285cb164619442e286838222287a116c0810b4e08b408d810d05964f6c06c82a30a930aec4ea42cb84f20db408d810d1381)) (q (ReplayFast.packedGroup 6 0xa6433786eb25ee4dbc47986230c5a409c47e932b09ee14cc08a80710cc614e2299cdbb021a4f6c245899e8a1f101c00380a51b9a0454267c47b0dd64d92203c5d3095e002c0528dab099223cc813811109c6034c75842279d8a02942038dcf044e3a2c3c381511f6221fc87e42279d8a373c08a84a30236133c3db93db1eca3bf4113827906da112431689bc899f060409581670daa267a245c1670255101e6e7902d1e6d08b6040812900da01cc20388090c0e08b405288991ba20454375850e845b181c4048ec70a7a1bac1164407810204a403680731d8a3d042e88607014a3b146e78115023605a427e89f91332282422480930d090c36721848a833b30e40954129814e020603681290102067406280070efa38d20cec081018a01cc09480810efa12bc3334081825201cc257808100da01e4056819d0ba60c5c36c8e39098e14f4477830d1b0a1b64267419d810201b403c819d062f1edc21b8601106a169c98f8189093e29ac3ed85532ad50676056812900e6020403684af259a374401785d30b3240bc47882ab225e3bfc344891e82530204036807900e604a40628ec51c6e06743db849f0efa3cdc2eb84b30a1a0594822810d006a21dc42b88591d16435444281831eca4e3427b819724f2038a0cec19d1c6d04a6036808100f201cc0568e371b9e00bc0948f410f6e180498f849f09ee558c745808d0222032c90341298a7a04a471b419da6b23d02094c5cb25d102060368073033a0204062812b000e1df471a80071d86503c6ed40818102067409484af0ba636140038e35099223cc47e902711ee24ec375805f0982044485686710a660c9c8ae4129895e174c3758733025102060ce80810256001c24f84071c6a174ca2286230ed60aa418b8e2488e31d642384407895e04ac2e988dc833b02040ce80c51d8a1df40958e3702d61ccc047885311ae47f479b419d9c6e02b4399812b1b9e424c42b90d5204e216c81f849f033a05c40888e4909ee43d43119406833b373c8498857204e3bf41b6862d14010206203812b033a38e43d086eb01010676257812b0e6606743758c5d1ba204ac0ce80070e523ce2203ce370e6604ac7a0853d0b9617121d9c6d526210676399853d0b9a17120c3c5d71245043e25988b4817b13f453040b99072101c417406d80e601b405e810f030e06741d980070ba61a9478c80b9001600fc81946a58172002c351d3db1da2068a1d9c3b30016174c0038e530dee4eb21d9c3b3095e001c23fce531d263c621d9c0071ca63e0c2558599034623c415088bc833b06740528187821e02f4039806d08fe1bdc35180071bd609a473a8187207a0a6423d83b28d47001c7c180071ca6127c25785d325b221b4046800b02e2155453581a288ff067408780bd00e601b437b87ed000e3df46f586a52705067608780bd00e601b425780071efa394c2e686e72711043e08786a3094611dc82194150e920164021847f125606749ed8e430302024c6b7873f0c965632351c10f0e2202f403680730eea174c37386a31b6e50ec47c88891b6e046c491810d03464f6c13c92f313811dd637381870946174c3518e010c0242dc3f94711817a01cc03687110dee1dd23f9c27925e62c8a3bac5d30c0e046c50f874582221c7e0868db68e23029c08746a399061342087c729021e031205dc0bb11e1043e03680bd00e6043c2e9937b11e6409c351410f80da1b9c03680bd021e01cc25785d325f233ac47888f3225e409c388827925e61ffc79447118e2242bc7004711895622dc0d142e78b9a176c777410f8e5202f403682e7021e01cc37b81a3095e133447888f3225e409c3888e611bf20a84849471183464f5c35142e7818a01b437b806d00e612bc08784cd11e6409c05e86a319d60b9c9c48f228d4742bc6c842e7808a017c260845f057211cc1738b750d4619f498a8f9b03c22b42351c2b91ff6440c04d91ab0fe5117e022845e821f01b42e98072817b043c05280bc8b1b1c4438f447f8086128ca0a8477074a2492087c0bd00da01cc23f86a300861bcc92986230e8a002c97b800711e223dc812888d20a216349ee8dd90546442c087936f05aa54046df458d8de609a42c647458c46061c81e829911151a8e039806d017a11fc35182790de6001c3a2800b0bb64bdc4788907204a1dd46f38dbf16fa0a7c1308e451bb11dd600586f325ee1a96479902722011a8e25186f3014e002c2ed92f7000e23bc479902724a6188c351876b05463d5c29e8671061a1a948688dd88d4b000c004894e8d471bcc97b88f3204e23c4437800714e2440468e454b8eea4caa23fc7450d4a11fc05e804300da01cc4a893dd0d460a7c2a546a380864f742e981190de612bc97288f7107e249c3a984af25ca23c481286f3294213043b5862326561a8c5ba809300864f742518a9512b6140c28290ef0696125c5d7857f078a313a4add32b22ae164a493c2791646528426086a3124e046c4e0495180e601b405e847f0d4a1d142e9827902321bcc257826925ca2c8c47b88f3107e409ca5084c100e2249c351c4a30a0614142bc86a2924f4cac58986230a6219b2445c5d30ed50efe1df83b914d91ffe3008b228d4b11fc05e806d00e6029c37984af04f230a430389811306131c59188f121e619c496b45bbaa5a16ec7fb447f817a1d1423f80d3a2de) (q (ReplayFast.packedGroup 6 0x1d60a384c100be52842628075036a156c4a580c50946447408d8111262a11cc28888690dbe1c1c61c83890946158c090812b02ea1a0c4cf84f70c264cac4ea87e105161d0c4f583b1146121a61c480430242372c46e812b265605d427b86828713158c26283888d07413442888691c9101d60a38563098a202443986df0e0e01d43f3860b02361a0a439c121294213043e085e48fa3046c9048999149a04541328eb08f83010c08382c30cf61a7c8c48fc28bcb051c207c4c50189051e05385630fa2103c0a3908b16cd0ece01783b2828f131434087070db2158c09487e70bca1e5c43987c702f6130402f91c9034a0e4c11a81450abe03443e081470e2a4ada439c7e70c0a313a207c40f0ac61f460618f348f57128433d82c1071e375c9268af48f171284260805f15d219ec160838f16f23d34325847309de146c2b083550e261eac3c583490d624e041f4477592960e3ca08881524420f82207c40f1aa238f2377c5ab0251103e2608fa917221b7c20741478982017c0a384728d5f4c547eb86ae828f40dc28d855d028d103e0958775081d179e26286d30dde01ca1c4c5e707111aee161894e8593131436986e30251074e16481d30152001c6c480b320c2353a244c4430a860214338848910e633dc49b88d90c8a49648f786cb001a14243e68ba082c3150c0b086ba83a702a416481d30b67354425885b31afd106e6c8805d1b01089e260895b2b35074e16487d103a602cc11342b39b2236dc38f923a844f12c468d84c505c20accb06841b04024e744ab814f0db201741138d8092af37f46c88db71892371a492c1b519e2426a3e8c0b30fa2074c49247d1898a1b6402e8dad0fa23602492c4c12b36256c6fe92cd1b21242e4858bca922b2f2c23745b796fa16da45bc17502d236b22dbc5b708dd21fe36f8d408d0b05ec21982b3072624941f387470d0920e6012847289230e4c33d891516ca0a542488815004e4882342c7c10cfe1a123c4d3591bf91c7627e817513c51aee2ef80850db212c469c800928c9183e33d95aa859302a4164895685cb1e2441c42c98d7621fc05982c90bbe131402e92eb11de23cc81381d308de150c38e42c98d7621fc09082c90bce048443f86bb059202cc2b182e514ae566c0cb8d5711f222247da42e590fe074c35d42c98166158c26288b705920b946ab88f110de1042172c4c100be52840eb894b05ca183a468c1151c411aee262887f0166158c3038c290962046c088896b12d2566c0cb809b13b63d6489788d10d764b5a468d2bd11a2387a4bac39905be06ea46ec4a10c6e23721ccc36501fe11cc32587bd0731256ea419411071d183e2508dd723ae256c98a860f08e614446018fcc92b7128416d85bf23ae170c28891eb0fbe300c3d786ac92af02cc2b183731e692546a41814182820e3a391c72322d1253e021867b2312128c25f91d71ec6155c5de8027040e2d44397492b840e0a42493c115116924960bd94b890ff02a4262887f00ba02cc005487f924a177c43f4925815235442628e530166002c23d91cf11eb045445a8e268097042c45a804a9193232470548dda3d62112460c6df271122f6468800a916f35447104899a9b64904a1444478cf6433a222c6710a8612c49758d3911e223bc2238445120e25fc2b990010f3a226245ad2991ebe138a44cc7911181012e0b4804a91171254737487fa8ea485ca47486d8ce21b648324501816611ba025c10b0bce4a6447888f311f2218481388891c9244a403893c303b21404006804b009209ac1fa8fbb1a2520e63c58496904b0a841518e5a8fff2dd452f8b5d104a2e223f9c5df17e11f6e24f8cd08b5f45fc32785af15220d948be477582ea2bea39fc4bf1ec5171683284870b891ca63d0885b10b240fc7e4898b22411c4615082a503451a261308c5886ef44bc116434386964fac1a183770e26337a342d2c123a5199e3d088f52241180e85f81a3054a39022ecc2a12236023a2e6c2a1184d169e2f08797253621647e4817312ad16662ec92e48a730ae40c485552a6e0e4c6299369194e19f40f28d2285eb11b49d182f484e3127c13889de8a671a5422a450f811e216c81f9048895f127c30144658b02411a1d2c4a1007e11dca0a94450c6e0e942834407a2fe1924a36845a862f19142868c3c845b00dca004227806a5192069cf9b08e502e605c8a788103191454d407380e601b40408f450252029c7658075286e3a4203ac08100da01cc7a28129014e3b2c113822d1baa001c79e84a70bb606042aa811b09824ad418b932b0b2e185c03a80d30c7d0c5e76581151e8a001c79e86df1ce61344479902711fa14e4038430d8a1a21da116c0071e7a50dc74881810619089e7a280a71d9612bc7a584a3014a375408a92d511e623e481388891a763a442718f0314e204ac0b78f34825301cc03680811e8a12bc71e812925b23b2a094c08100da01e403981291e8a174c71e84af062e23740954129810201b47a280731e96173429e92e91c790206039806d010204a41168079044e143c260805f014a101c2e9811b0a661bac97b8e7311e223dc479886f107e409c47e8b3d022a01c41938a2b08ca284c29c932b141a188ca7d453989ee112429c8663145114ce094808100e601b41168079044e143c052811b0982101c2e98043094606042aa94d7092e) (ReplayFast.packedGroup 6 0xc5415983e92942130409084b107ce1b7c62e84cb11e244bc48f814f08361efc62d441b893e27b485c859687d3131478187070f8604a21f3ce251c76174c08884e2862b0acc262812105be131c78142df80be13048b2854f256a4c5423985112942127c9328c0323d6299c3dc870b12310ace00382df056638d216fc2df0d02131438381290bce4dd42d583150c5a3c0218ac6810bce4dd43d285ab00ea0aac78042dfa942130402f8681093e1314090854f22ca4ad43838279262a337423985110a2e1f8488c828305160b7c226859f27da1cec1c183a307d204aa16fc289051600ac06b84710189030e05d804b1c7212c416f8f4b253223c4897891f25b205c40618ec7172204aa16fc2df0176012c2588e3912864a6439988f1225e247c82280c32a7e3b1a16fc0bb009612c471c80071e723bfc16f8f4b0dbe4a6445a8c5d11e2042c14c8bd3225e3b1c2488f691d190b7e05d804b283e38e2167c6ab059d0b7625f87c10d750acea0f8efa844f458c79e40fd816617948c282de817702a405d80fd096202cc00584c5041a4b646c44217800e37aa07ec0a901f9011e33886d90bda4bac3b588f111f24094444804683a712fc251911d00863d8c33e82010c1e2e5c83a87170a224d2c3de84d3089211aa07ec121009602ec07e82270166074c6db85ed2b3e0aca0e9c0b3042e1bac262867100ba3a546d4804503a61b8a10bc217044e364210bc4c50d0202cc20d41e3a81636a207ec0fd1bf21abc3da40fd9b1a00d436c84b101fa3a846d940fd8d0212c464d82171b8601141588201107220f4a9b9575086605ec34283932986119c94583e703c60b7418a80fd06fa20da41ec0351bba0ab496848399b424c4c7b447ef8ba637da3e8cc4710b91e6613289c0817702a405d474b869614143a545db8216176c27145c1983617044ff47018676271a307c025005203545a88b9685bf130402f959b2396583416f8aef2b9e06ea2f2c4c12b36520ca08904689931ecc37e860e82c3099415391cc8177012c05d8161016650fc005416182c2132405984c522c6002c00388f489c71b7c2f244c9898a02cc005800700ba394a0f4cf6b033b143447f4161898a12c40b080070dbe317494c88f1225e247c0ce8f7d03d220f478a41e9854e3d5cb0688a4833b001c262805d01663b720b0c1e91c9d02ee025812102c202ec3cc84e3044e02cc3ba84b1033a1324478912f123e23cc813811100e2059438044e382421e642718227a94213048238227056e336a271c0b30eea138a3e1c26519e51e6605991852b36074c2718197230a1e640888165259e247a3ccc4c71d79138e7178e2111a20f4636f93bd09c508ce81b94430a3502ee0b08121046602ec3ba84c500ba02cc943821722620ab44788eb3225e4e7c7b4846e8177566c0da80b3098a017423780bb226108ce1e8877504650f4611981d384da45bc022854f093e5284260805f05c2566c158869521623d8c8768a9f036a0e741e783d103a517969dd84e2846702cc262805d22622274709416182421794119879901661ed477781610dbe4eb2119c7992942130402f80b30f8609b43e8804509420b6c11947d189624b6477747c381661abc77789271e451e6673087990f6b1284260805f2b3602cc113895112e91e6625094a10982017c05982db1c3a17b408a86df09a223e4428807109c6095c715804504670b1c8d7863b1a5a08cc5778b068d5f130402f959b23960e3c57794a88bcb1abc2f24775808a1b8e02f82e12b3602cc100954f153d1abe262805d0166085c89892871d7223c4156912f1da60b8448f94c314ad1796262805d016638722dfd0870d2916de2a7849f097e1a543f0851110722e7a0edc5f70a9e127c25f86951ec61f84a26858f0a2206243e185bf265a06bc0ed8811141d131e08888b488e3069ca5d43bf90c6419a173c75b08e10abe359944916a247aa0e9c59713ba2d448a0419d8ba617b4779416185ce3e42025c1d3009605840ce8ec11b3106760538dab0bbe0abc6ea86d925d623c4483902516fa0672157c121000e37342608c850f8105860e9804b1b0a12c41578dd50db221b409583bf098e05846cc44c7aaea35046d543bf9baa1b6425883ef1ba50abe9668dd30942177c15783fd1b310abe0038fc51b99012e0e9804b055e029c45e42af800e354471a4147ac2a1b8c2d54095800a0034884404b83a6012a03ac5ab1c75012e262814700ea0e242f282af0dbe1c1c08d8111096225bc26388f711de24ec04a839f009619c4a7c877480973b2c69b8d33009502562b1812b032202520b1c1151d9502560b184c50e0e1b7c02184a30712025426888f111f2241c81288890b6e3b2c7489145022a150c45a84b10a9615cc781822f077d0abe2f284c500ea0abc26094a102421eac35747758ea211bc670804a8d5f048435d416382de058c23742af8ac6051c26288090982181c2f284a3055e1b7c38380730fce33641ccc3991fc64fdc3f7439980e61f9c3038c25100610f49be83df20790abe2b18075028e179425180430112131430388090982017c340811b022222d436f948f143e23cc385902711fa01c412b8775073e0b443cc87b513a2288c157889711720e64357832714390e66260805f1296276c1cc92ad1abe102c4f447758ac604ac0c881750fa11a0e260805f0ee9)))) (q (q (ReplayFast.packedGroup 6 0x3dc43858307198a3944705914114d6377c0054307800e132c62e88f1053a44bc7b48e7e818701b40ed820f00960bac262916304f209a43738563000e0c1c7138e411ca20a6c0614315841e012c26291630cf60bac13c82690dce158c00391d51f3e0a641838e411ca2030e68f8d11001620ec262847b01850c1e37384b1000e0bac5d18c5c83b7076c113c06d0096084613480a7276a002a083c4c30086041c34f80a7029e14ec92690610a95076e0ed91cf098a01b423d41db80da084402586e7000e076c7278e271ca21f249c141db8dce1314831800703b63c541f78f168423012c03684c3071e156c10880071192393a108c6e70962001c01781db1cfe1fcc78a41db89621b9c14e8c5c8287156c24b406d86fa012c036814303b6029c6db85ed0d460df40a1806d03b6029c6db80430096371c37b92f31fd1076e0a1837d1bf2076c1be814300da012c25186e70962029c6db93c711f222244788861120e177c85b814f04121c7c27e83290d9e07640728fab218d076e025837d028601b40538db71bf2177c6e386e725e64dec47b90512796068c61c890b1b49050e03684c129420df435f83d1098a0c5402184a900be1304a50804b05d60de433d82c3014e1a7c3e0841b020e2de48c482270c0e3d340a7864b08e61344277881511e223dc47c851b0ac2028c483905111120d543bf878505aa1da4358870b1066105418390f321ca2452036c37d0d7e050c02582eb098a076c6fe806d0e0e0fa20edc37d0d7e050c6c894a1096208440ed8c968423012c35f837d02861b9c6c88b811bf1050e260805f0422050c1c74211898a1304a50804b05d619ec1c78211230a154c2a8920b1f3e4754341829905aa0c542aa84b100960dac6c18d8f04c2174c238436bab7a2172108c4c500960bac10884c706d60312263c21109820e3c33d94a10d060b54258815b062a012c17584d111e223dc4839051098e0a642648bd31b1913260ad853b094216cc90e86b30f1e15cc9ff8d870e3a363a263c04b05d6131c87983028423131418a84c1071e19ec25094a100960bac3d58211249a1cfc88e855705aa0ba488984b1099e0a6426444cf8cf6128414a86b300464d1454844c9898e1f446c644c780960bac26594f111e21d4c89793d70ebd12463738b8087331814053839883c34e140f087f088e353bc9bd446b85aa4592219d4d719d10f6626083d888371304a5087ab05b90f9e14d8d1e83b7127c260804b05d613148b286950a9e1cfc2fb884103b60ba42c787b10fbd0df6655804a86d72e443c54143a6ee0804022814315d10c56373804a85bf00bc3888618859f0df41b542cba25e234a036c2eb098a1b4c37c806c844f0b2c68d8df6842313048b2894b05861a7ca08822082b7177c3f741298b1e1ec43f040e7ab7a056c6bf40c38ba62bfa05dc00d1a25025625284c88097025405d880b012a02ec0258dd10186039c1678dd50db24f6c0538dab0086127c26284c107ce1c1c2f6811b021a287c2fa816281cf02ec04a80e71baa202c04a80bb009637440618121190a13041e840e78176012c04a8dd10186010c6dd8f2f014e36ac2f6897c818702ec04a80071b9a012c6e884c5024212c4061916f08d6375436f87072632039c1138dd281cf13046428314818702ec04a84b1000e37342608d85190a012c6e884c5024236ec0618dd505be374c36f80370ba61864a328abb029e1efc20d40c381760254a058d84812b030c05d8129014e13140038095059e039c0058f3d02161c1c26740e7812a0b3c9ed8043014e128c26284c10e0e1b7c1f380e70222046c1088eca87cf1c1c03987e714e63364306843d0fe1039e04a8111094644c447888f310c2409c038825701cd08460b185f50c35058e21e842313e905569ed916f20d2425c2db8bf3068d039e8a68031001a42dca099096812b001c053815500163bec04a85db1e75025600380a7001635143378095041e3cf204ac0071df6045401984b1000e010c36c9131012a23c4479902510c2409c03882111a26039c0a884f711d63a220aac0a702421304a50815502c60f4602190bb0cf60b0c3e0904723124c345de416382c63c0c1e88eca82ab010c26080a7094613143408155064f1c1c03987e714e6336430687f127ba10f20aac4c50d021b7c38380a70222046c090854f0d025284260804309464f7474b90ed02561d2c995923313ca188c51883c30f4904a606180bb009604a436f81551e96029c8d792091d8e13dc0a785ed09a2045447888f3056721848138e4882ab001c79c81290dbe131434091310e0e05547a482278b5601ca0aac0071e7244c447c888911e623f481386df0982017c0538ec70bda045403883272b2e0b544a58197036a0744746814f02aa20a409541299dfe029c45a81151d8d030e06180bb056604a426280071c6a089c36c84b109964a1c478873304c7098c2894129898a048405d80c3056611ac09483e7086511aea50863b0a1646ba219c4c50dbe1c1c7a783e98dde4dd2094c0bb01860acc26286810db21c1c1f4812908665284090928722621ccc47885ab225e247c822808d0a723b22219c07522610fa605d80c305660f9ea5084c122de131418ac1210a9e459495a93150b6d0ace06180bb05660c540038e351e7a00bc25886df099618644788ba3225e3dc4aa4891e862b) (ReplayFast.packedGroup 6 0x389c9bd88f111de21bc7e38e0b14ae0662036c047014a01b40238017098a02bc0569061001616c471a8cc526f623c448380751ca214f4656407589861eaa036c017008e02bc0569061014a38d45bd8e52802f005c3be8046802f041c03a80170232011c025813300da39847778f4b096217b437393b080db04cc03a8107002e01b403d84911d9501ee09d806d8266011c03a81190096005c7108075008e0464025806d08ee016425f846d0a22145c837803f020e005c17384c51c7a1b9c0698707274600ac60485b512962aac03d8fd704e6123422c407b9c7a38bc1308b0500f6092c27391f9038a2f1a09dc4b110fd04ce1d28046820f02bc0234075815a011a00bc0170d02011c23b805905ce131405780a519ba190408382c9096204cc40484cd00e601d402380af098a202426688f1225e4a6c042868100e61f9c30588f71276409408c86710b56038436681c11d923d24780812b05aa150c9f1936712963a3c14c86231129041e2588047015e029400b81071d8e483c71c41078db219c4023847719ba190405780a500b20e2497588f712761b3416a8a650e62065c9c48e1506e2381a00bc4b1098a005c34082eb026601cc2f892e511e244bc2d284c5002e1a04175813300e6011c05281071c3a051c72f4133898a1c1a083c04708ee33743208e71014a0464379805905ce575497288f711de24ec47d8133053e0a8c08386710d9a0b544a5877b032e0fe471683711f8e3842099c4c505d61a043cf82de802f12c400b40d383720ba44a54017808e11dc25f8119009601642368017053e0a9415180d3020f11dc02c82e71c26385c1058fc719d1034e02384bf0232012c00b82a500da4b9447c888911ee24ec83786410de6016433886cd05aa0bbc5328731032e295c0ea4017808e0464025801700da04ec0a78a57036a55cc1b9406d8bbe01b200bd2e511e244bc3b88047097e046402592e511f2222447b893b00b241bc32086f3002e387433886cd05aa299439881970ce5005e02384bf25ca23dc49d88f110de409483786410b361bcc02c80170ce21e7cab886cb0d9a41243c883ff0faa0b544ae8a650e6222ec0cb846f071a08ac2a180190265005e023803f08ee12fc97288f7127623c4812890700b211b428b906f0c82166c379811905ce3e9c338876b0ea21e7cab886cb0d9a188c39a879107fe1f5416a904308b22574398848f09ee536c6528e09002e381431488a70a7e2954367406d8bda3872025c47700b212fc236851120de0b9c2518fa3267a18543a49360808f12c4083804b008e001c03682a506fa1bcc0ab80d30ba6177c2f58de91bce37b482784af01f654941b540d3820e012c175806d0d021314069804b008e13040ab808905d601b426281ad22ca0b540aa85a5011a44bc2ad8b9482af011c044804b05d6103a0aac04b027601b2083c04b008e01b41528771009601b43799098808f011c1be80071b121fb42f6837d000e01b40838de70962010c02592e511f222249ee8dd9014e248c6d741078bbe001c1be84b1191e012c03692e5020e23c44778dd910de029c61c8daf1b3a055c0cc40d38bd60b7a061c62d1b79011e02380d306fa363c02582eb00da1a0426287070185034e2518043098201b402582eb0d02131438380730fce336406980a7064d034e262806d0d02012c17580730fce0df4379815b0731011e1be8047098a012c175916505aa130402f806d0de619c425889e72b2e23c4320902508e608446c180d31b0e0a8c18a940681a7117c062404780be029c4a38043294213041be806d01a63514337929911e24094108869527ba05549958dbd1b52188c02340d3898a01b4340804b05d61c1c02f80a70946010c260837d0de6074c6d9867113ce17b447888f9204a22241088dc3057642dc100814f0056046c086892312da25bc0ec89d51bba34e417c8c390a76270467490ed01a50c5632b94f083a7029c1be806d00961bcc2ef937b11e2241c81285bb03a633f448a41d380be029c1be89470bbe012c9bd88ef00da1bcc4788907204a16ec08d84a30e7e23dc49d886f098a1a0417587072942130418a88b7191219c40cc810d0422366c4cf8dbd0126074a18ac04b00da1bcc2dd84c50d020bac38389470946010c1be82bf187240f40a7867109621d4410881991b2e080427e86cf021a00ac29d8a0d09da43b41f64199896219c4043832b088a06644b24211809608440364307997a1f8216fc70700e5094e24f851b102a094a131c0311efe01c20aac4c10a9e45bc02f89472942129c0aa90ed1f3616da113c0430982017c7d1821799ba0bd47eb87308187030c0394211853e3b3a0edc9490439010602082bb040210cc015410780da012c37992e511e2241c81285ba818712c437985ab0b3101b603680c3042e001c5cd80c300da076c021804b098a1b9c1758dbf04f209840838de72176494c6ec874b06760a6c57086a11579041e0ed80c300da010c02582610dce324425886bf020e029c6f4800b270623dc82893cb1bb2372c7868d9c83b7030c03681db173636fa0edc0c300da3624aa2804a818701b40258211044e030c025800700da394c37389e703b6098c47842278186012c003806d1ca646a478c41db89020b7a061c227009601b426281db22c61b9c25884a5000e1afc175820f062a18dc31880c3197e)) (q (ReplayFast.packedGroup 6 0xd40b29400907736149ac8dd2907312ec24e82db0cf62e4c38c87a52a2120a622c822d0b31050e25d8142904b1b6c3dc480b88ea14443e147fd8ffa142a404c10d0bae1ee23fec037098e49cc42c888510ae43542f1816d0112043427e8ed525d2074437c80c70a7629723f9c85710b214ec3f7d0d5110a3f242f1810d00a23b540e880d9018e29723f6c47509723234250845324ca15e479f47d581b2180c977413b88ea12649a7813b08ad1f4602284b908ea1abc9a78c8d0d291f26ac583ee8e9b11ec99e93ef14050d2e8f3834b0e9a4caa3e1cf9d224d1f0608d87b98f6a27fc26d8a1e8f6b1b4c26e95648f57264c26d89988f4b126425d871918051e7e3228a7e8f17464486b478182ea1daa3bfd0490f422f7a3bec31308b11d1e33d8f6302861d1a3b8c1bd18cd043e221810e8ed700c492e404b91ca012a005c5e300150f464fb83d08ebf52b47e34747857a4b6a393c59b1c1d1c6e393871a840b08148fb455d8aba4d222cfc6230b3d1cfe25088448e77130c63544898daa12222dfc54f0b7d199ea138fd521e9157e36d867109fa14f42e58666870f157c1c3454da81a153238fcc4b20122e3a00dc009003515be2a18313248215ba38ed0ed0c911c067b584fd0222172c0ce43c9891a55d420741a789fa05cc06c8701054e0cec42d88572bee231486a86f91cfa03a4088840f018e144c246855b0f42069c86683c88e03186caf880d88df3186c4aa80d88def3ac4ac58ec28de703543d646a38dae1f3c35146ef8676215c86a8e7c8dd70ab404846e7933e13744c946df8302036436f899a8dc7175c18646df894e0d2c3a3874d298d1b6604986be8d9f4474177426384d2098a35fc10d0e011aee26d8c1e8d63336460f46af897211d4893804500c64d3c31a84e90a361aae1b2864b18591a969f68fed21611a8e66c8a328d0b17cc5ab46838dfe32fa33ac6dd22a919ce12f821685db36141768e34800f001c41243af800e0eba321c00711d1188600389628c37001c3fe436d800e0db230cc0070c85183e00394848c17001c6584605800e35da13dc00704f5180e00395868bef001ca5345f1800e32522f6c007193117ae0038ce68bcf001c6ba45e5800e35a206cc00701b1177e0038cc88bb7001c66345d3800e332a2ddc0071cb516de0038d008b6b001c68245b3800e362a2d5c0071c3516660038e0c8aa3001c72e454b800e35e229cc0071ae114d60038d068a27001c6f9450b800e3c7a276c0071eed139e0038f8a89c7001c7c744d1800e3ba2267c0071e8913360038f408997001c69544c9800e395a263c0071f0d13160038d64897f001c7c244b1800e3962257c0071f1912460038ee6891b001c6f8448b800e3d0a240c0071d8911fe0038eea88e3001c772446d800e31a222fc0071d4d11660038e80888b001c6724433800e3a9220ec0071d45106e0038ea8881f001c6cf43ef800e3a6a1f4c0071d150f9e0038f748733001c6f2438d800e3c4a1c4c0071c990df60038f7286e3001c79b436b800e35621a3c0071ef10cae0038dee8653001c6fa4327800e36c218ac0071b9d0bbe0038f1c85cf001c77e42c9800e3c82115c0071b81085e0038eb68423001c78d420b800e38a2101c0071a29074e0038d168383001c71b4199800e33320adc50d0baa2472089c7cf0225055e36e916a82ab336462a4147897e153c24b413ba8da1e02099c007015a3b1208cd4a11989041e10191d880f71d843e78aa280a313f4b0140478c0638d2005c4fd0a69001e003800a802f479c1a585052641002e08c8107002e1314005863b247d002e083811900f6005c09980470dbe029402380ad001612c4028820f027600d42f68047015a002c675848b28c904ee02380ad001638d47208e5104c20f9a028c047015a002c77d8e2700a23c1a099c047007e42ec056800b0dbe12c433d8f9f1ee20b048c486310266570401a8e9e82673dc402380ad00161a0435f8cc51c6a382c8a08f0d208e130c7284119808e005c08380ad00f61b7c005813b02323cf42f686a5275a394a08cc133020e01ec08c8155008e02b400581470c0632ba0a3c13b008e005c083807b0dbe0804262870722de02b4005803f028e1d048bf8769115204345158a2f0cba139a0aac047015a002c36f93a91c69046603d8017008e04ec05681190c46051c100803f00a600ac9908503048645bc97a834706aa0d5c1a980d704de43bc32792b50c42027c38d4147802e011c121803f00fe41aa09dc133020e01ec258813b08fe3cf209dc047015a002ca1f813b0c5a389a09dc047015a002c9078e2719da38d203dc047002e127c01f805988ee0164a22806d8982085c2a24017802e01b4258807b000e011c0a3813b014a393a0a3c047015a41da09dc4c5008e02bc79c86df19d6107478a407b800e011c052801700da3df42588047015a002c72785ed008e02bc33a8f3880db001c03684b1002e011c05780ad20c21b7c03d81332712011c36f80ad20c2002c71a8e41198a4dec47b905100ae3ffc713407b802e011c05786df00da12c4056800b026601ec76c86030e663cf2099c0a5008d01ee02380ad001638d47208fa71ca501b600384b1002e011c05690611182005c023806d00f6029402380af098a1074713407b808e02941cf8047015e02b4830800b0b6238d46628cc31ca6) (q (ReplayFast.packedGroup 6 0x4f424080570382046c08684cb01b20de4173833b06960db413c89ae827b015c0cf813d014a036420f816f0bc6065427e810d032251b41d2864907121b8432281a6832326541c08a76827b067c06c816f021a031408d841f0bc604f40868b9b06da09e423d89b4827b0b0c4fb80d90982528434f81910ab6181c4cc89f313a23f0c09e843d0f5e27a41d88a2283230b0c0c889531779069e54d8a7b04b22a4a019c03304be08748cf8308833f015c2d580a501b2069c193819f23862daa0d3c53505360de410b419f864e09a4681853506f20b7416182790922181c2e58ac480af03642fb8057033e120426785e30f421ccc45b419f81b21c440cf85e3072d067e26884fd00221b6c3944145a092134202bc089032a015c24080350bc641149ac92e910ae122c2a190d5124a0fa202bc0d9054202242fb808f10b222140a280c500ae178c4914145874a03a604480c480af0a8404788591f92214c46b885b107e224c828853516d6015c10b80370dc209848a9864523de0c24007866b0432148c2938acc817b02f4074888f015a0cac2668111028a131c469942f10ad051631c8b910422023414e818481d302f40d380e90766067c0a286ee833f02b43be4145814e067c0a283892aea05ee81684b0828b02b42608d1905aa0694260805f02f61b6ca9f83932aea082c0a284b104be0a7c81b91f11141067e088859902130c4c432884d226503a60d380bd015a06f411a8513062a0a94afb848d035a0f24152898510ae43544298fb110b64144afb867102e61b6c49c803520b613f4042854301962d1c8bd895f01c603a41fd83990212252c0cf82d510f60c0c18288ad18c108d611a83592a7e22ea1acc2352a7e0d6442a88b886b30d64469885721aa08d4022805f09fa05cc1e34359805e0d6211ac23505ce133c15584fd02e657dc4c2848b10ae4354189876b1c960fa211ac0ad07420694204842f05aa222c11a442f854a1b6c7e84409a6b255d427343a190aa22e404483a108be116436d825f26b23f4c2358432834f02f40d38639014e070405685b30416097c0538b91081216620d3c0bd0c7202f40d388b5085e05cc27e84cb061e0c4c86a890921ae01d4245442f97220fa20d3c0bd073e02b40de8035034e08ac14e84fd02e62614afb885310ae21647d890d51f920f242a180cb168e45ec2ba80e307f648dc084861f033d069e1d08b9108b20a740b98184817b1b3c0d380bd098e223c26680d9054602b419580890c3606121e3c76b02ef031c841415f82be04c409683a7032e427c2ec40bd82ee02b437783b30efa0364824892f1f92430449690d5204e24a448086db05461e840de850f014e06942e985db0c36044427e803100a202f43c085750b92178425880c7001a032423e853b01e605343e6838b22b210bc1e3450f8626029c2cc43b3814e16ea0bbc0d902ee22d41d984ce82ef03640bb80ad0e22190c28785128c87424c42d8857207e4354824804509fa21543c084ed018e48920d3c1a7111e190c377c0a70381190e05680a701b216ec10585b32092044427e892d21aa1be20d3c0d9015a0224787861b034e00d4266832b0422190c048825f0222216c42b8893204e43540338068834f022430d80351e1e0364056809110b640fc3779049034e0b9a377c0350112069c28546cf97361b3c37780a704151bbe377888f814e1322377c0ad0dde1df605385b28ddf00cc06c80a703820a6c12f811109fa0cec37c886710ca224c426913f0431076e12f8033204e223c0ed46cf8d9e02b43778211045621541c646ef81b202b4377832b06fa01340b046ef806e036415380ad285a215c86a86ef09fa0cecafb8e7d091a103c2618fa88ddf231406c46cf81b202b433d86ef04220b9c11581770542023c42b90d509421df4afb86ce8ddf19ec06c80ad054e128437788f10656103c88e95f7115123c6044861b01b20a9c479808901b250b442b90d5022213f437c46ef806e036405688f1065650b427e86ee91e3022430d80d9054e23c4479c185099923c606c831f2859041e0838d4c91df0aec383811b1c450ae615c875f031e1c1c52f48eb9ee203621f6c201057251b41f648e9854a0aac6dd48e58c5a3722191c32315311cae06c872b05460b9a3e3c7c7087a108c05f87970de22fbc5f248d1997e361a217c42f00d10dce0ca8373087a29f2139c27321612326266829f0421231627e8111067615b2460c2690811098e27e80cb04c522f636986f100e504ee010813b01f50d661ac845e91770e841f448b987420fba45bc17309fa4a244c244878f420ab4375905b10b2121c7e48916916b02b418a48a9815a1232452c7610dea19b244ec49b028d0d061a091bd1dc1225e33d8ff8912b04344c841cb821a261a0dfc1bf130e072c51c487f87062812439c5e309fa05a4424884d120e2184442857701ca0ee48a241cd82da218a0e5c105039a072a3fec2eb0e660a8c6c3433f920e1e8419f8a588cbf09841c641cb934e2aa40e58a3c8a8313f40b485e3021a4ba42b692bd0ffa150442c8209110a3f2467a81d90cbe15da3f7c169006a1fbc2d242b391020acc441486d8bae178c25f47ef90ae1fbc42c44a7894e062c9ed92330b2d21a653985ef0ec22882431c93f011d1ff62b187fc90bb01f435f48519f964f8a405c80b00c5211661c83e8907b) (ReplayFast.packedGroup 6 0x4148ba837c820b0414263805d016611c2082c4c100be472cacd838f102a4882074c0330152012a03ac20d09d9012e01980b3009602f403a805100ae00bc93a8857204e08ec02e84ec817b16ac02e85ba80eb00cc02580bd0bc605b4069810d00e902f601980af0166046c042804b064e13440b981110ce202f4acd81b50c0e12442e5853d259212dc4b59182817b02bc193846f063e02f2069c0af00ba144a05ec0af064e00bc490404b8166012c05e80571d9a0142025c04b01931304a4181412b3501d6ae69274809702cc025805100ae01d405ec20d0711015e057805680eb00bc93a885724e222e2025c0b3015e012c2d585b3021a16642f184fd00622262025c0af00960c9c20784fd021a00d42f1889880af08341cc4051841a2daa025c02f0d72520cacd838b032e248442988591f622214820804b08dd013e2488f3107cd012e2f18fb4806702f4025804f014a013c238811b0066014402184cd098e1b6c1958115057e30e481e80571192080438381910d4a3e5c517837d0ec2067c0394057899a131c36d817480a311c406c8167098e133415184a30db60cac08a805100ae1c1c2a4405781b211c4108834b0c261afa028c4cd08e2036420f832b132242dc1eb821104be2622019c32b08e2013c2f284c50066036402b807510d900ce266841f022a12a42f2867b06f20b0c108829b04be01c4424884f111a414401982ff03f62a0a027c0c500a2013c26684710992131c36d8165054a179415c940b0421013e26684710992014426385a510b22214062803f0db6014c06c804f083e173449182d50e6221b2028c0c500a61324238810d02ca133402884a1074a00fc1be840701920df432284710bca13141c98075261230d425f40c98dc2191406c8195083e2a6c4ce879f03e229ea028c471021a13240b2818f074a00fc1be85af0c8a1e7c03e899c809f132423884cd083a131c9698859110a216c82882a50db6054c06c8193221610a416a8257009e305ca75819714ca12fa027c41f00a621b45328197036e436c0e7810520aa14a48748e3f151a4054544404b817a014402780c90902133c2f184fd021a034c42280870a86032ca6d889911ce2414018848b12be0c54025837081a712040e085e309fa043401a889907d205a496e87f32579032605e8109014a02f4027805102120514069813d0db619c409285e300a60e4c27e816902ba174c2ed81990ebe082c14f8039019215dc96485710f3a1e44258847d0a7614fc0da8731029a0b540638ed510ce40fc828893b0d1603a431481fc819300e414f810d02d21b6c33885e3121a2414484890f207e4354444868d0d163b540ec81d10f3a1e443148019002603340648419248e229c43c81a082bb3cb429d87ee81a70424052804f00a204240a2815d0db619c40c781690bc616c427e810d01a6166401a82a517064b742b6886320b621643078337032e1e3c4428a6503b21054a9040d389fa178c04385430196536c97488e7120a24240cc84b11f62257c86a84c322f60e2431381971ce2034c10585170e8244ea0aec5e308be0ff42dd414580a6134433886db09fa02942d58145049205cc01a8939012257dc429885709223ec486a84110ab61cc416a8fcf0a6a1d7c1c98217029a085486c414588de05742a18087007e014c2d58249006a0244afb88530922257c2618b6b08ee0bd2084c051018a30e40288109009e051436d805102360424086804f028a031415f85e302ea0a7c0d3817f08b1069e027811b00a20afc0ba903d008608043838a1f0c0e06443528a2f033e11ec4ff419f8086017c113802b089233a450685231425064651482390d0e0f8c518417f918208aa0bac70713a9051608685e30236144c0188169018a44cc424884d10c222141898ed5228a4f0c22f80c7082a065c0bf81bf2136181a09ec5410b7504260288327018a044461c810908dd03a636d830507ee4562027c04f090205a407480a5038200d41d283710c0a12d4045885310ae235c86a8fc108c503a6027848102d213f42f18051062a03140218dcb07d2150c463404f80a205142f1804f094203a405285b1007e0e941c48407021a19140cc863905822de403a820b0c0e098450e8fbf164103a60a285e300a2015e086811b0cf62764160805709860e3c2ab80c500864624283932b0d4e4934a50847a80af18e4303836d04f226ea027c05105822de431c80e9074a00fc25084070b620514044813d00ea015c370804f05aa41b49ac82ee828b01440a285ab008602946e58327118211ba0a2cd030a6a014412495f700ea124209ec35703a60dac13b829d04c21914564405782da015c41483ef07e610ca02bc16d0c0e418c02b838d1fce0bba02bc543010a178c14e920116e625e4429886b0d861adc836405180ae05140e080a5027a051426780d90902178c028890921aa13f4086890500ae070402184a30ce21e8418a811b0ade1e041f480c70032004c923848b098606d42ad814d092e0a34015805f0e99051609e805701b205142f18175014a036408681910a2621cc8994191883e05bc2f182a3067e44e20bac5bb2092417c02841458b5613440a286db125224bc27e81751f62235c4808fc90efe2984028847d0a8612442e4846f082203cc05289fb0f9a0c9c284915905aa252c95d8b6a827b015c09e81c1014a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0e2c7e7087a18643858a730dba2f445f6807d0a6227d200bc23d01b2127ca0a93210b6202bc0568273038a0ddc28f81bb0aaa15741c183b9235e1ecc3188637002e165c09b83bd078e1a6c04e91d6878f516c1d18d7d23b10ef6350882d07450ee605780ad06ee0b7a1c1c49f015e28ec3d982de86ef127c0da854f0bea16441bac0a503190716139803f093e50549908053038a130c2a785f514ce4ad42c7834d0c2e1ec407d90830c7d0716139823d038a0e0c06c849f282a02bc1b880ad16d6107c1b593210b6246bc3d986310c6e197c1c691410dc20a6c2cb814f015e0dc4052830907120ddc45141c5893e505428f8273047a00fc22a93210c4602bc0568375038a0f1c117c0d90a3e02bc20f848b0a1a02940e08603021a01f44cb8589142e0ef41dc89cf13c208bc00b41c581b200fc24f8455015e0f2420f848b0bae143455981c500fa28421e4d3210c4602bc05683c78266124416f83c1a35e085c1bfc6e10d110dd601f849f08aa505499080af015a0dd41c191af0f6645fc03f83ad105610e41bf83c10a1a122c17786e116850f063228c3e875b03641e0850d17ae2f541d688170d7a2f721d6cbdb106246ac5dd83b3075a4edc5cc43c189161b843228bea80ff46bc01f849f08aa02bc416882700fe01f422083b30a1a122c13082ee87672f644f8853117990e0e05782de86eb02bc056838306ea1cf43b483530c9a19145e74383a12a10e41c18a0e84e708f406c849f282a02bc056843d0c3211fc1a382730742147c30684af0bae12b21d0c0af00f202b423f8a65041e029416a84e30aa21bb40b585d884e702bc03c803f093e5054539870b015a08f430c843d04e6083c27186ed17a22fb4291852d17ae3d445f042738a9602bc24f870b282a4c842d880ad0a3e06ec30680730aba155494e858e847b127c05780ad047a0e841d8870b04e606d4368807284e708f41d0849f014a02b41d8855108fe065c20d815304e617244434273a64202b411e81bb0a9e127c26184970c2e0e841d8854b007e16c42c785910f7e0f8c91983e504e50ec63db8f6508c206ea1d0c6dd0ec2127ca0a803f08aa1f9c53980af0e164c8461983a1007e29cc057870b015a317c5b543a1815e1f9c38585ef189a3d4462085250ced08f601f849f282a014c11e84c30a9e299424b834d01f60a2401543798dea1ba426742fd85fa02342d5434d8986153c94085c70bea089c3ef423d807e127c22a9321282a16c4029851f047a0d341bac07d141d0d663f882de869b127c3aa8a730e7a1edc2c7826f22ce450211ec49f282a147c052849f015a18343db8f65282a096c11e85ab16d6092404680ad092200d48dc423d893e505401f8455015a18343db8f65014a096c11e807d00fe17241a681d986b2043468481d90962220489785a5045a139c8d782ee86b302bc056860d0fce10cc1f7850d021a27c44dc882d04c201cc1098458869b029424f80ad0c1a1edc7b282fd82a202342cc425b815e07041f4813302a60d6211ec03f093e115405780ad0c1a1f9c1cf9415264203b4413819f00e503b603f80af015a0e8417e80ed156a14c455740ed86ea0fd40e2880701da16dc2da8b6b119a0d3411e825b0c8e193458d42fd80fe01f417c89b905fa0de4a7043a180fe01f417c80af015a0e841d283b1136e0bf41bc8a0c876314ac0e28ab0874b2dac286849087430be4292852313860bf451783798d4238fa17cc3790742149429189c305f2275a1d0c3a10a562dbc17c8b14874326dc17c89cc86f30de41d08531161a0be45b443a1963e0be45b8437993720be44e74359815e0fa424581331fce0dc219fc3c10f0d0ce62f1810d007213f444c42dd8dc20b7211fc7cf096e177419c40c7818e4ae2070c01110a6235c42d893b207e00d40b882ad010a19c49e684b50c8a038436a895f280e47f48f7905b0d961dbc27286250c560ffc11f43378ac600ca195c05d09210c7e51887e9145d0c1628f8bf90a3250341aa87170eca2d12181ccd918850576152815c857f0afc17a830301621332181c0af05eb0afc6e880b70655044e2cd85dd02250afe17a82be85bb098421442bf8dc20cac15f83031bf219c416e8e951b850b761818df9010a19c419584bd05ba169442d8853207e24ec46b8fbd0c46449c23a8de723fa12d4322895f23de37dc365853b0a121f3426d85bc86070b74181832b05d62e6c6e180ab1b1a0c1418f885b20a243cc184431f907a36ca182c0b506550c0e1818ddd0656073c6fd80b5084e36ca181c32b083e02d46d942dd85ba0bd6058803285bb0b7417a8d8c85bb0b746fc829d1736370a17ac0ab06550b7619582a5057f02ac6c642398472125a15cc2a924f506460c88abc851b02542a84259837a158c05f85e90f8d08ee33886d5179108e667782270b7908d63928559044e34bc2de42278ab224c2091c58d0246112427883ec842314f450341fda8ea394a0f8c27906462ca435a900f20a62c94593880115e5073e24e86fb033d069e37294bc83431b84322871e833f19ec16093e8821319c40844191abfa479c359417fa1de24ac39741758f9211620aec08f1f5e4b820a2d20b0fb21e9a0a0c4b908ea323434a889d0fa20c649b5944b1a8504f66fe8df71b8a169c6ff41098dae457a082c7130e3503a656c852d15c500ce01980e90152) (ReplayFast.packedGroup 6 0xf400380d90306053c01d80551f3e00f400b87490076053c00380d90066060c2c380550b1602bc029802900b2130c04f8cbf05822a8438591ab079620ca02cc465002d0156019803f0486016431185b1015e00cc00b805700aa132c1b883e91d2e19c422184b5258a122a02bc5b1002e179c22f84ed1d2e12d437184e680ab0a94308403b807a001c06c80330076177c01e80af038200cc00b800701b201542248f9f043d015601e80170066127c01f85df015e07040cc82430c4601542dd9265239e071469a820b07121b841308c590961015634085df007a02bc0e08033043e005a01ec03d00aa088201ec03d0066001c5d580d880ab00cc00380d90f7e129402b80d31eca103c08393db0316164c2cb8b2f00aa1724246815104f20db40cd920d0136086a083c033094a001c06c87bf01a63d942078057062a16cc107848d0336041c607822a820f001c31c80d881a7001c06c80331f3e06f40698399020e130c2468449021a046c2a64107806617b42f880e18e922ce2069c7490bda17c401984c11671015e0ec8032800f061c003822b008a00cc8b785ed0be20e7c0de80e10152015c06984c1235e168c31d82c7020d03860038033093e061c11585ed0be20c5407091af064a49942d98d3502d601f424640e1800e0c5428986db0546061c11581bd11de001c01ec1bd0189001e0c38017015e00cc0e994ad014a00f40ce8007043e05ac07083970bde08be74b82de81c31d3c2f3846d01c205da10fc5bb0dda06640de87071d2e0b7c25887e70c1a044a02cc49f00b106765cd81d282ef52841b5403d807a083c057803d091602bc00b84f723660dc408685d7033a47f201ec0a5015e07040b5803d002e13dc02984cf006a0434008885721aa05dc07141d3815e0b9c00b80a5041605ac10181d31d2e01f417741878066087c0528186838b12940a38544830f02bc0e28187038208f4432885927c9061e10480af073e08bc169820f002e071427b8167067600e408680e510ca435442c88830122061c258422f873e082400b8c2f015e0714139822e847b005c27b823c84e700dc0b584f70122215c86a823d821a3072117c1c5073e06f40e0833b0d7e107c1c08b48843f0434117833b037a087c28982a904120e7c08d874b02ce1b644c7422f837a031410f82218152034a10fc1bd043e1554110921b00ad088610f8209073e06f418a820f091a043408d86df02ce01f42d9421f83b2103c107848d043e1db41cc421f8bda06f426083d10189086e51b857d154907660de80fd00ad05be0b5816f099107161cf8abb053607020afc10b1122224c432884f043504b6107803282531e3c0ae411d8d0222f2080cfb10a8e522c00c815e81db0064241812c80fb0a8403e408384c21b84184407d8bae0e5a02ac54f28d1005e00b8032805300fc958873d15e2020a00bc5b1007e127c9909415002e0da40148a7300aa45bc8d7863522820d5405780ad06c210fc385807d0fc618341ac407d86d2130c27f87e080ab0d5405780ad06c210fc01f8a7306ca0da4311849f0b620154261854f0e764ad414481b702020d3202ac0af0e1602b43f1860d0fe20d1c03c84af06fe0b22014c7e7007e127c22a80af01da17d416f80a5015a4c8400b91af06aa1ecc1b485b10c6218dc8a085970ed20d843119415200e00a406c8439031a06c402a94c903f60a1403e811d03b204a40e241d98382087c1734129883e04a40a2c29b0542082a094cb5f16b214c44e4411d81b202bc056837116d60e3414d885c80531f9c24f80af01da17d416f80a5015a4c8400b91af0f660da42d886310c6e45042cb811d029e1724a0a86d10582067c12d8145044245e436983950052482c27a850917f204a45b583e7071a0fbc14e8c9282531b448d7849f282a4c8400b83650c9a188c0568129038b0f04248412982524914344845882530bbc322810d053a274a08ec3690b6218c431b9141013e411a076c7e7002e0da424f93210b6202bc03f82df0986153c27f812880ff127c0e24017893e4c842d880af00a6005c1b180ed00fe04743f382df038b1ecc9ae41b9ab3a486208ec03f093e29cc03f941500a6005c076851f06a202b458b407f80a6005c07680ad00fe1832076c4c30372476a03fc07f2642005c1a880af0fce1edc21885f501da104c2058273023a0b7a0a2c5ab071212c47f38598823b0d448d786a12ba103b624f94150bea147c03f87b71eca005c21887e7014a0e7c2e4835106be00fc22a9321015e02b416f825b235e18dc13b876905fa047407683b303b20e9203fc01706a20d7c01f849f08aa505499080af015a071411e85f50a3e0b7c8d7863704ee1da403f8415028a1a8403e82f9026608bc1b841458f66127c1b185b1264218c431b91410b2e0d443b4814516ee0dd203fc351093e4c8411e85f5038a02bc029834505be18dc3b483630b6218c48a0835f235e09dc3d994150c9a01fc1bb84030802206c051878d24160bdc1f043778bea0eb41bb844080ff127c0e2823d0bea0d4499080af05be18dc3b4835f235e09dca0a882d088201fc1bbc65f06e10d1611e85f5038a03649908351015e1014209840b04e60b7c4108345077909ce03987b30c6e201211ec1c501b202bc05686190c1a06e41d041c5807e127c22a80af015a071200bc03f093e115405780ad047a)) (q (ReplayFast.packedGroup 6 0x84c6ff821f1e4e0a7401884af02ca354c42b8039204e25047c0403984be042c018829d02ca08b442d88571126409c86a80690072003c27b821d0487188c9b5421f895e01b47c08213238637fa109c0b1095d07761948029015a11fa0e9cf491ef62cc472f41cb897a12540ee82270b8d039e01480b7015636646bf81cb038636940738da0838b1b5418b40e78052038c6bf80e7038a02dc0e98d9881cf12f463c8c75235e18ec27c9265059a039a0e2cda701c635fc04680291b2e071437f8d99053a09843bc822c838b369c0148499042617cc6d181bb1b3a1f3c25e86dd09b60712109cd97005202dc6cc82790dca09842f78b2283a7072c6d280290386368424d808d01120bac63c8c75037a1bec2fe87b3220e11d46ce81d31b2e09e4116826110b6214c41f88d70dc219148f795f91645074e10986332219072e0e18da118f231d401481d30395070e10f81c31b49087e10f829d15d2365a10fc029093a12f49f1885b20a2090c6cb8897043d090e014826105ba521c6cd81cf1b4d087e5fa889e83870a9437693e310b64144133885311ae24ec81f80290932178c0468c7318ee19c40ae940b27a610943c88d970c46189487a912709ee11d49a18d9d0a7e4f348f7870f05b20b5c0e141cb805202dc6cc8da3016a046c05a81550bae04340dfc6e10f71066e0cd833e8257374c25b8d99061a3732073c0b502aa038c07381bf037602dc0aa80e704e6046c0c6828504861e8c608812b0396363c370821e8397072c03e8d7e8397066c0e542858256107c139cd9b07f23f9c6ec412b9ba636646e6876d0255090e08d889502a906fe071818d0dfe1bec21e8423222106ee25e80b502aa038c250805f08ea34fca3094a100ee090c13982c50dfe1bec0dd87ed26d614142819265020e3fc428d9277102a16042bf835517fa028c1a481bf2a42039e07395bd1b0d06ee34981ba84e711d403b8d3f097a128488393b30fda096e33d81ba848712f4121838e847b13a411e424388ea01dc69f84bd016a125427781bb26d608f628d946d0d5506eea5086311fae1aac325872112960d7c39f81ba845f19ec3d284a10df64d1c48c84750f5e20e2110c4bd071d087e0de8165183106763e78afc8333350c27b848482b712748834155864e05540ec8db508ea36bc8fe88d9225e02dc6d5821b015636040cc8db302b61ecc26e849d24022fdc6d4415b864e02dc6d5815509ba136c10d849d03b236d425e8db919b21f3c3728ab682ab06740ec8db5043e36e43e7815502b636ba0cec327043e137c0ce421f864e086c24e84bd0df602ac2708d810bfa06646d94155864e086c24e84bd015605546c086fb033213842fe8db282ab07646da8db90f9e3374193821b093a12f43b085d5033a137c3fb8154833b36e40ce81d91b6a1f3c19384bd04361274358421b83b2087c6db41e38af208da0ecc327015636040cc8db30a9e12f40ec90471b6d076619380ab1b0206646d980b71b5631f463d81d39d2e39b46a18129829e04a20ccc327016e36ac124821b064e12f405b8dab033236e40ec8db70bc2074a0ccc327093205cc05b8dab0492023c42988d70ac6022425e81990bf236dc37d93470dc211d46d7864523de14240e789fb17264e620ccc19903c5087e19380b71b5602ac6c082491b6a502c6d486af1b5e37848fe41e383c636ac124821babee36d20f1c0b7064d0666193819902e602141938249011e216c429903f12763ef4311821b1b5e11d489381e284371b6c19385f90ce212d44af854308de03cc3e686450d95076636b8671049234a20e9cca925d107162cd845d0a1a0c14181419d864e1b940ccc0b71b55062e25e84d519b1061e9f18fcb2649059e058847500da0c8c57c406d88ea017c022806d224d05464348078800f001c193414b8ce61202071cd47015600cc0a882c5029640442c081070b1602a4071839f0e960294161827906da11ec56b8ac107862c220a8c2c3015600cc0a590110b161fd20a5c0ab0066010c254801708aa11ec26094a107a1041e26094a12171038e02180e305a2296c055803281c702ac06c40d389860b6a063c481062a122c4a28370814306f408d40398072097c085924f21f1016626e84df1815015e28c851f0e2e0d543b44055a7ee509c6a140198236272a009c0190026547201ec7970bd21bc44718a9507be313a01dc03b0052019408d8167022a0e7c20f899107ae09a44c4403b8052019408d839f05ce059c1a58eae805300ec0b280a10076015c019802900b200f400b85050a06127c27b800701b2043401a805510ae435406380e280ab001c06c85a50bce0152050c0330052001c4754057807a005c01985050a06127c02c8029015e001c06c84cb00ab1ce42aa839320f643bc0a580a124ed00a601e80af006600ec044801709ee06f417e85b10052132c1f480cb021a00d4071885f1f621e1c74b848a805300f40de803b01120bf402b8055006600f402b8243015e00ec02c810d007e06f404482fd00a6473c036802922fe291c29b899280af00f401d8017006606f404482fd000e036423b844900ad016601e801700b2112401d803d029e001c06c80330306016423b80d300af3e7c01a810d0b62005c27b80af00ae169442b885921aa2214a1493230bd608ba069c5b1015e00cc044801709963a5c12d40598066) (q (ReplayFast.packedGroup 6 0x441c25e808302aa001c23a867b1a6a49dc0468cbf04e50646074812b00f612f40418155093a1b840c88205045219ec14e803724ee125c04680e70122216c42990511f620984814812e84530554095849d0d2e0b3411192770119081603d84bd0106127433d815504ea364c69a92771b1e08fc073419181d204ac03d86e102b606420cec2751656364a0c8c00701d232fc0c4c20904f209d46c38abb0ea62b2a074c0b700f5020e05a807b800e09d401985b30bda00a42f880d9094a055403d808d034a54942aa86d1070e008406a81072416458203dc02902aa001c06c80330be217b416080f711521efc0c484a509d629ac2cb81dd222e509c03d40078106001c07b8033094a0674153839f041208a410286010f661bf4a2a827906da05c419d867b03220a6c5218adb15ca0a8c26083d9071e2b4c2c083a701d2420456a42a38732191456f90090c92193c1af8722853740d41a142058452020c00380f7115200cc0ce82a70e1607743e7867b01fa0adc10283990ff6193c3228b848453020c0038033094a082411481dd0dba1d8433d80b326ae09e41b68b3a8453020c0038033073e082419d867b016646d4095827906da479c3708ae0810702dc04141bba4ee2ddc93288dd13bd020e0ce8037016a0554153816b0256024442d9051083e020a0cec2750b6602dc13a8c6d18e202d40aa839f041204ac13c83230536107c0ce8d8f045e10f455f82290445067613a812b0dc20c8c13c80b5097a12742cd81bb1b12191415186fb1b26336421e819c85472b2c57b8b3322fe193c48c835306be380a111c15b0256088c15182750552363c3e781550bba127425e8cd9057a0f6c26f8a96857b137c5f342a982b6088c09586a10546055425e82990dc2127415e82bf0bd24f8c42d90511222521c13082a90f9e203c3318cd909ba305215ec15b044604ac34b82a302aa12f414c849d011e216c42c9051110a521c130927701ce5354154c2bd1b890a8e05a82751b26055416080bf05ba0a8a111c15b0d2e127413a80f71a6a050c26e81d905520b040c98a7482b704ac370822301ee0764166822902b50b3616084168453053c11482c3057d08a624e8d350d3a1a120adc22301ee127425d822902b60b342a78d3500aa08e434d869d29222d5c91c83db0caa2fa2166c275044603dc0ec82a9058229f48a78192858703dc0b481d88453088c07b81d9025617cc13a86e10582108c1b9422384f60b0c09586e10072175c1608771058609d46c9812b05520b340de86e1097a127430484db04461a6c896849724ee3a742be808d05e5088e58088d504f2194499b8223045211a42e042cd893a19ec9ab42c3825602d40aa8427093a1b9425e8cd9058617bc4618be085873f8c21e8bfd07ba3e842f7880309b62d148d185c0855306f4160843c85470af46e442898bd205b44288572850b1704a068b4482570c54095827b816a0552095c31504f606ec6e9867b097a12742eb82851ba249dc095428584ea36145cd8dbb006e09ec6e9816d09fa1e2a13dc315093a12f433d9249028637446cc8b9b067236ea13ac0a702aa02ac014421f8b7a40546a142138b7e350a097c53b092a0a441498027071604bc05141f780be252c261809b0b7211cc57783e122f20b041ce41e782864c5439841c784ca09a475841af949e15a4543873d0cc215aa0d6c26504d23bea0afc4b50911049e2a784bb210e22fc2748d2281ef02d409380f7015a130c019854f209e4ad424f87830fbe0d84842801f00be40548e34127908200ca07bc0b5035e057c07b834f06b6084c056812105d609d45e082c5066217ec0d684450be2080c12f81c71ae61b6c5538b1316462bac09380a71ae6048417585df05a6057468785670989071e5338032835f02d427b815f053203dc1a7835b042602b409082eb04ea2f042f8820304be06bc10789d913ee2ec4262862101b2177c13d88af10b621648288fc905fe34842ba41af81ee048405685f10426080c12f8333066235cc36d81af091e128c14b955d0bbd06be0d78d35006506be0af80f70e5a0d742fd81ad20720a0c4a5851c82bf03dc090821302be071c05a8203053e35ca0afc0f7042602b41a7835b02420bac13a82c5038e02d42f882031ae6097c36d8aca81ef084c0d685fb2a5e130c05a815f0066153c05381af01660a1492482d3043e079c9f580f7185e10b207bc0f706f644ea0f3c1f7042602d426181ad0066029c05982852492087c16980d90a9e06bc2fd90a703ce3e94a9280252a720a2c95a41e783ce00ca0fbc0b5098606b4019854f0bf6429c197849f03ed079e1d783a303ce20442c5842c850b06b405a803302be084c0c487b7086e4c7c9fa930528ba0fc41f582811295087e3958b60843b4bcc6ea82690ee5084e05a815f042606b42fd952f0986011401990a722de1f5c10c8cbd0b7d086627480fb202a0d7402d86c08427057c0d685fb015a0114a9784c30066153c8b7849f238e1444183415f835a17ec94080c1816a00ca034c7e70dba1c2c565400f807201e400780a91ccd003e10f8f2700d202fc19d82131bfe099401882a702be0864007816080d3084c6ff821f1e4e09948c780691cce084c6ff803900f2087c79384af24ea4a6c7c986831f2901a601c8079018212ba01cc4af007202ac733403980723bd405a84ae8073) (ReplayFast.packedGroup 6 0x1c02c82a5010603dc0ec810d02360aac6dd82990e66119c1878c850052202c022827f0daa37343228a2b09ba27f202cc083000e016436a867101ee07640148499006a0594ae293e5021a24e46dd885310ae188c03688d721aa43d46e684f72461016607b81d9000e1b6c061808d011e216c828826710b23f2442b90d512764f4c312815d0e6a1e3c0738059073e00a40668199057d033607b81d9000e502c33880cc8187001c07b81d928161b6c3388059073e00a4061885b10ae216481f9051127643547e4868d0d16099c3c787350c4a126407482bf019b1e4401a816d0bc63b5427e810d0ae20cb4066856d08fa0cf43a8884281d317ccab140c38b4a001a02cc05901ee07640038029010600142e485f30bf20afc37085c504b1016607b81d9000e00a402c82bf27c6216c429903f11ae3ef482486230186449c23a8dd902be47bc0e1850913f5016607b81d9000e00a402c8d43025222fa02cc0f703b200a425d854f210e016407b81d9005212ec24d84e108ea05942828007010616fc5c9834f06b61da413e859f27a5016607b81d9005212ec1628694800f03dc0ec80290976020c00282751b22375400384dd09be016466e8deb0c8a301c2f18df90a9e03a40d18711083e3ecc5e2831d09f61e8c10f40e9800a03dc0ec80590052001c26e84df19ba37ac3228c070bc637e40418ca10976318c109405981ee0764014800709ae12ec0028f6309ba020c6ea82751b22328c6508059053a371c405884a80b303dc0ec8029000e137400284df01d2214c46b811300ee144442d883f0c82135c25d8f630da6020c6518ca100b21d7433587c30439016600280f703b200a400384d709ba137c074885311ae044c02f81e71b4a21647e482751b22328409592b71296065c02c81411bf101662f1926d039a14c402c412b84ea00146c880f703b200a400384d709ba137c074885311ae044c02f81e7011a01dc36980831baa12ec33e90ed0c2a34d440a8df91296178c16a8fcf180a198c02c4113800a37ac324864f23de1c541a9922b0a121da460040e9800a03dc0ec8029000e137413a8d91194632849f18df91d2e05048bf8b40800f00140418dd501ee076401480071c021b940748df90be61d1408d87d281d300140418dd501ee07640038e010bd21b9401487450f81001e00280f703b2020c6ea82751b2200a425d85f90dc203a46fc81730bc6302454a849908ea37ac32281a1000e312c16a849515de2e4c1e9829081d300140418dd50dc203dc0ec80290bf2328c65084bb0936153c18c84751bd6191400390ed1d2e19246a18c310f6214bc2968a2b15e23192069c0b70065020e00280b7005202cc10d4081842a371203dc1c502ae37b201bc0092a39001e38e8c4a800b2e6c002803702aa00a424e84bd0cf63d1c00391ab0f0a4a2c3f282e921b9001e03d803702aa00a400380811b921bec25e80b7093a09d40698919025636f420f8d8302d61b8433d8c7f1902020c41a8a7d0bfa1cfc0c9408380f600dc0aa8029000e02046e486fb016e1274069891904f221fc04140d3800e02046e4803702aa00a405b812b04ea360c03d8dbd054205ac0028dc50f1e1ecc0c382be81071bec24e8919105e136c6ca8478810300dc0aa8029000e12f405b812b04ea360c03d8dbd0542107c0b580051b8a12743f387cf19b2081421e8b6280f7001c01b8155005212f405b812b0dc212740028dc5039e33646e485dd0f9e01ec35d811280f7137426f8c0c800b020401b81550052001c03d820f057e073c00285e91b91020603d8007006e055401484bb016e04ac37082751b06083c15f849d0cf6050c8098f470a76034c6de81930106107c2ec8dc905aa1bec0fb8dbf17260202041c79b05420a22002c03704ea001c03d8d83041e0554014849d0cf6050c80980e71e8e14ec15f871901a631fc64082c10f4a1acc3c787bb294a1cbc4828207269a3ec414a80052a2901ee01b8155005212ec24e86390e8d00de00380b5173608aa003c07b025e1bec24e819f00f604bc01b8007190e322c117403782b600dc042807b025e1bec0418007041209d4074812b04f20a7415f80b5032205540488853217a23ec0f8842b0ea60fe437084b70ba2061c0c489771f9e2c8c3c788ab11da0b5426d86c30ef606720f8c07b039e04ba0ced17f1665056e03d812f0df612740038275033e361a097c08300f61274003820904ea04bc6c38d931b1a056c07b81d901a60b0c2f480b7025609e419184270446067426f8a4d15e60f2c1ef867b05261acc981880d147d067605b80f704ea364c0ec812b084e088c36e8a5115ee0f7c0ce86ac82b701ec05b8275025e364c0418d8d1b1e173c03d87cf097a127466c86dd041209e419181f1167e1364585412f80f604bc05b812a825f056c07b808305ea05cc03d849d01a6076425e82eb045a08144298fb10cf6125c0a180e704524c0c097422981060bd40ad80f702e608b4429807b05d6081410482790dc2150c14e808504c241b44b98acf0d8a1b24435415b80f6020c17a820901d204ac13c8191053a08b442d9051016a05540ad84df040a08a46698dfe84531744114420582aa0814095422984c22b120adc12b0dc2082413c807b02b609845654205859a088a0c8c16d04f5020e03d800704ea064437d88d100f6064437d849d0bfa)))) (q (q (ReplayFast.packedGroup 6 0x24041827516aa023c1528733190a0202047c01309360024041827518e2361404087fc80fb01640098007010609d404780e51b1e361414f8d830d5e01f481d8d8881cb09d45aa8013000e020c04282a50556374c6cc8dbb0a8e1f445408dcc811f004c24d8009000e020c00282751b2237546508dfd053a371c87a80450fa208048bf845512c237ac37084dd062d01660098007000a09d402c8d911bfa023c6d28c93024d023e003800500b237f46518ca10106375413a8d910026126c25e8009016a15540aa90ed02ca175c1cb81a301033d9437992b880b3004c24d84bd0012001c041800504ea016405a855524ee05543378081006a059436a905b12721e3c3118f651476165c87a845305a617f40c5901d09b24e6c4724081810609d46c286db000e09d46c78013016a055408d880880b3016413a8d7f010636140038d8f0026002400286710db612dc03e887510e221bc81f893b122602049b5934f08ea34fc311804500ee02d43208ee30d2214240aa86cd0d961e3caaf823f05aa1f342e48d93129620cc07f8c108103236c13a8d89000e09d48fe8d8e80fb09d46bf80071b1e004c0028787024d0166009849b010a02345c1885b10a640fc030807d00b2004c00480831b32257c7de82431b3901f6009849b0012020c002853b0a8e366407392e104361e3c2ff858e80c3002400380831ba63ef431190f50251016600980cb1f62021400280592446049a02cc0130012001c0418dd312be3ef41218de8802700cc0418005093e09d42d983150a260a94014821b000e047424680090ce2004c93e840f1a7a05645c1844310a60e64573878f2a8e040406c40138026103c0418005006600a410d86010e12144c33882750b660c541528007023a123469e815903da25c2009c007091a00cc0028029043618040ee87cf01061c2424f82750b660c5428982a5023a00242aa955b02fa46ac2cb8d0d17160f5406c4009800e020c00280090026023c02c845d088601840148513091a047410d82a50ce25034286849f006a34f4207955b23560efc30087092bb60772030c013093601640478007000a0184337807d1bfa12f493b8da5011a3f9c093406180b2018425980130a061414221808f010a001403e8ca1194612f48fe88d921de0394459407d811e0024152808100f9039629d92b4810301841f9805880fb023c00293e5024d018600985030a0a126c02c808f010a002400380051bfa327464f84bd054a43bc93b92b5170614ec5764059811e004c0048007000a01646f58de9054a01840aa85d702ca04341cb819b10c63764ad680e680c3016405a839880b3004c00480070106001402c85ed0be2144c246811d09821414281849f00c201cc3f387cf0baa33640f18c5080c3020c002870680b3001409384b9011e004c00484f7000e001402c8dfd193a017c33886db054a11d403b84e90a3603fc0b285a5021a028c49c885705aa43547e787d10102039202cc009011e12e40098007000a140c23a805900ee05940cd851b00fa039c0d1818300c10166009849b097211d464685030a0a002404784f7000e0a9403b93b321de49dc02c408f84ea16cc002808f024d03062c08f46811f001c13a8d8f0bae06f425b80130b66126c25e8c6d0a06043408d808f1b1211d403b85090a3621dc1aa83651afe2f8c2aa9277051608ca047c01304ea16cc24d84bd000e363c22e850d281a28442fe8d9319b21f3c50c401384ea023c27b82bf000a36440608155000e363c2e8853d02d215c448289090026435476a8037800600da047c08f0227001415f816d0182086a047c0090182044c36d82a5057e19c40aa808f10b640fc3458623000e13dc4bd906507f2048c094d5c51b89048e0038c9d0066020c09191268227055415f84f7000e00146f18dfc801313dc0038083000a374c6ea8671096e044c15f808304ea2dfc13a80831b0a02140038dd324ce00243c5411381060c540028113024f02d410d411381060c5424d84bd04ea36140038dd3037a04340b2811b022617f42c38cd9134601e2089c1bd023609d40418d8502ca04340038dd30bae140c2828315097a0c3c64289990b0208da074c1651331030e3c380e680b30234073808f10ae4354242400784ea01640618d8d18da31c474b80f703b200a413a80590186363425d849b1ec603a46368c7102260eec13a80590186363407b81d9005217cc00280830e0a0c6402a854f0976126c11c8d9301d2001c6c286db0a222a2c2b28d88822709d402c80f703b200a40618d8d1a8622fc24d80070106361436d8d350a9e31b463887b70f6243bc0898287031a06d4279411384ea020c02c8d8501ee076401480c31b1a350c3db8d87083e001c3fe85f302262d745ac881d09ba2f0a089c275010601646c280f703b200a40618d8d1a861edc6c3841f000e1ff43c788bf029e0014411881f0ffe2db42968b8681d3001c13a808300b236140618d8d0a9e03dc0ec8029093612ec0028d83053e0c8c13c862d21da03a40898d430f6e48cc1698ac6822709d402c80c31b1a31b46388e9681d309d402c80c31b1a153c07b81d9005212ec24d80831b0a360c87682790646001c14f86db1a6a17cc63680051b2608e43828427024e2b2c1ed8af6819b3f5c69f40c381ee076401485e300b209d40418d85000e046c086882480b3) (q (ReplayFast.packedGroup 6 0x2a42aa80b30012053c0c180d900b6009409b809b009e468c99f80bb015e00042d5802f09a20ab4375885b10ae224c86a8a9f00cf085c19d806702c1013e05b800901661554054814f0306036402d8025032e013c04b809d026a02bc0008473017616ac01780dd09a21bac95a88570f7a409c12790ad04ca011410b40dd8aaa0bac09080dc817702dc00480b30aaa02a40a7818301b2016c0128197009e0bac09080bb0bae0cac27380dd894a1ecc0838a3a817702dc0578001022a009404e8137032e060c06c80b30236053c05481d113d22204441912f10c2409c47e80dd017a4dc489483a9017503762aa80090dfa12943d98497147619e427b95690171013e057811b0002147c028804f022a175c87d8a111102143489783890022246c03a402580b602dc0c180d9015e02cc08d80a90aaa002417581210002039c0a68021004a40dc07d8051009e037408a85d70eae017403a86fd094a1ecc8b181bb28b6288c14d831b142903ee260894b08e60b8c2d640e7a356566c06ec0af0002147c028804f022a175c4d38a250b52284202dc0b7015e02cc08d85550012000402d81b101a2040c06e91ab2b3601440278519022a175c28a8a25143a0b8436389da81cb0d541b081b1146903760d894c881ab0cdc26340cd866e08341be40c3841a05da042c0c3010a26fc3308a26818728ac4e0865714510216329865b1379020e4cb89950a462682040ce1d1c3e1c0470c407d984203743b1407b85c22a7a030c061145e270432e8a2a80c301844df86591385018632d86651459016631d8278807b02ac00540378a4226e2013c9c30a5a26ea00fc1110035003e1348e14801703dc007818f14ae002c05880b70002046c08886e7003e1b8471c401f81ee02c408d8001016e009c4cc85e308de098c70a400f81ee06d419a855b09320054055800e8017007c005801b81620002005c0f7001652ac00d80b71d8e09240c2401b801603dca55846f005e4814189400b811203dc00d800b031e02c4000816d0bc603dc032811502361eaa013c4db1325002e00d80b1000249d442b88fd09320054284800a803f03dc0448499002a156c19a81b5001f04ec007401b81ee022400d80b10002045400f81950236126401380090ab606d45d28958804f00540da84c30f7217240798227004e137423a89a901f6072453189f4804f26944ff81c9119627ba00fc499002a0cd409d960e803702c407b94ab0112063c08680b70236264c00d810d0dce00040c2826905f60bc44c489912782263200dc00108ea484479c40158ab63d1c0da84c313f6171c0e585f9081a21f2009c05f03ce3372007c1792c1d002606980b7015e130c2ad81b521120cd417080a31296007c24f847b0a65001e1528b36800b0aac0178f6d2535000e7b281830f5a2ddc06a91810f950006001827500b200046c68013000a05a4093400384ea000402c8d8d000e363c00980030d5e477c6c4400384ea00146c880831b0a360c14f80071b1e12dc36d853d064618b400d8fbd248624b400a800324ad000603e8059057e003c16a8027007a1b6c33882a505aa004c24c80850012001c01b95c500c243d43118fbd125224cc85e8001012101860038dbf1b8a110c2598645042100f602c8112806f03349b540278106009c6dd81132b89009e04180071ba6004c0048045269e25346e6400f80b20afc009849900fa00dc25e8009000e020c13a800f08b6114c9b58113003e00b401180a3016a137426d808b02aa216c4298859207e22147e4883b1f62065c0098499010a001c152803d00c2030c99285d1072604143c781d5052e4a2c20a866f106a3d746f6400f8026126404084bd21da00240038005001e45fc9a7847500ee1aac02283010a35003e02c82bf002602d40aa816d093202047a3867f0cde12f4876862300fa00dc00480070106001469f8027001e03940518197251601ec22a802d008a022c83c923310b6216439e903f110a039c36988e90d15039e88388310b924e9a03dc67f2516137426d844d00f600ac39e813f298241e2072c67f0932009400f845509ba136c4b084f5011e02e403d923323563c42047c7550e7a1da41a790ee80f702e441b8743079a0f74550400f804e004c69f8059057e02d40aa816d093202047a3807d006e00240038083000a4acc382807b003e115426d8961001d01ee00280830e0a001c009849901023d1c95980271a7e016415f80b502aa05b403e803700f60114226827920f2095439e8e8280f700140418705002634fc05a81550932002400384550056136c81b800f9faa01ec6e9803d001d009e0098d3f093202047a3867f097a43b403e80590012001c0028027004608040518455060241e4919928b09ba136c39e8519017201ec09e408180b20afc0098499006e12f400480070106001424a939104f20c047a9856107260a5c865802700462bbc919863f0146472422a813902aa137426d816d035d01f600280591bf2001c0028788806f0164003800505ea020403e80372bee37f201bc2f5006e001c1fc807d2bed00de03e82f52bee001c04181ff1ba5000600080370f8a37a2040c2f5000e020c00282751b22363c6c2855f1b0d01f604180050e221ccc6ea40598026126c25e80090106001413a805900fa1554876808f1b2237546508ca301021c42047c0130936) (ReplayFast.packedGroup 6 0x2d405592a50932046c00a84f721ea2d049b5827909b600b4013805500ae00dc04e805d8a4a2c6202ac03d1a8622fc02a87670f6e1cda013cc23004d00b60048499002a13dc22d802d26d643d405a92a50002004474c81ac802b002405a92a50236000424c801521ea2d0413c84dd00ba044450586611419017608889b6802b002403a806700c617cc25e854f210e02d4952811b000201f400a82791d2e0d741a793c525fe020a00ac5050a0617cc24c84bd046a153c84392a5008a017410c9263002a4a0404b81b701ae552a03ec54f210e00240008269061e3a5a03ac06700c617cc25e854f210e126469a847519ba4dac390805a80c7002403380b5254a046c0558001093212f405994a108ea018c66e936b00fa01b49d9935506c20d9432880230f7a3d1c93b80a90af202dc03a8111064626d205bc0091cd64e9203ac001016e04542eb899900ea26ea05bc011011a1682059c00900ce02d4952811b0156000424c84bd016602dc05d80bd19fe3b0c67d811104921b840c287b9029e57042e4935a817b002405b81150bae02f40b287b90f6a4a7c36a86dd10ae3cf403c8d530f6631ba05ec5d7022a06fa05dc009016a4a9408d800109323b7c6ad8f3b1aba045437081650dce0614054829d21ed02de017902d24220024aaa8ec88167002408d800105da04440408e1f205a3862040d101108e235ca3a8e510bae06fa033c009016a4a9408d80ab0002002c05d806705da044404080b7037d019e055800b017602d4952800100ce05940b980091dba2cc47634067a54a000401780ab001602ec05a8067016602de00485d70bc6074a033d2a5000202ac00580bb016a046c24c8067008a449c20384db016e045450e87b90ca6286a05bc02f016702cc13480b680cf4a94000802f0156002c05d80b500ce004405b40bb897a11d4031823d26d5019e00492a50002045413c80b502361ed403384db0f72286c33089ba80cf02d49528b41056a046c03340b7816609240488857204e451c76f878b1db902ce0048ec70f163b22057c5050a06126425e8cb70153126402d80c0813b14bc2948b0c813726ec29389b8812b0b949514085801238d411d8e3c810704444dc89c30a4e26ea02ec35b00b900de4db8037137501f623a936b234601da03dc24b064101d60048001064605940084067801209e4000811101090176004834f04fa53d2008c1c7001302dc0088033041e0022028c7eb063d0026008803301fa0144004854700ba004401980af0002019c1c68583012a0b22033c0af08f601440088033000204443179483012a46ac1a387cf0ec201f2004c05d001202bc00084590f92004407e803280bb4674008405180a2004401984a505d604840579163235e168c31d916f058e017c083857f055d01461778011015e000408880330c5e03f41f340118166017405b8051042e0044a05806680a302dc02e8011015e0004019807516d6014424882eb024209b402284c10a9e4ad40bb808900120b844a58b8d00f6080415891710cfe016c288839d04621a9417e811b079e0444041405d80ce004404480b700b901d605b820c80a302cc04e8075016e026c028409d816602dc03a809b0b3602743ba8216813b019c05b801100ea19c4057800101120024155929b10a63ec4a4582fd023603b408881970616259a03ac009016e019c008808900ba1402033c0b70166002422f80af0002004401784d102a6032c03384f7240a43e2033c0670066127c268807509ce051c04e854f0022022400485f50371027605780010236134408a8033093e138c38186dd0ec228bc3338fe10f32142a03ac0090136117a033c067016e139c07b807480cf019c0088009015e000405b84ed0066127c7b588d910c2023406581110ed618bc27b83110a15026e49e801080cf002405b845e809f1b54a314011816e0042012c2650c5a342caeb82b8802302a400880b30179004605980108047352c3f2401181c6004419b84c88023038c14680e30b5600242cc812d047e12c2004c0b30012127c05480b7013a0364057800105c20044260805f1296032493b8731032e02f401286dd0cde013c0338603166a354c2688859110a26b2008c0a9016e014404d8009016e030c17082eb024202bc8e59483056e19ec011839b231205fc2818902801302dc00480c90199002605b80110176002452040bb815202dc04e80d9002202bc00080d300ba02ea069c0b701a902ee05d847f0b5611c4374802f090d02ee2fb816f0b5502769cf80d2804b004405b847f00ba138a008c0b70066025422780b7015e004408680b3093e00942aa800905d6048400080bd009e233c0b281770136027421a81830f6e57ec05d94b51296075c18587cb23560e4417180eb01a20b3c45840bb89ee065c15990fa813b019c2e480d9015e000405480bd26e2180c42c888503a2065cacd809b80ba01d2033c0d9015202f415682a700ea1dd4285401185c2155405980b700a2130495a80a90b5614d4175812101ca252c0d9801100b714143c94011815e000424f83b101b2180c008809509a10046156801110b6215c44990d500ce39e487a40258aaa02cc17580b70242009402d853500a2130424f92b50b2a16443d8879280b702dc00480b3015215540129457009e175c0578001022a02f408d80e8809f0cac2734025816e))) (q (ReplayFast.packedGroup 6 0x13dc00840158006004c06a80c302420a6400a80750982000c33d90470f2a03ea00ac2990006004c06a800f0176029c01b815901ee02f42a380cb010e04cc0188443009a51d446c886f003a04c40fd84468027000c00780bb014e00dc07b80bd0a8e021c09986810ce2004c08982ab00ae00540878074802b011424f8003001e02ec07b80bd0982030409b84ab0f9e29cc66c82508027000c3388681024a003c05d80f7017a34f449a8b830886065c42d80751276252c16a8109026d003e0018033000606f40148065001e0312008d1af024d003e0088003001e00a40188065037a031a008c00301c6035400780bd093e00a40858065037a130408d813701821f9c351400f893e000c014810b00ca06f469a854f001e02cc00980e301aa00549958617002201d402f811b0182129c36a80d9141a04ac01285f500ae287c290804114250056001812101863a5a009c003005201940de80c48023000c7cb8028801f127c69a8003005201940de80c500865364a6b82830e610036369813900e5002e09a901f0a1500161658848800702ac001800b000a0034058812e800b02c4000800300160034055805528ea237c41f88e1009a03b406480eb0242001400a8623093212f408a802d0c5e01e402c85f90c7608d407280851f3a19c436a804f0f9a0ffc2ab800f0482170c07985bd04d6065c05a85091136033c077400d802a11d466e8005037a02c430a864b2456000c0558001022a04f2005c0b1000602ac0068001000a007c00581bd02360202006c0050162000408a84bd002a0034a50847500ee337430a800b2766004400c80131dc60182009c00b08ea00140de8015097a00e2008c74922a20384126400b81620004006826900ba00140de8015097a004c00594a108ea01dc2888c0310264d42005c0b100020034134805d000a009c26d80150892004c05580b100020034134805d093212f4008875b005e493434c858f001500be1ae93c4802702ac0588001001a09a402e8005037a004c01d84dd022a01c442388d702362704376802e807702c4000800d04d201740138004802702ac0588001001a09a402e8005037a005424c847519ba004c30a923322a2350c52b818f02363dba01cc25b19b900be0588001000607f2006c0050162000408a800d0bc606fc00cc00501620282006c0ab000a02c400081152266211c46b884f107e09a400a863b0006188c0068e610dda19a43208d3f28ea393a006c0050162000408a9133108e235c427883f04d2005431d8635008a000c311800d19aa335c4528e690bfa02bc9a781fc801b00140588001022a44cc42388d7109e20fc424902504d2005431186ed0cd219b432087611a7e003400c80b10002001408a806e8033005431d86350c7a000c31184990232395466080af2282163c3c787b7008e1a42006c003016200042fe85f300723dac72a4003800a02c40009211016200040028ecd003201b40858165007609a4090825d002a18ec31a863d041200bc3118499097a020c06e80e700ce46fc8a0808b001a012424b885b10a6215c42c866f207e3ec486a929f110a344c27b803d00fa1e1c85a90fb01d20dbc00181130d1d00f624c84bd092e19bc00281bd0162046c000803b04d2006402285f31a8604fc13887b70225006600c803b016200041348121002a12f407a803d01c2001405880010216005431b8631024206f424c84bd2282046c34c858f0b9217f43dc86dd00f1006601d80b1000209a40908005011206f400a84991ea641144298fb104ca042c908814108ea337403b8615177e48cc01e8d43021a1e1c05b8f6501fa025c00c403d807602c4000810126b200f4086403b800a411442b8005204e00ea030c01500c20c0428c851b08ea33741b291a480c30054022934f226a2584112861d09ba018201dc0b121fe0002004c0090075050600481ac823b002408e413f8012054209ec00902cd04ee004814a80d3002403440c78012031a09cc00906f104de00482de826b00243954133801222d2097c00905d9011e0048046825b0024099412b8012058a094c0090e1901ce0048072824f00241b6412380121862089c0090e6504360048e6a820700245424101801243ca03cc00900f103d600480f481fb002478740fb80124752062c009018903b60048cb881d7002465a40e980123a22073c0091a4903960048e3c81bb002479e40d58012133a069c0090e15033600484cc8193002465d40c38012132a060c0090e0d02f6004848a8177002424040b7801239ea05ac0091c0d02ce00483e88153002421e409d801210ea04bc00905a5020e0048f3880fb002479d407580120dc2033c0091a4d018e004827680bb002413c40598012389202bc00905cd01560048e34806f00240e04027800204540de811b1369001605a8004801f4a54a3a4005801202c40008005015600c4088811b001e4e540b38e1880233f6c39e8af1006e027402e8b0e800b02d400280150492004423a82690012019408d8111139644b44da4011800a005431180270c76092484991bd0022215a013c02706820012013c005002a188c003401183b63ad2002c009002a188c05a80111d960014004806d23863b0a008c00900ca005431d80590022009c23a811b274900160048eb100220012016c7610ce9003e004800e804f002437b40158012) (q (ReplayFast.packedGroup 6 0x2c0008111009e003c02582691355001e002804327ba127c000804f22de42dc15d84d303021a94811867f000e005c029803b0b0e3002003c49f00864f7485b81810576408c249820100be010402b894b012a0a3a002c00d0002000c0228013000e417400c805b001a01140038003000a127c07b801708b63f5c00a9037210500660068045000e41740008003002645bc24f8019002e116c260863526810066002849f003216048104019800a127c00c85792041006600380010006004c002800d0a06011482e800322de127c07b801104020ba401580190036035c1aa80f903f2027c95a8cb7004615fc31a91ff08ae030497f807b105e41ac04e401b813e49da00cc20101e2446406b837b070a556c14090b0800f0264002c005129606ac00684c100be45bc24f800301ee004406081370046338c0f04005893e029c001800d001e03dc00b800309ee00040088031022200b4003804d205a01ac00284e6800f000408880450006004427688d3000e215c311902700e24a7c12b817120d60362009c0f7003100360068003014e00040078117041603dc12f805d0c5a012c260805f053e044400f8071005e213c16a883f235a028c9c2866d03be00dc04d400d8022029c0018001001e16ec285825f053a018406c800d01a61f6c0468026801b004400180010a16003c12f80f709ce044403985d501ee0004008804b001a2c8c0f989c080030124001801b0022003c00980291a0614d424f803f003a008400080170dda3a5c24880c1007204da010c201093e14d4681845508ae3a5c2a2917f092225848fd8b6a803b00440098029008e0154a0582168037000c00880291a0614d424f803f004200045b5801d08b6005c180801b098634d42a785f521da023c0ee80d30c92576200dc01100350076008801c8043004401f849f005214d46818455003b3a5c00dc60d0fce04da008c0030036038c0088050803305dc81685388023129400e800301a61ecc30094550036003c0718019004a000c02991cf000600840ba838d02b2044414e8010804b000c07180248037012400d803d00522e6c10b8b6b01c6006401a801d001e1b4c130820f092247f462c88d90c4644bc7cf87d4807b00fc000820f0a890066001801900920152016c17b0711006600c8003004b007406987b329420b1436984a500a2180401282d5005e0a6427581070b1d009630080f70982017c8d6894b244e41c401b81a900ee0054137844b226d0066018800300320e2200eccbf003a06f400180e300a200a200ec003004a003c07180d9005a03dc00e402d80da009600184a5004a01648e789190c6218dc8f380d900ca166c033803d00d218047ea8b53005a1c8432484c101c100f68e784a5004a24640338631001e012ca27803d007e337482e84550a06498c7f68063070a1b84142406380c604a41b28247048a041406b406786ae0d9c0318aac80b30094252891900ca019c06c859b004a18ec22486370c62479c0378601005a01643ac95d902ed01be007821700d20cec370804b289e00045d9864516d500b600784a50c02016436e842100ea0cec5d38b9d176a2edc03781f50a6200b203ac6dd040645043b081ef17d901be5ce87f9177101a6034800e80cf036400793ed00ce18ec7f68fd50c0201a610b86e104c2333a033c025094a2462032c0030e4e03640718025094a019c48c859b00d213dc25286230c7618c422484510a8a45fca0680650aa620640a791fb001e2dac1c6945514d2032c1f740658a0a294c032926280d3294c252858f292201fc2a9863700cb0d3c3b480b8804b00943d98003001e038c06c8069015203dc0338727003b12c400e82a100c9019e03380d880d3000c07187b300d101b6107849080d303649fb806900cf07742a8810300cd01a600784210dba1d845f640258f6615ec01280bf0442016603c80e303ba15441508066804b01b402c85850af608847fe80e3208e003c06c8025098201bc354804b04d201a2037c4a500a6114a036c20f0af608843d992ab0af616242c284a501b2183407191af004a1b74036803f003a116c3e786a9171501b636e93f7004a003c025826900d20ed459d8a51050207943058149011901663d987a9041e006c01487dd00920162033c55100cb05c4013406182e2036a02ec4b103d60e2202cc00f0152048c24881a708fd015e98a801480ab00a42d5405380ca11ea028c0650189013e032811a8097019402e400188ee000201fc03f000101260568000808f0294000403d80a60002008c065002100ee3ad82188073166c6aa403781fe094a017c777001d00b63c78050802f005c1884027830a003a00cc0192729002e005800e804b051400740219662003a00fc11d001d007607b88a8803309a4007401580be1304239401380521342007c1210006030c00780bb025a03dc09980bd002602cc00a80d509420064066955b2a4a05f42aa91ab0042034481b90710376044403c84c10f9e175403a850d03d22a3c50c80df023e0dec5d640198006003c05d80a70ac6012a00ac0030066000c00780bb002602cc0538037034a03dc05e955b2a4a05f48d59037002a0364686817100f218042ce40158006003c05d80132a4e02ca009c0030066000c00780bb0026035400a80a7006e0564099812d0222004601880030122215c813929f00e2) (ReplayFast.packedGroup 2 0x600cc0018001000e0014028400780020014088804f00864f7406c80070696002c0068011001e002409d4011800e012c000400f81b2004424f89af13120edc1e283ab136627144d880a9063a0a1c3f38d3500e50036049800b800a004402193dd000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37770 : (runProg 6 (evenMask 217) (s37770,get4 s37770 0) p37770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h52 h55 h71 h72 h74 h85 h98 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37770 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3277,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z5018 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1580 91),(R Z5765 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z6882,Z2477,Z2477⟩⟩,⟨⟨Z187,Z3470,Z187,Z187⟩,⟨(R u85 Z1070 85),(R Z5153 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1881 37),Z5976,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2753,Z7312,Z2753,Z2753⟩⟩,⟨⟨(R u91 Z558 91),Z3737,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1223,(R Z5376 u36 36),Z1223,Z1223⟩,⟨(R u10 Z2136 10),Z6317,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z2905,Z7507,Z2905,Z2905⟩⟩,⟨⟨Z706,Z4657,Z706,Z706⟩,⟨(R u91 Z1426 91),Z5499,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,Z6716,Z2362,Z2362⟩,⟨(R u121 Z3138 121),Z7790,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3304,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5039,Z909,Z909⟩,⟨Z1621,(R Z5787 u36 36),Z1621,Z1621⟩,⟨(R Z2537 u97 97),Z6943,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u71 Z346 71),Z3545,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1109,Z5188,Z1109,Z1109⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6018,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2792,Z7367,Z2792,Z2792⟩⟩,⟨⟨(R Z616 u108 108),Z3769,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u72 Z1244 72),Z5398,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2224 44),Z6452,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2938 121),Z7545,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z750 u7 7),Z4918,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1501,(R Z5612 u36 36),Z1501,Z1501⟩,⟨Z2392,Z6773,Z2392,Z2392⟩,Z3178⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z941 27),Z5074,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1658,Z5832,Z1658,Z1658⟩,⟨Z2594,Z6983,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z395 72),Z3596,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u85 Z1130 85),(R Z5317 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6066,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u55 Z2817 55),Z7423,(R u55 Z2817 55),(R u55 Z2817 55)⟩⟩,⟨⟨Z660,Z3835,Z660,Z660⟩,⟨Z1351,Z5415,Z1351,Z1351⟩,⟨(R u37 Z2284 37),Z6502,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2976 121),Z7661,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z780,Z4948,Z780,Z780⟩,⟨Z1517,Z5691,Z1517,Z1517⟩,⟨Z2431,Z6798,Z2431,Z2431⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u52 Z1002 52),Z5104,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1787 u36 36),Z5861,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 Z2660 52),Z7024,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u10 Z480 10),Z3651,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5348,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2058,Z6245,Z2058,Z2058⟩,⟨(R u55 (R u52 Z2866 52) 55),Z7458,(R u55 (R u52 Z2866 52) 55),(R u55 (R u52 Z2866 52) 55)⟩⟩,⟨⟨Z680,Z3884,Z680,Z680⟩,⟨(R u91 Z1388 91),Z5462,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,Z6592,Z2325,Z2325⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7707,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R u72 Z811 72),Z4983,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1544,Z5734,Z1544,Z1544⟩,⟨(R u44 Z2447 44),Z6836,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3282,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z883,Z5022,Z883,Z883⟩,⟨(R u91 Z1590 91),(R Z5770 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2484 u108 108),Z6921,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z247,Z3475,Z247,Z247⟩,⟨(R u85 Z1081 85),Z5161,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5987,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2774 u38 38),Z7334,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z3745,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1227 u8 8),(R Z5380 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2170,Z6338,Z2170,Z2170⟩,⟨(R Z2909 u119 119),Z7514,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z713,Z4905,Z713,Z713⟩,⟨(R u91 Z1430 91),Z5504,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,Z6722,Z2371,Z2371⟩,⟨(R u121 Z3149 121),Z7807,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z5043,Z921,Z921⟩,⟨Z1627,Z5796,Z1627,Z1627⟩,⟨Z2548,Z6951,Z2548,Z2548⟩⟩,⟨⟨(R u72 (R u71 Z382 71) 72),Z3563,(R u72 (R u71 Z382 71) 72),(R u72 (R u71 Z382 71) 72)⟩,⟨Z1113,Z5261,Z1113,Z1113⟩,⟨(R u101 Z1941 101),Z6041,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2797,Z7376,Z2797,Z2797⟩⟩,⟨⟨Z634,Z3810,Z634,Z634⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5402,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2230 44),Z6462,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2942 121),Z7565,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4933,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1505,Z5625,Z1505,Z1505⟩,⟨Z2401,Z6779,Z2401,Z2401⟩,Z3192⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z970 91),Z5079,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1752 98),Z5841,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2641 u116 116) u119 119),Z6989,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3614,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1136,Z5322,Z1136,Z1136⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6070,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u55 Z2826 55),Z7429,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨(R Z668 u69 69),Z3841,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1357 u74 74),Z5432,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u37 Z2294 37),Z6516,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2980 121),Z7673,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z787,Z4955,Z787,Z787⟩,⟨Z1525,(R Z5714 u36 36),Z1525,Z1525⟩,⟨Z2435,Z6805,Z2435,Z2435⟩,Z3209⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3420,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u52 Z1008 52),Z5118,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1811,Z5922,Z1811,Z1811⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7035,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩⟩,⟨⟨(R u10 Z484 10),Z3666,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5357,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u121 Z2093 121),Z6294,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2870 52),Z7465,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u10 Z684 10),Z4093,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1392 91),Z5473,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨(R (R Z3102 u108 108) u116 116),Z7720,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z816,Z4995,Z816,Z816⟩,⟨Z1548,Z5739,Z1548,Z1548⟩,⟨Z2451,Z6851,Z2451,Z2451⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3291,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z894,Z5029,Z894,Z894⟩,⟨(R u91 Z1597 91),(R Z5775 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2497 57),Z6927,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R Z272 u38 38),Z3493,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5172,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z5996,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2779 u38 38),Z7340,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3750,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u72 Z1235 72),Z5385,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z7521,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4910,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1476,Z5585,Z1476,Z1476⟩,⟨Z2377,Z6728,Z2377,Z2377⟩,⟨Z3166,Z7834,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3312,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z930,Z5052,Z930,Z930⟩,⟨Z1636,Z5807,Z1636,Z1636⟩,⟨(R u98 Z2573 98),Z6958,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u72 (R u71 Z386 71) 72),Z3572,(R u72 (R u71 Z386 71) 72),(R u72 (R u71 Z386 71) 72)⟩,⟨(R u85 Z1122 85),Z5282,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6046,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨Z2803,Z7399,Z2803,Z2803⟩⟩,⟨⟨Z643,Z3816,Z643,Z643⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5406,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2239 44),Z6476,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2947 57),Z7638,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z761 71),Z4940,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1509,Z5636,Z1509,Z1509⟩,⟨Z2407,Z6785,Z2407,Z2407⟩,Z3196⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z980 91),Z5084,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1758 98),Z5849,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2646 u119 119),Z7004,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u65 Z443 65),Z3618,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z5333,Z1141,Z1141⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6081,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u55 Z2831 55),Z7436,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨(R u10 Z672 10),Z3868,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1379 91),Z5441,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),Z6532,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7681,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4959,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1533,Z5721,Z1533,Z1533⟩,⟨Z2439,Z6823,Z2439,Z2439⟩,(R u55 Z3225 55)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3445,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1026,Z5127,Z1026,Z1026⟩,⟨(R Z1815 u97 97),Z5956,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u55 (R u37 Z2703 37) 55),Z7298,(R u55 (R u37 Z2703 37) 55),(R u55 (R u37 Z2703 37) 55)⟩⟩,⟨⟨(R u91 Z541 91),Z3690,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1205,Z5365,Z1205,Z1205⟩,⟨(R u121 Z2106 121),Z6303,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,Z7478,Z2874,Z2874⟩⟩,⟨⟨(R u10 Z688 10),Z4175,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1396 27),Z5485,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),Z6612,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3112 57),Z7731,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u72 Z820 72),Z5004,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1552,Z5749,Z1552,Z1552⟩,⟨Z2455,Z6858,Z2455,Z2455⟩,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3299,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z904,Z5035,Z904,Z904⟩,⟨Z1614,(R Z5780 u36 36),Z1614,Z1614⟩,⟨(R u121 Z2523 121),Z6937,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),Z3538,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨Z1095,Z5181,Z1095,Z1095⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6000,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨Z2784,Z7350,Z2784,Z2784⟩⟩,⟨⟨(R Z612 u74 74),Z3756,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1240,Z5390,Z1240,Z1240⟩,⟨(R Z2217 u108 108),Z6390,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2934 121),Z7536,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z727,Z4914,Z727,Z727⟩,⟨(R u85 Z1487 85),Z5600,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2381,Z6767,Z2381,Z2381⟩,Z3173⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3316,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z934,Z5062,Z934,Z934⟩,⟨Z1653,Z5820,Z1653,Z1653⟩,⟨Z2585,Z6976,Z2585,Z2585⟩⟩,⟨⟨(R u72 Z390 72),Z3589,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u85 Z1126 85),Z5309,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1985 101),Z6055,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u55 Z2808 55),Z7405,(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨Z648,Z3823,Z648,Z648⟩,⟨(R u10 Z1321 10),Z5411,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6490,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2956 57),Z7654,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4944,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1513,Z5649,Z1513,Z1513⟩,⟨Z2421,Z6792,Z2421,Z2421⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3376,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,Z5089,Z995,Z995⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5853,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2652 52),Z7011,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u10 Z462 10),Z3644,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u55 Z1157 55),Z5343,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨Z2054,Z6234,Z2054,Z2054⟩,⟨(R u55 Z2862 55),Z7443,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨(R u10 Z676 10),Z3879,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1383 91),Z5455,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),Z6572,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7700,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4967,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1538,Z5729,Z1538,Z1538⟩,⟨Z2443,Z6830,Z2443,Z2443⟩,Z3241⟩⟩,⟨⟨⟨Z182,Z3462,Z182,Z182⟩,⟨(R Z1038 u116 116),Z5141,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1857 98),Z5968,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u101 Z2734 101),Z7306,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3696,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z5370,Z1212,Z1212⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6313,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨Z2879,Z7501,Z2879,Z2879⟩⟩,⟨⟨Z699,Z4343,Z699,Z699⟩,⟨(R u91 Z1422 91),Z5494,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z6628,Z2356,Z2356⟩,⟨(R u57 Z3124 57),Z7775,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z826,(R Z5014 u36 36),Z826,Z826⟩,⟨(R u27 Z1564 27),(R Z5761 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2469,Z6871,Z2469,Z2469⟩,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3278,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z866 65),(R Z5019 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R Z5767 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2481,Z6917,Z2481,Z2481⟩⟩,⟨⟨Z191,Z3471,Z191,Z191⟩,⟨(R u85 Z1072 85),(R Z5154 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1882 37),Z5982,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2760,Z7314,Z2760,Z2760⟩⟩,⟨⟨Z560,Z3739,Z560,Z560⟩,⟨(R Z1224 u8 8),(R Z5377 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u98 Z2148 98),Z6318,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R (R Z2906 u116 116) u119 119),Z7509,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z707,Z4659,Z707,Z707⟩,⟨(R u91 Z1427 91),Z5500,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,Z6717,Z2365,Z2365⟩,⟨(R u121 Z3142 121),Z7795,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3305,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,Z5040,Z910,Z910⟩,⟨Z1622,(R Z5788 u36 36),Z1622,Z1622⟩,⟨Z2541,Z6945,Z2541,Z2541⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3546,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1110,Z5191,Z1110,Z1110⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6020,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2793,Z7371,Z2793,Z2793⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3793,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u72 Z1246 72),Z5399,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u44 Z2226 44),Z6458,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2939 121),Z7554,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z751,Z4920,Z751,Z751⟩,⟨Z1502,(R Z5613 u36 36),Z1502,Z1502⟩,⟨Z2394,Z6774,Z2394,Z2394⟩,Z3180⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3339,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u27 Z947 27),Z5075,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5834,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2597 52),Z6984,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u72 Z396 72),Z3602,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u85 Z1131 85),Z5319,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6067,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u55 Z2819 55),Z7425,(R u55 Z2819 55),(R u55 Z2819 55)⟩⟩,⟨⟨Z663,Z3837,Z663,Z663⟩,⟨(R Z1354 u74 74),Z5416,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2285 37),Z6503,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z7662,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z781,Z4949,Z781,Z781⟩,⟨Z1518,(R Z5710 u36 36),Z1518,Z1518⟩,⟨Z2432,Z6800,Z2432,Z2432⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u52 Z1004 52),Z5111,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R Z1788 u36 36),Z5862,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 Z2662 52),Z7026,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u10 Z481 10),Z3661,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u71 Z1180 71),Z5349,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2064,Z6246,Z2064,Z2064⟩,⟨(R u55 Z2867 55),Z7460,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z681,Z3886,Z681,Z681⟩,⟨(R u91 Z1389 91),Z5463,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,Z6605,Z2329,Z2329⟩,⟨(R (R Z3099 u108 108) u116 116),Z7709,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u72 Z812 72),Z4984,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1545,Z5735,Z1545,Z1545⟩,⟨(R u44 Z2448 44),Z6838,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3283,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z887,Z5023,Z887,Z887⟩,⟨(R u91 Z1591 91),(R Z5771 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2485,Z6923,Z2485,Z2485⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3483,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1083 85),Z5165,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1889 101),Z5988,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2776 u38 38),Z7335,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u10 Z576 10),Z3746,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u72 Z1230 72),(R Z5381 u36 36),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2172 44),Z6340,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R (R Z2910 u116 116) u119 119),Z7516,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z717,Z4906,Z717,Z717⟩,⟨Z1447,Z5505,Z1447,Z1447⟩,⟨Z2374,Z6723,Z2374,Z2374⟩,⟨(R u121 Z3150 121),Z7809,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3309,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z922,Z5047,Z922,Z922⟩,⟨Z1628,Z5798,Z1628,Z1628⟩,⟨(R u52 Z2552 52),Z6953,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u72 (R u71 Z383 71) 72),Z3564,(R u72 (R u71 Z383 71) 72),(R u72 (R u71 Z383 71) 72)⟩,⟨Z1114,(R Z5273 u36 36),Z1114,Z1114⟩,⟨Z1958,Z6042,Z1958,Z1958⟩,⟨Z2800,Z7385,Z2800,Z2800⟩⟩,⟨⟨Z639,Z3811,Z639,Z639⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5403,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2233 44),Z6464,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2943 121),Z7634,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4937,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1506,Z5628,Z1506,Z1506⟩,⟨Z2403,Z6781,Z2403,Z2403⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z971 91),Z5080,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 Z1753 98),Z5843,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2642 u116 116) u119 119),Z6991,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3615,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1138,Z5323,Z1138,Z1138⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6071,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u55 Z2827 55),Z7431,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨(R Z669 u69 69),Z3854,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1358 u74 74),Z5435,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u37 Z2296 37),Z6522,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2981 121),Z7675,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z789,(R Z4956 u36 36),Z789,Z789⟩,⟨Z1529,(R Z5716 u36 36),Z1529,Z1529⟩,⟨(R u44 Z2436 44),Z6818,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3210⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3430,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u52 Z1009 52),Z5120,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1812 u97 97),Z5953,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7293,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩⟩,⟨⟨(R u10 Z485 10),Z3668,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1201,Z5359,Z1201,Z1201⟩,⟨(R u121 Z2096 121),Z6296,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u52 Z2871 52),Z7467,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z685,Z4095,Z685,Z685⟩,⟨(R u91 Z1393 91),Z5474,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z6609,Z2345,Z2345⟩,⟨(R (R Z3103 u108 108) u116 116),Z7722,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u72 Z817 72),Z4998,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1549,Z5743,Z1549,Z1549⟩,⟨(R u44 Z2452 44),Z6853,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3292,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z896,Z5032,Z896,Z896⟩,⟨(R u91 Z1598 91),(R Z5776 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2511,Z6932,Z2511,Z2511⟩⟩,⟨⟨(R u72 Z287 72),Z3495,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5173,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z5997,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2780,Z7342,Z2780,Z2780⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z3752,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1236,Z5386,Z1236,Z1236⟩,⟨Z2209,Z6366,Z2209,Z2209⟩,⟨(R u121 Z2931 121),Z7531,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z721,(R Z4911 u36 36),Z721,Z721⟩,⟨(R u85 Z1481 85),Z5587,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2378,Z6730,Z2378,Z2378⟩,⟨Z3167,Z7836,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3313,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z5053,Z931,Z931⟩,⟨Z1646,Z5811,Z1646,Z1646⟩,⟨Z2574,Z6971,Z2574,Z2574⟩⟩,⟨⟨(R u72 (R u71 Z387 71) 72),Z3574,(R u72 (R u71 Z387 71) 72),(R u72 (R u71 Z387 71) 72)⟩,⟨(R u85 Z1123 85),Z5285,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1969 37),Z6048,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2804,Z7400,Z2804,Z2804⟩⟩,⟨⟨Z644,Z3817,Z644,Z644⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5408,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2242 44),Z6481,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2950 57),Z7640,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u71 Z764 71),Z4941,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1510,Z5643,Z1510,Z1510⟩,⟨Z2409,Z6787,Z2409,Z2409⟩,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z982 91),Z5085,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5850,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u52 Z2648 52),Z7006,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u65 Z447 65),Z3619,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1147,Z5340,Z1147,Z1147⟩,⟨(R u72 Z2047 72),Z6084,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2859,Z7438,Z2859,Z2859⟩⟩,⟨⟨Z673,Z3873,Z673,Z673⟩,⟨(R u91 Z1380 91),Z5443,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z6569,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7686,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z800,Z4961,Z800,Z800⟩,⟨Z1534,Z5725,Z1534,Z1534⟩,⟨(R u44 Z2440 44),Z6824,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u55 Z3231 55)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3446,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1029,Z5131,Z1029,Z1029⟩,⟨(R Z1817 u97 97),Z5965,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u37 Z2708 37),Z7299,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3691,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,Z5366,Z1206,Z1206⟩,⟨(R u121 Z2109 121),Z6304,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2875,Z7480,Z2875,Z2875⟩⟩,⟨⟨(R u10 Z689 10),Z4255,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1399 27),Z5489,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),Z6618,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3117 57),Z7770,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u72 Z821 72),Z5005,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1558 27),Z5751,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2463,Z6860,Z2463,Z2463⟩,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3300,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z5036,Z905,Z905⟩,⟨Z1616,(R Z5783 u36 36),Z1616,Z1616⟩,⟨(R u121 Z2525 121),Z6938,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z3539,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1106,Z5183,Z1106,Z1106⟩,⟨(R u101 Z1933 101),Z6008,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2786,Z7362,Z2786,Z2786⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3757,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u72 Z1241 72),Z5392,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2219 u108 108),Z6392,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2935 121),Z7540,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z728,Z4915,Z728,Z728⟩,⟨(R u85 Z1493 85),Z5601,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2382,Z6768,Z2382,Z2382⟩,Z3174⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z5065,Z935,Z935⟩,⟨Z1654,Z5824,Z1654,Z1654⟩,⟨(R u98 Z2586 98),Z6977,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u72 Z392 72),Z3591,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u85 Z1127 85),Z5313,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1986 101),Z6056,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u55 Z2810 55),Z7406,(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨Z650,Z3824,Z650,Z650⟩,⟨(R u10 Z1324 10),Z5412,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2276,Z6492,Z2276,Z2276⟩,⟨(R u121 Z2973 121),Z7655,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z773,Z4945,Z773,Z773⟩,⟨Z1514,Z5655,Z1514,Z1514⟩,⟨Z2427,Z6794,Z2427,Z2427⟩,Z3202⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z996 52),Z5090,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5854,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u52 Z2654 52),Z7013,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R u10 Z472 10),Z3645,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R (R Z1169 u7 7) u21 21),Z5345,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u72 Z2055 72),Z6236,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u55 Z2863 55),Z7453,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨(R u10 Z677 10),Z3881,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1384 91),Z5457,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),Z6582,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7702,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z804,Z4972,Z804,Z804⟩,⟨Z1540,Z5730,Z1540,Z1540⟩,⟨Z2444,Z6831,Z2444,Z2444⟩,Z3247⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3463,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1039 u116 116),Z5143,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5970,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7308,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3699,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1216,Z5371,Z1216,Z1216⟩,⟨(R u10 Z2124 10),Z6314,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨Z2899,Z7503,Z2899,Z2899⟩⟩,⟨⟨Z700,Z4353,Z700,Z700⟩,⟨(R u91 Z1423 91),Z5495,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2358,Z6680,Z2358,Z2358⟩,⟨(R u121 Z3132 121),Z7782,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z830,(R Z5015 u36 36),Z830,Z830⟩,⟨(R u27 Z1565 27),(R Z5762 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2471,Z6873,Z2471,Z2471⟩,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3279,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5020 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1585 91),(R Z5768 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2482 u108 108),Z6918,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3472,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1073 85),(R Z5156 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1883 37),Z5984,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2766,Z7317,Z2766,Z2766⟩⟩,⟨⟨Z565,Z3742,Z565,Z565⟩,⟨(R Z1225 u8 8),(R Z5378 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u98 Z2160 98),Z6319,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R (R Z2907 u116 116) u119 119),Z7511,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z711,Z4719,Z711,Z711⟩,⟨(R u91 Z1428 91),Z5502,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,Z6719,Z2367,Z2367⟩,⟨(R u121 Z3143 121),Z7803,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3306,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z5041,Z913,Z913⟩,⟨Z1623,Z5789,Z1623,Z1623⟩,⟨(R u52 Z2542 52),Z6947,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R u72 (R u71 Z380 71) 72),Z3547,(R u72 (R u71 Z380 71) 72),(R u72 (R u71 Z380 71) 72)⟩,⟨Z1111,Z5201,Z1111,Z1111⟩,⟨(R u101 Z1939 101),Z6037,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2794,Z7372,Z2794,Z2794⟩⟩,⟨⟨Z618,Z3795,Z618,Z618⟩,⟨(R u72 Z1247 72),Z5400,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u44 Z2227 44),Z6459,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2940 121),Z7558,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4927 u36 36),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1503,(R Z5616 u36 36),Z1503,Z1503⟩,⟨Z2395,Z6776,Z2395,Z2395⟩,Z3181⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3341,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z964 91),Z5077,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5839,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u55 (R u52 Z2600 52) 55),Z6986,(R u55 (R u52 Z2600 52) 55),(R u55 (R u52 Z2600 52) 55)⟩⟩,⟨⟨(R u72 Z405 72),Z3603,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1132,Z5320,Z1132,Z1132⟩,⟨Z2011,Z6068,Z2011,Z2011⟩,⟨(R u55 Z2821 55),Z7426,(R u55 Z2821 55),(R u55 Z2821 55)⟩⟩,⟨⟨(R Z665 u69 69),Z3839,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1355,Z5417,Z1355,Z1355⟩,⟨(R u37 Z2290 37),Z6504,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),Z7664,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z783,Z4950,Z783,Z783⟩,⟨Z1519,(R Z5712 u36 36),Z1519,Z1519⟩,⟨Z2433,Z6801,Z2433,Z2433⟩,Z3207⟩⟩,⟨⟨⟨Z141,Z3417,Z141,Z141⟩,⟨(R u52 Z1005 52),Z5115,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1799,Z5863,Z1799,Z1799⟩,⟨(R u52 Z2665 52),Z7028,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u10 Z482 10),Z3663,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u71 Z1182 71),Z5350,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u57 Z2076 57),Z6262,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u55 Z2868 55),Z7462,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R u10 Z682 10),Z3891,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1390 91),(R Z5468 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,Z6606,Z2332,Z2332⟩,⟨(R Z3100 u116 116),Z7711,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z813,Z4987,Z813,Z813⟩,⟨Z1546,Z5736,Z1546,Z1546⟩,⟨Z2449,Z6848,Z2449,Z2449⟩,(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3284,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z888,Z5025,Z888,Z888⟩,⟨(R u91 Z1592 91),(R Z5773 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2486 u108 108),Z6924,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3489,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1086 85),Z5168,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u101 Z1891 101),Z5994,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2777 u38 38),Z7337,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3747,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u72 Z1233 72),Z5382,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2175 44),Z6354,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2911 u116 116),Z7517,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z718 u74 74),Z4907,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1469 u21 21),Z5535,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2375,Z6725,Z2375,Z2375⟩,⟨Z3155,Z7811,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z35,Z3310,Z35,Z35⟩,⟨Z925,Z5048,Z925,Z925⟩,⟨Z1629,Z5799,Z1629,Z1629⟩,⟨(R u52 Z2554 52),Z6954,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u72 (R u71 Z384 71) 72),Z3566,(R u72 (R u71 Z384 71) 72),(R u72 (R u71 Z384 71) 72)⟩,⟨Z1115,(R Z5276 u36 36),Z1115,Z1115⟩,⟨(R u37 Z1959 37),Z6043,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,Z7389,Z2801,Z2801⟩⟩,⟨⟨Z640,Z3813,Z640,Z640⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5404,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2235 44),Z6470,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2944 121),Z7635,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u71 Z759 71),Z4938,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1507,Z5631,Z1507,Z1507⟩,⟨Z2404,Z6782,Z2404,Z2404⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z5081,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1754 98),Z5847,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2644 u116 116),Z7001,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3616,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1139,Z5324,Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),Z6072,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u55 Z2829 55),Z7433,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨(R Z670 u69 69),Z3861,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1377 27),Z5436,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2299,Z6524,Z2299,Z2299⟩,⟨(R u121 Z2982 121),Z7677,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z796,Z4957,Z796,Z796⟩,⟨Z1530,Z5717,Z1530,Z1530⟩,⟨Z2437,Z6820,Z2437,Z2437⟩,Z3211⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3441,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1016,Z5123,Z1016,Z1016⟩,⟨(R Z1813 u97 97),Z5954,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7295,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3670,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1202,Z5361,Z1202,Z1202⟩,⟨(R u121 Z2100 121),Z6301,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u52 Z2872 52),Z7474,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z686,Z4105,Z686,Z686⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨Z2348,Z6610,Z2348,Z2348⟩,⟨(R u57 Z3106 57),Z7724,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u72 Z818 72),Z5001,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1550,Z5747,Z1550,Z1550⟩,⟨(R u44 Z2453 44),Z6855,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3294,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z898,Z5033,Z898,Z898⟩,⟨Z1606,(R Z5778 u36 36),Z1606,Z1606⟩,⟨(R u121 Z2516 121),Z6934,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3496,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5174,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1901 101),Z5998,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,Z7345,Z2781,Z2781⟩⟩,⟨⟨(R u44 Z583 44),Z3753,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u72 Z1237 72),Z5387,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2211,Z6370,Z2211,Z2211⟩,⟨(R u121 Z2932 121),Z7533,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4912,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u85 Z1482 85),Z5591,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2379,Z6764,Z2379,Z2379⟩,⟨Z3169,Z7847,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3314,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z932,Z5055,Z932,Z932⟩,⟨Z1647,Z5818,Z1647,Z1647⟩,⟨(R u98 Z2577 98),Z6973,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u72 (R u71 Z388 71) 72),Z3575,(R u72 (R u71 Z388 71) 72),(R u72 (R u71 Z388 71) 72)⟩,⟨(R u85 Z1124 85),Z5289,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6053,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨Z2805,Z7402,Z2805,Z2805⟩⟩,⟨⟨Z645,Z3818,Z645,Z645⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5409,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6482,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2951 57),Z7642,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4942 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1511,Z5647,Z1511,Z1511⟩,⟨Z2415,Z6788,Z2415,Z2415⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z5086,Z985,Z985⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5851,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u52 Z2649 52),Z7008,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3620,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,Z5341,Z1148,Z1148⟩,⟨(R u72 Z2052 72),Z6090,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u55 (R u52 Z2860 52) 55),Z7439,(R u55 (R u52 Z2860 52) 55),(R u55 (R u52 Z2860 52) 55)⟩⟩,⟨⟨Z674,Z3874,Z674,Z674⟩,⟨(R u91 Z1381 91),Z5447,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z6570,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7697,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4962,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1535,Z5727,Z1535,Z1535⟩,⟨(R u44 Z2441 44),Z6826,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3234⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3447,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1036,(R Z5138 u36 36),Z1036,Z1036⟩,⟨(R u98 Z1845 98),Z5966,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u55 (R u37 Z2714 37) 55),Z7301,(R u55 (R u37 Z2714 37) 55),(R u55 (R u37 Z2714 37) 55)⟩⟩,⟨⟨(R u91 Z546 91),Z3692,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1208,Z5367,Z1208,Z1208⟩,⟨(R Z2112 u97 97),Z6306,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z2877 52),Z7482,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u10 Z690 10),Z4297,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1400 27),Z5490,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),Z6620,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3118 57),Z7771,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z822,Z5008,Z822,Z822⟩,⟨(R u27 Z1559 27),(R Z5757 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,Z6862,Z2464,Z2464⟩,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3301,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,Z5037,Z906,Z906⟩,⟨Z1617,(R Z5784 u36 36),Z1617,Z1617⟩,⟨(R u121 Z2529 121),Z6940,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 (R u71 Z335 71) 72),Z3540,(R u72 (R u71 Z335 71) 72),(R u72 (R u71 Z335 71) 72)⟩,⟨Z1107,Z5184,Z1107,Z1107⟩,⟨(R u101 Z1934 101),Z6010,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2788,Z7364,Z2788,Z2788⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3763,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1242,Z5393,Z1242,Z1242⟩,⟨(R Z2220 u108 108),Z6398,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2936 121),Z7541,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z734,Z4916,Z734,Z734⟩,⟨Z1496,Z5604,Z1496,Z1496⟩,⟨Z2388,Z6770,Z2388,Z2388⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z5066,Z936,Z936⟩,⟨Z1656,Z5828,Z1656,Z1656⟩,⟨(R u98 Z2587 98),Z6979,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u72 Z393 72),Z3593,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u85 Z1128 85),Z5314,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z6057,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R u55 Z2811 55),Z7408,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨Z654,Z3830,Z654,Z654⟩,⟨Z1329,Z5413,Z1329,Z1329⟩,⟨(R u37 Z2278 37),Z6498,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),Z7657,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z777,Z4946,Z777,Z777⟩,⟨Z1515,Z5656,Z1515,Z1515⟩,⟨Z2429,Z6795,Z2429,Z2429⟩,Z3203⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z999 52),Z5091,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R u52 Z2656 52),Z7015,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u10 Z475 10),Z3647,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1175 85),Z5346,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u72 Z2056 72),Z6238,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u55 (R u52 Z2864 52) 55),Z7455,(R u55 (R u52 Z2864 52) 55),(R u55 (R u52 Z2864 52) 55)⟩⟩,⟨⟨(R u10 Z678 10),Z3882,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1385 91),Z5460,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),Z6584,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,Z7704,Z3052,Z3052⟩⟩,⟨⟨(R u72 Z805 72),(R Z4981 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1541,Z5731,Z1541,Z1541⟩,⟨Z2445,Z6833,Z2445,Z2445⟩,(R Z3258 u119 119)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3465,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1040 u116 116),Z5144,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1879 37),Z5972,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7309,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3727,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1219,Z5372,Z1219,Z1219⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6315,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2900,Z7504,Z2900,Z2900⟩⟩,⟨⟨Z701,Z4355,Z701,Z701⟩,⟨(R u91 Z1424 91),Z5496,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2359,Z6706,Z2359,Z2359⟩,⟨(R u121 Z3136 121),Z7784,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z852 u21 21),(R Z5016 u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1566 27),(R Z5763 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2475,Z6875,Z2475,Z2475⟩,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3281,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5021,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1586 91),(R Z5769 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2483 u108 108),Z6920,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3473,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1077 85),Z5159,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1885 37),Z5986,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z7332,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z567 10),Z3743,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1226 u8 8),(R Z5379 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6320,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R (R Z2908 u116 116) u119 119),Z7513,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨Z712,Z4904,Z712,Z712⟩,⟨(R u91 Z1429 91),Z5503,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,Z6720,Z2368,Z2368⟩,⟨(R u121 Z3144 121),Z7805,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3307,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z5042,Z920,Z920⟩,⟨Z1626,Z5793,Z1626,Z1626⟩,⟨(R u52 Z2545 52),Z6950,(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨(R u72 (R u71 Z381 71) 72),Z3550,(R u72 (R u71 Z381 71) 72),(R u72 (R u71 Z381 71) 72)⟩,⟨Z1112,Z5204,Z1112,Z1112⟩,⟨(R u101 Z1940 101),Z6038,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2796,Z7374,Z2796,Z2796⟩⟩,⟨⟨Z621,Z3799,Z621,Z621⟩,⟨Z1249,Z5401,Z1249,Z1249⟩,⟨(R u44 Z2229 44),Z6460,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2941 121),Z7560,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z754,Z4930,Z754,Z754⟩,⟨Z1504,Z5621,Z1504,Z1504⟩,⟨Z2398,Z6778,Z2398,Z2398⟩,Z3186⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨(R u91 Z967 91),(R Z5078 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5840,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2604 52),Z6987,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z406,Z3613,Z406,Z406⟩,⟨Z1134,Z5321,Z1134,Z1134⟩,⟨(R (R Z2032 u36 36) u38 38),Z6069,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u55 Z2824 55),Z7428,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z666 u69 69),Z3840,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1356 u74 74),Z5431,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2291 37),Z6514,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z7666,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z784,Z4953,Z784,Z784⟩,⟨Z1524,(R Z5713 u36 36),Z1524,Z1524⟩,⟨Z2434,Z6803,Z2434,Z2434⟩,Z3208⟩⟩,⟨⟨⟨Z149,Z3418,Z149,Z149⟩,⟨(R u52 Z1007 52),Z5116,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1800,Z5870,Z1800,Z1800⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7030,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩⟩,⟨⟨(R u10 Z483 10),Z3665,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5352,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2086,Z6264,Z2086,Z2086⟩,⟨(R u55 Z2869 55),Z7463,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u10 Z683 10),Z4063,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1391 91),(R Z5469 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,Z6607,Z2341,Z2341⟩,⟨(R Z3101 u108 108),Z7718,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u72 Z814 72),Z4988,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1547,Z5737,Z1547,Z1547⟩,⟨Z2450,Z6850,Z2450,Z2450⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3289,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z892,Z5026,Z892,Z892⟩,⟨(R u91 Z1596 91),(R Z5774 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2487 u108 108),Z6926,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3491,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5171,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z5995,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2778 u38 38),Z7338,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z579 10),Z3749,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1234,Z5383,Z1234,Z1234⟩,⟨(R u44 Z2179 44),Z6356,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2929 57),Z7519,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4908,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1475 85),Z5568,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2376,Z6726,Z2376,Z2376⟩,⟨Z3158,Z7816,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3311,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z5051,Z927,Z927⟩,⟨Z1631,Z5805,Z1631,Z1631⟩,⟨Z2559,Z6956,Z2559,Z2559⟩⟩,⟨⟨(R u72 (R u71 Z385 71) 72),Z3570,(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,⟨Z1121,Z5277,Z1121,Z1121⟩,⟨(R u37 Z1960 37),Z6044,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,Z7396,Z2802,Z2802⟩⟩,⟨⟨Z642,Z3814,Z642,Z642⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5405,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2236 44),Z6474,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2945 121),Z7637,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z760,Z4939,Z760,Z760⟩,⟨Z1508,Z5634,Z1508,Z1508⟩,⟨Z2406,Z6784,Z2406,Z2406⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z977 91),Z5083,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1755 98),Z5848,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2645 u116 116) u119 119),Z7003,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z3617,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1140,Z5326,Z1140,Z1140⟩,⟨(R (R Z2036 u8 8) u36 36),Z6077,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u55 Z2830 55),Z7435,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨Z671,Z3866,Z671,Z671⟩,⟨(R u91 Z1378 91),Z5438,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),Z6530,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2999,Z7679,Z2999,Z2999⟩⟩,⟨⟨(R Z798 u8 8),Z4958,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1532,Z5720,Z1532,Z1532⟩,⟨Z2438,Z6821,Z2438,Z2438⟩,(R u55 Z3219 55)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3443,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1018,Z5124,Z1018,Z1018⟩,⟨(R Z1814 u97 97),Z5955,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2700,Z7296,Z2700,Z2700⟩⟩,⟨⟨Z534,Z3689,Z534,Z534⟩,⟨Z1203,Z5364,Z1203,Z1203⟩,⟨(R u121 Z2102 121),Z6302,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2873,Z7476,Z2873,Z2873⟩⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,⟨(R u27 Z1395 27),Z5478,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z6611,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3111 57),Z7726,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z819,(R Z5002 u36 36),Z819,Z819⟩,⟨Z1551,Z5748,Z1551,Z1551⟩,⟨(R u44 Z2454 44),Z6857,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3296,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z901,Z5034,Z901,Z901⟩,⟨Z1608,(R Z5779 u36 36),Z1608,Z1608⟩,⟨(R u121 Z2519 121),Z6935,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u72 (R u71 Z331 71) 72),Z3527,(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5177,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z5999,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2783,Z7347,Z2783,Z2783⟩⟩,⟨⟨(R u44 Z585 44),Z3754,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1238,Z5388,Z1238,Z1238⟩,⟨Z2214,Z6372,Z2214,Z2214⟩,⟨(R u121 Z2933 121),Z7534,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,Z4913,Z724,Z724⟩,⟨Z1483,Z5596,Z1483,Z1483⟩,⟨Z2380,Z6765,Z2380,Z2380⟩,Z3172⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3315,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z933,Z5057,Z933,Z933⟩,⟨Z1648,Z5819,Z1648,Z1648⟩,⟨(R u98 Z2584 98),Z6974,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u72 (R u71 Z389 71) 72),Z3579,(R u72 (R u71 Z389 71) 72),(R u72 (R u71 Z389 71) 72)⟩,⟨(R u85 Z1125 85),Z5294,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6054,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u55 Z2807 55),Z7403,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z647,Z3820,Z647,Z647⟩,⟨Z1307,Z5410,Z1307,Z1307⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6483,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2953 57),Z7652,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u71 Z768 71),Z4943,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1512,Z5648,Z1512,Z1512⟩,⟨Z2418,Z6790,Z2418,Z2418⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5087,Z989,Z989⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5852,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u52 Z2651 52),Z7010,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z455 u74 74),Z3642,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u55 Z1155 55),(R Z5342 u36 36),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u72 Z2053 72),Z6092,(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨(R u55 Z2861 55),Z7441,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z675,Z3875,Z675,Z675⟩,⟨(R u91 Z1382 91),Z5452,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z6571,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7699,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4963,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1536,Z5728,Z1536,Z1536⟩,⟨(R u44 Z2442 44),Z6828,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3240⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3449,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1037 u116 116),Z5139,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1848 98),Z5967,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2732 101),Z7304,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3694,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1210,Z5369,Z1210,Z1210⟩,⟨Z2117,Z6308,Z2117,Z2117⟩,⟨(R u52 Z2878 52),Z7487,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z691,Z4299,Z691,Z691⟩,⟨(R u91 Z1421 91),Z5491,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),Z6626,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3123 57),Z7773,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u72 Z823 72),(R Z5013 u36 36),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1560 27),(R Z5760 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,Z6869,Z2465,Z2465⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3303,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5038,Z908,Z908⟩,⟨Z1620,(R Z5785 u36 36),Z1620,Z1620⟩,⟨(R u121 Z2532 121),Z6941,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 (R u71 Z336 71) 72),Z3543,(R u72 (R u71 Z336 71) 72),(R u72 (R u71 Z336 71) 72)⟩,⟨Z1108,Z5187,Z1108,Z1108⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6012,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2790,Z7365,Z2790,Z2790⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3767,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u72 Z1243 72),Z5394,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2221 u108 108),Z6450,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2937 121),Z7543,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z749 u7 7),Z4917,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1500,Z5606,Z1500,Z1500⟩,⟨Z2389,Z6771,Z2389,Z2389⟩,Z3176⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3326,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u27 Z938 27),Z5072,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1657,Z5829,Z1657,Z1657⟩,⟨(R Z2589 u116 116),Z6981,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u72 Z394 72),Z3595,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u85 Z1129 85),Z5316,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1995 101),Z6058,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u55 Z2815 55),Z7410,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨Z656,Z3833,Z656,Z656⟩,⟨Z1344,Z5414,Z1344,Z1344⟩,⟨(R u37 Z2281 37),Z6501,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2975 121),Z7659,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z778,Z4947,Z778,Z778⟩,⟨Z1516,Z5661,Z1516,Z1516⟩,⟨Z2430,Z6797,Z2430,Z2430⟩,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3412,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z5098,Z1001,Z1001⟩,⟨(R Z1786 u36 36),Z5860,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u52 Z2658 52),Z7022,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u10 Z478 10),Z3649,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1176 85),Z5347,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u72 Z2057 72),Z6240,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u55 (R u52 Z2865 52) 55),Z7456,(R u55 (R u52 Z2865 52) 55),(R u55 (R u52 Z2865 52) 55)⟩⟩,⟨⟨Z679,Z3883,Z679,Z679⟩,⟨(R u91 Z1387 91),Z5461,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),Z6590,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u52 (R u44 Z3066 44) 52),Z7706,(R u52 (R u44 Z3066 44) 52),(R u52 (R u44 Z3066 44) 52)⟩⟩,⟨⟨(R u72 Z808 72),Z4982,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1542,Z5733,Z1542,Z1542⟩,⟨(R u44 Z2446 44),Z6834,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3259 u119 119)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3469,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1041 u116 116),(R Z5152 u36 36),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1880 37),Z5974,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7311,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3729,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1222 u8 8),(R Z5375 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6316,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨Z2901,Z7506,Z2901,Z2901⟩⟩,⟨⟨Z705,Z4499,Z705,Z705⟩,⟨(R u91 Z1425 91),Z5498,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2361,Z6715,Z2361,Z2361⟩,⟨(R u121 Z3137 121),Z7788,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z5017 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),(R Z5764 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2476,Z6877,Z2476,Z2476⟩,Z3276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37770 ok37770)
