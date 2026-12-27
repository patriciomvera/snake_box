import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s12709 : Store4 := (node (node (node (node (node (lf 57349) (lf 1098981675319574692) (lf 68726792364093) (lf 9127690248)) (node (lf 927828394321764486) (lf 12027664488512300269574) (lf 3342663) (lf 12617515068)) (node (lf 33537319477261) (lf 6241869851) (lf 878300894926897196) (lf 33537319477261)) (node (lf 8412526037914533249156) (lf 66527500755045) (lf 864790094165835828) (lf 8412526037914533249156))) (node (node (lf 1089541) (lf 16711622809) (lf 70926889590849) (lf 84671925010446)) (node (lf 221203) (lf 1794253) (lf 3408231) (lf 14899216478)) (node (lf 1302559) (lf 139103322218653) (lf 878307492936286266) (lf 1302559)) (node (lf 11342749833) (lf 2056437) (lf 8412724190796216795166) (lf 11342749833))) (node (node (lf 10134560903) (lf 68723839311901) (lf 3326221) (lf 108861986488346)) (node (lf 1253401) (lf 13893165199) (lf 116557896908867) (lf 1253401)) (node (lf 8191210140627843104910) (lf 8657838175) (lf 136352865214584) (lf 8191210140627843104910)) (node (lf 11611185293) (lf 16712114389) (lf 9298167925027583557696) (lf 11611185293))) (node (node (lf 7379454317793767399556) (lf 4228341791) (lf 3195173) (lf 8191345248612301635616)) (node (lf 981871590655615122) (lf 16376365269) (lf 963877533110681628) (lf 981871590655615122)) (node (lf 1335331) (lf 15101313184) (lf 1135043458626453624) (lf 1335331)) (node (lf 483379) (lf 8121032761) (lf 2023532) (lf 483379)))) (node (node (node (lf 286739) (lf 1515687) (lf 139105000128700) (lf 639588119879991308)) (node (lf 79724190736521) (lf 8486466157489704943750) (lf 3244369) (lf 13288439878)) (node (lf 6241624093) (lf 14832853147) (lf 1116999921515298860) (lf 6241624093)) (node (lf 15503532199) (lf 1621361843598295080) (lf 125357748519012) (lf 15503532199))) (node (node (lf 106501) (lf 12685107355) (lf 3227907) (lf 8191093037137563779086)) (node (lf 5704687645) (lf 119860593524930) (lf 3285391) (lf 999920069864292432)) (node (lf 34636831121423) (lf 9298154428528259072156) (lf 1135014320964337722) (lf 34636831121423)) (node (lf 1523884) (lf 2056419) (lf 8412526040109193527340) (lf 1523884))) (node (node (lf 13355835527) (lf 106115557187741) (lf 3326223) (lf 10335617050)) (node (lf 204809) (lf 184724396580942) (lf 138551552508028) (lf 204809)) (node (lf 35736342749209) (lf 6510321745) (lf 1135023667417153620) (lf 35736342749209)) (node (lf 12684992653) (lf 16980549813) (lf 16577036300) (lf 12684992653))) (node (node (lf 1155085) (lf 17114325179) (lf 3440943) (lf 120957285662756)) (node (lf 1286173) (lf 1108007568553951430) (lf 1144021518205829148) (lf 1286173)) (node (lf 1351717) (lf 1876069) (lf 954846693550620696) (lf 1351717)) (node (lf 1532083) (lf 16712122552) (lf 6936615357632695353352) (lf 1532083)))) (node (node (node (lf 1335429) (lf 9076653869361316282518) (lf 17114587327) (lf 103363488743436)) (node (lf 9731956873) (lf 1646728) (lf 3227993) (lf 852048)) (node (lf 103914386186381) (lf 12839366271999406669852) (lf 138551552344110) (lf 103914386186381)) (node (lf 57727112241161) (lf 1639370194860933164) (lf 1117009265485086804) (lf 57727112241161))) (node (node (lf 11074084997) (lf 35738222026781) (lf 3227913) (lf 122055320911886)) (node (lf 10182981059645284696068) (lf 5436465223) (lf 3252619) (lf 10182981059645284696068)) (node (lf 88521357615247) (lf 123710025162911) (lf 963877535526600768) (lf 88521357615247)) (node (lf 33538124849165) (lf 8389599349) (lf 8265006130714777223212) (lf 33538124849165))) (node (node (lf 1188963496369373188) (lf 139100906021021) (lf 3162395) (lf 103364830920736)) (node (lf 87971199107208) (lf 184724396580942) (lf 1116999920173121560) (lf 87971199107208)) (node (lf 123708011454623) (lf 70925010313249) (lf 1117015865977405536) (lf 123708011454623)) (node (lf 1417385) (lf 991351) (lf 16577151002) (lf 1417385))) (node (node (lf 774704907479523460) (lf 12953575613) (lf 3522875) (lf 11006902308)) (node (lf 1946378253) (lf 6510272597) (lf 1116999920575774750) (lf 1946378253)) (node (lf 55528894341157) (lf 15369781412) (lf 1026906486611935260) (lf 55528894341157)) (node (lf 3825639461) (lf 16980598971) (lf 87970057289736) (lf 3825639461)))) (node (node (node (lf 1597575) (lf 12416622745) (lf 70927023808609) (lf 122055186694156)) (node (lf 10805715085) (lf 876635) (lf 3162463) (lf 14764802140)) (node (lf 121506840682637) (lf 123709890977949) (lf 1026927929504596020) (lf 121506840682637)) (node (lf 10920724715757726105608) (lf 2089191) (lf 8265096191712208519192) (lf 10920724715757726105608))) (node (node (lf 4764803079) (lf 68723570860061) (lf 3195149) (lf 8191246159524894654478)) (node (lf 5838725143) (lf 5302181903) (lf 3416479) (lf 5838725143)) (node (lf 105014166282383) (lf 1843297) (lf 1116999922857476160) (lf 105014166282383)) (node (lf 1417381) (lf 8389566517) (lf 9298185928430976794668) (lf 1417381))) (node (node (lf 110511187435657) (lf 139100905906333) (lf 3490079) (lf 122056528871456)) (node (lf 85232590957988797898440714) (lf 134155184283858) (lf 878300893853155356) (lf 85232590957988797898440714)) (node (lf 8265006124671624773784) (lf 70925010214945) (lf 1144039662764933220) (lf 8265006124671624773784)) (node (lf 1384593) (lf 2089207) (lf 2023528) (lf 1384593))) (node (node (lf 918828892453707908) (lf 1630403) (lf 3350935) (lf 120958896275516)) (node (lf 51131384569883) (lf 8120967253) (lf 1026927928699289640) (lf 51131384569883)) (node (lf 99517413531813) (lf 57731273252903) (lf 954857688666898476) (lf 99517413531813)) (node (lf 846777897163571364) (lf 70926889607277) (lf 9127460872) (lf 846777897163571364))))) (node (node (node (node (lf 155653) (lf 93696104730989123072213014) (lf 139105067049149) (lf 9127854088)) (node (lf 113259362508934) (lf 12027736546106338197510) (lf 3195211) (lf 120959567364166)) (node (lf 51131384602653) (lf 6376087579) (lf 878307491996762156) (lf 51131384602653)) (node (lf 8412526040113556504708) (lf 66527500754985) (lf 109963243552820) (lf 8412526040113556504708))) (node (node (lf 872488965) (lf 1531963) (lf 70926889394241) (lf 693632415188598798)) (node (lf 3557007385) (lf 1695939) (lf 3309929) (lf 884840)) (node (lf 18144022454287) (lf 139103053717661) (lf 954870335869190202) (lf 18144022454287)) (node (lf 101716168319113) (lf 2007267) (lf 6862999537914772619308) (lf 101716168319113))) (node (node (lf 11208302727) (lf 68723570810925) (lf 3162383) (lf 10335420442)) (node (lf 2214797321) (lf 1827023) (lf 123154966773771) (lf 2214797321)) (node (lf 1318945) (lf 6510338081) (lf 138551888470140) (lf 1318945)) (node (lf 12684992653) (lf 16712114357) (lf 1026937276695609428) (lf 12684992653))) (node (node (lf 106507) (lf 4228243487) (lf 3227941) (lf 103365099356196)) (node (lf 981886983952629915) (lf 1761367) (lf 1008913529384468508) (lf 981886983952629915)) (node (lf 11208532131) (lf 15101296800) (lf 1144050657881211000) (lf 11208532131)) (node (lf 417827) (lf 16712122612) (lf 76974940848136) (lf 417827)))) (node (node (node (lf 77978150488493595035746308) (lf 1515671) (lf 139104999932092) (lf 84671790792716)) (node (lf 88520417992845) (lf 1646790) (lf 3260753) (lf 13288603718)) (node (lf 88521223397517) (lf 14967070875) (lf 1135014320024813612) (lf 88521223397517)) (node (lf 15503515811) (lf 7315742819) (lf 126457260146790) (lf 15503515811))) (node (node (lf 2483134469) (lf 9224227824150620029082) (lf 3318163) (lf 103363622961166)) (node (lf 10182836931263069306884) (lf 14832738445) (lf 3482023) (lf 120954869743696)) (node (lf 52229017165839) (lf 105784551419033653416149022) (lf 1144021520219095098) (lf 52229017165839)) (node (lf 12483657890) (lf 2056403) (lf 9297969755648862617644) (lf 12483657890))) (node (node (lf 13356032135) (lf 103916399665309) (lf 3195157) (lf 10335649818)) (node (lf 2214797321) (lf 184724396580942) (lf 878287699444989976) (lf 2214797321)) (node (lf 53328528777241) (lf 8657838173) (lf 1144030866671910996) (lf 53328528777241)) (node (lf 103915460010125) (lf 16443547829) (lf 9530433550) (lf 103915460010125))) (node (node (lf 1206980094170578948) (lf 17114325151) (lf 3506479) (lf 122056797306916)) (node (lf 2214830107) (lf 1108003719927611542) (lf 878300893987373086) (lf 2214830107)) (node (lf 29140078370853) (lf 59930430971941) (lf 756690508969213980) (lf 29140078370853)) (node (lf 1466531) (lf 8389615723) (lf 78074452492296) (lf 1466531)))) (node (node (node (lf 1597573) (lf 4362543157) (lf 1148555360443547838) (lf 108861046964236)) (node (lf 10805715087) (lf 745551) (lf 3195229) (lf 884816)) (node (lf 121506572230797) (lf 12839492374438441861148) (lf 878304193998700596) (lf 121506572230797)) (node (lf 57728185999397) (lf 1639378441399517228) (lf 1135023663994601556) (lf 57728185999397))) (node (node (lf 11074117765) (lf 68723839311931) (lf 3260681) (lf 9530310670)) (node (lf 10182981059645553131524) (lf 6376005711) (lf 3449251) (lf 10182981059645553131524)) (node (lf 122606352326811) (lf 140202833862815) (lf 1008913531800387648) (lf 122606352326811)) (node (lf 59927477723173) (lf 8121131061) (lf 9298023798844391161900) (lf 59927477723173))) (node (node (lf 1188972292462395396) (lf 103915996946589) (lf 3195163) (lf 108862389141536)) (node (lf 101165808427144) (lf 22549364817) (lf 1135014318682636312) (lf 101165808427144)) (node (lf 123705863905425) (lf 8657838161) (lf 1135030264486920288) (lf 123705863905425)) (node (lf 1581229) (lf 974951) (lf 11006271524) (lf 1581229))) (node (node (lf 918820095555379332) (lf 12953575585) (lf 3178813) (lf 999889284478255140)) (node (lf 4093878299) (lf 8120885333) (lf 1135014319085289502) (lf 4093878299)) (node (lf 88255274378863047984037892) (lf 134155788370084) (lf 109962438246440) (lf 88255274378863047984037892)) (node (lf 4094074917) (lf 17114816699) (lf 90169080578056) (lf 4094074917)))) (node (node (node (lf 1335443) (lf 16711622837) (lf 70927023808577) (lf 9396092940)) (node (lf 10805715081) (lf 12175328519692063621130) (lf 3318163) (lf 14764834908)) (node (lf 121508719763613) (lf 139103053766813) (lf 1116999922052169780) (lf 121508719763613)) (node (lf 10920940896786378440740) (lf 1892559) (lf 8412670144302153367576) (lf 10920940896786378440740))) (node (node (lf 1543626759) (lf 35738221977645) (lf 3244301) (lf 87971265249306)) (node (lf 14429659287) (lf 6375989263) (lf 107212853870620) (lf 14429659287)) (node (lf 122606352326799) (lf 6510338141) (lf 1135014321366990912) (lf 122606352326799)) (node (lf 1548461) (lf 7852564533) (lf 8265006135112823734324) (lf 1548461))) (node (node (lf 6198790635083801870468) (lf 9298023808194401697964) (lf 3178785) (lf 10738270240)) (node (lf 85232590957989897410068490) (lf 14765695186) (lf 878304192388087836) (lf 85232590957989897410068490)) (node (lf 8265006124671624773776) (lf 123710025212065) (lf 1117019164512288870) (lf 8265006124671624773776)) (node (lf 1581201) (lf 2023655) (lf 884787) (lf 1581201))) (node (node (lf 9961593097067773902854) (lf 1728707) (lf 3547567) (lf 122058407919676)) (node (lf 2214830093) (lf 8120868889) (lf 1116999921246863400) (lf 2214830093)) (node (lf 125905692598437) (lf 13208400238713586335782) (lf 1008900884195442732) (lf 125905692598437)) (node (lf 9002857885867424759972) (lf 70926889492573) (lf 120955406614536) (lf 9002857885867424759972))))) (node (node (node (node (lf 155655) (lf 1515699) (lf 139104664395965) (lf 74775381508104)) (node (lf 113260302041231) (lf 7896134315035445444742) (lf 3178833) (lf 122059079008326)) (node (lf 4093878285) (lf 14967087323) (lf 109964250415148) (lf 4093878285)) (node (lf 3154452519) (lf 66527500738601) (lf 1026919680751468596) (lf 3154452519))) (node (node (lf 73733) (lf 11585104751533025091634) (lf 70926620958785) (lf 87970459942926)) (node (lf 5704491033) (lf 1794255) (lf 3195245) (lf 1048680)) (node (lf 52229017165851) (lf 9298167940976811344076) (lf 1008913531397734458) (lf 52229017165851)) (node (lf 12416524425) (lf 2007251) (lf 7084360466799689891884) (lf 12416524425))) (node (node (lf 13355786375) (lf 95509714830349899919687708) (lf 3244303) (lf 120956614574106)) (node (lf 3825475609) (lf 14966972559) (lf 123154966773827) (lf 3825475609)) (node (lf 18144022470681) (lf 70925010329681) (lf 1008922877850550356) (lf 18144022470681)) (node (lf 12684992677) (lf 16980549861) (lf 8412724220483030745172) (lf 12684992677))) (node (node (lf 122891) (lf 12953575611) (lf 3309861) (lf 108862657576996)) (node (lf 981886983818403986) (lf 6376054855) (lf 1116999920441557020) (lf 981886983818403986)) (node (lf 1351843) (lf 6913040483) (lf 1144052856904466556) (lf 1351843)) (node (lf 417811) (lf 136905708437688) (lf 630578721601978376) (lf 417811)))) (node (node (node (lf 1106053) (lf 2023609) (lf 139104597278908) (lf 87970325725196)) (node (lf 9731956877) (lf 13490503816) (lf 3293521) (lf 14764703824)) (node (lf 103914654638235) (lf 1810525) (lf 107215269134382) (lf 103914654638235)) (node (lf 1035920284480454790) (lf 68726792478765) (lf 136352864796792) (lf 1035920284480454790))) (node (node (lf 303109) (lf 1548349) (lf 3178761) (lf 9530114062)) (node (lf 10182981046451145162756) (lf 14765629580) (lf 3391859) (lf 122054381387856)) (node (lf 52228882915343) (lf 105785658228184424664121374) (lf 109964250579008) (lf 52228882915343)) (node (lf 1523874) (lf 2056371) (lf 7084387488397454164012) (lf 1523874))) (node (node (lf 1122313) (lf 139100906021045) (lf 3227925) (lf 10335813658)) (node (lf 88520954929289) (lf 22549241934) (lf 878307490654584856) (lf 88520954929289)) (node (lf 10625756950164884652056) (lf 6510321697) (lf 1008923977362178134) (lf 10625756950164884652056)) (node (lf 166030416928806) (lf 16443416757) (lf 10335182874) (lf 166030416928806))) (node (node (lf 1206988890263601156) (lf 35738222010401) (lf 3473717) (lf 11006705700)) (node (lf 18143888236557) (lf 1108007568553853078) (lf 878307491057238046) (lf 18143888236557)) (node (lf 55528357437477) (lf 13134604255219359170596) (lf 774704907478728732) (lf 55528357437477)) (node (lf 1482805) (lf 8389615675) (lf 639585921125171208) (lf 1482805)))) (node (node (node (lf 1204359) (lf 8120639541) (lf 70927023841401) (lf 9395896332)) (node (lf 88520417976457) (lf 876623) (lf 3277149) (lf 1048656)) (node (lf 121508719730843) (lf 12839492372788973043740) (lf 878307492533633076) (lf 121508719730843)) (node (lf 57727112224777) (lf 13429788191944845590572) (lf 1026943870007279712) (lf 57727112224777))) (node (node (lf 1105927) (lf 68723570860085) (lf 3326217) (lf 9530343438)) (node (lf 10182981059645553180676) (lf 5436465167) (lf 3187075) (lf 10182981059645553180676)) (node (lf 88521357582479) (lf 140202699579551) (lf 1026927930309902400) (lf 88521357582479)) (node (lf 59926403915789) (lf 8389566565) (lf 1026930677746794540) (lf 59926403915789))) (node (node (lf 9740061028098481635332) (lf 139100905971885) (lf 3244315) (lf 10738073632)) (node (lf 32437673631771) (lf 6241820755) (lf 1144021517937393688) (lf 32437673631771)) (node (lf 7084274890716363292816) (lf 6510223393) (lf 1144037463741677664) (lf 7084274890716363292816)) (node (lf 1417361) (lf 974935) (lf 12013830180) (lf 1417361))) (node (node (lf 918828891648401540) (lf 12953559201) (lf 3195197) (lf 108864268189756)) (node (lf 6241361947) (lf 5839167513) (lf 878307491728326696) (lf 6241361947)) (node (lf 88255274414891845003001860) (lf 16376438948) (lf 810742500590780460) (lf 88255274414891845003001860)) (node (lf 93091568025198314593337380) (lf 16846119099) (lf 103363220307976) (lf 93091568025198314593337380)))) (node (node (node (lf 1597587) (lf 12416524441) (lf 70927023611969) (lf 9396125708)) (node (lf 720655664502898824) (lf 1695949) (lf 3514795) (lf 14899019870)) (node (lf 121508719730829) (lf 139103322218709) (lf 1135014320561684532) (lf 121508719730829)) (node (lf 11342766245) (lf 17047535822) (lf 8412490002516081475612) (lf 11342766245))) (node (node (lf 4764852231) (lf 68723839311925) (lf 3260685) (lf 90170288537626)) (node (lf 14429708439) (lf 14966972615) (lf 107215269789760) (lf 14429708439)) (node (lf 122608365609119) (lf 53332690051153) (lf 1144021520621748288) (lf 122608365609119)) (node (lf 1417357) (lf 16980582645) (lf 1026930678283665460) (lf 1417357))) (node (node (lf 7379454313395251101828) (lf 9298023808194401697948) (lf 3277089) (lf 10738303008)) (node (lf 120409073885339) (lf 16376307922) (lf 878307490923020316) (lf 120409073885339)) (node (lf 8265006124671624741008) (lf 15101313244) (lf 1135033563021803622) (lf 8265006124671624741008)) (node (lf 105564660367504) (lf 2023639) (lf 1466476) (lf 105564660367504))) (node (node (lf 9961593105863866925062) (lf 1859779) (lf 3162439) (lf 12617318460)) (node (lf 4093911069) (lf 1549304248956272664) (lf 1135014319756378152) (lf 4093911069)) (node (lf 6641602578041397330052) (lf 15503777959) (lf 1026915282704957484) (lf 6641602578041397330052)) (node (lf 1098981675520925874) (lf 70926889492541) (lf 122054918258696) (lf 1098981675520925874))))) (node (node (node (node (lf 286727) (lf 1564857) (lf 139105000128732) (lf 78074720927756)) (node (lf 113260302033030) (lf 8486430125394151096454) (lf 3211601) (lf 13288407110)) (node (lf 6241361933) (lf 16846135515) (lf 1026927928967725100) (lf 6241361933)) (node (lf 6912598055) (lf 1621353597059760168) (lf 123158725263456) (lf 6912598055))) (node (node (lf 2483101701) (lf 12819341499) (lf 3162371) (lf 90169483231246)) (node (lf 5704687641) (lf 1794243) (lf 3309933) (lf 1048684)) (node (lf 18144022421519) (lf 8265136760400524181660) (lf 1116999922454822970) (lf 18144022421519)) (node (lf 1409186) (lf 2056439) (lf 8264952087519248678956) (lf 1409186))) (node (node (lf 11208351879) (lf 95509714816837451367415836) (lf 3260687) (lf 122056126218266)) (node (lf 270361) (lf 1695887) (lf 136352529252472) (lf 270361)) (node (lf 53328528793629) (lf 53332689952801) (lf 1117009268907638868) (lf 53328528793629)) (node (lf 11611185293) (lf 16980549845) (lf 9395658764) (lf 11611185293))) (node (node (lf 221195) (lf 12819325087) (lf 3457321) (lf 11006509092)) (node (lf 981886983952621714) (lf 52232641470535) (lf 1135014318951071772) (lf 981886983952621714)) (node (lf 1368227) (lf 15504007331) (lf 702645114417414168) (lf 1368227)) (node (lf 1482931) (lf 136905708437688) (lf 6051171642093026263048) (lf 1482931)))) (node (node (node (lf 1204357) (lf 1564823) (lf 2089087) (lf 90169349013516)) (node (lf 88520417992841) (lf 13490503816) (lf 3342673) (lf 14898937936)) (node (lf 121506840682651) (lf 12839492374438441861204) (lf 136352529055790) (lf 121506840682651)) (node (lf 1384489) (lf 68726792429613) (lf 1026937272937513044) (lf 1384489))) (node (node (lf 9463472261) (lf 35738222026805) (lf 3211529) (lf 120955809267726)) (node (lf 10182981059645553180690) (lf 1695823) (lf 3539315) (lf 999920072146010204)) (node (lf 86441664369572614550798358) (lf 140202833862871) (lf 954870336271843392) (lf 86441664369572614550798358)) (node (lf 1417261) (lf 9224480056518695862450) (lf 9297996777246626889772) (lf 1417261))) (node (node (lf 9740061028098481635332) (lf 139100906021037) (lf 3326229) (lf 90170691190816)) (node (lf 101715631349897) (lf 184724396580942) (lf 1008913529116033048) (lf 101715631349897)) (node (lf 10625756967207516209176) (lf 53332555735073) (lf 1117010368419266646) (lf 10625756967207516209176)) (node (lf 11611218065) (lf 9298276040562678857908) (lf 10335739930) (lf 11611218065))) (node (node (lf 9887652997285959254020) (lf 70922862567457) (lf 3424567) (lf 11006738468)) (node (lf 51129505521691) (lf 9076798001593970114710) (lf 954870333990141982) (lf 51129505521691)) (node (lf 55528894308389) (lf 16376439010) (lf 109961632940060) (lf 55528894308389)) (node (lf 4094107701) (lf 17114833147) (lf 84671522357256) (lf 4094107701)))) (node (node (node (lf 1335431) (lf 12416622761) (lf 70927023841345) (lf 120955675049996)) (node (lf 9731940489) (lf 647179) (lf 3342685) (lf 122060555403356)) (node (lf 103914654638221) (lf 12839492374438441811996) (lf 1008913530995081268) (lf 103914654638221)) (node (lf 57728185999369) (lf 1639378441399468076) (lf 1135032460087623780) (lf 57728185999369))) (node (node (lf 1006706695) (lf 68723570860077) (lf 3178765) (lf 9530507278)) (node (lf 2080579607) (lf 6375989319) (lf 3219847) (lf 2080579607)) (node (lf 122606352326807) (lf 9371954918371161129118) (lf 1035935129564659776) (lf 122606352326807)) (node (lf 59927477723149) (lf 8389566549) (lf 9298167914032467279916) (lf 59927477723149))) (node (node (lf 1188972293469052932) (lf 139100905971869) (lf 3277083) (lf 120957017227296)) (node (lf 85232590831888008332066826) (lf 761941) (lf 878288799225069596) (lf 85232590831888008332066826)) (node (lf 8264866511433774596240) (lf 8657838113) (lf 1117018065000661092) (lf 8264866511433774596240)) (node (lf 1581225) (lf 2040055) (lf 16577232932) (lf 1581225))) (node (node (lf 918828892453732493) (lf 581699) (lf 3309885) (lf 12617121852)) (node (lf 33537051025421) (lf 6510272537) (lf 1008913530189774888) (lf 33537051025421)) (node (lf 88255274414894044026257412) (lf 1892455) (lf 109962706681900) (lf 88255274414894044026257412)) (node (lf 103916265447589) (lf 2072701) (lf 108860778528776) (lf 103916265447589)))) (node (node (node (lf 1597603) (lf 16711622825) (lf 70926889590881) (lf 9396289548)) (node (lf 1204243) (lf 1679555) (lf 3457381) (lf 14899052638)) (node (lf 990895282853224602) (lf 123709890928797) (lf 1144021519816441908) (lf 990895282853224602)) (node (lf 11342766217) (lf 111830139851395718072385586) (lf 900825489059872796) (lf 11342766217))) (node (node (lf 9597689991) (lf 68723839311917) (lf 3293453) (lf 103364428267546)) (node (lf 7895918115861830975622) (lf 1695943) (lf 13423370384) (lf 7895918115861830975622)) (node (lf 8191075032088930599054) (lf 6510338129) (lf 125357748936804) (lf 8191075032088930599054)) (node (lf 12684992677) (lf 16712114405) (lf 9298167918430513791028) (lf 12684992677))) (node (node (lf 7379454317793767399558) (lf 9298023808193998979228) (lf 3326241) (lf 10738466848)) (node (lf 120409073901723) (lf 134155184283858) (lf 954870333855924252) (lf 120409073901723)) (node (lf 8265006124671490523280) (lf 123709958095008) (lf 1144040762276560998) (lf 8265006124671490523280)) (node (lf 434227) (lf 8658034793) (lf 974956) (lf 434227))) (node (node (lf 86871083442310) (lf 1630279) (lf 3227975) (lf 12617351228)) (node (lf 6241394717) (lf 6376104027) (lf 1144021519011135528) (lf 6241394717)) (node (lf 8412490009117514285188) (lf 1108012517094375590) (lf 1135001673762045996) (lf 8412490009117514285188)) (node (lf 1098979476296319140) (lf 70926889361469) (lf 9127657480) (lf 1098979476296319140))))))
set_option maxRecDepth 524288 in
private def p12709 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d5424382ca8eab00e421b843b08fa10c403582f700a11126224848e8ea70d3c1654751804e1afc1bd84a7886a123a23fc47f09110e461c884a700d91d3e011837b094601b23a6c30105351d2e09d84ae8e93025c38d4747811a06f40418745802e069a3a1c03d057201ea3a0c4490e651cee017873a8e7f0b0c1544497805e125a39cc0ad000a0142397c0a10e711116258872f088910ce2218375024212c2217c43302990a4e01280370df210bc216845308860a4a178c2f100d51cf60de80788e77025c24bc1bd00e90bb605e82ec88e3113c24b439f88e20e7a39cc1250606035a228c4510299111e1808123088e035a22dc2d708b51cde095814c8e670aec399456781a2159a149c123052601ea39ac0a101591cce095807a8d7700f415c812301da01ec35d80628873059421c46bf832a1afa398c7030d991cbe21886f88e5b069c0088078811f04ec162808e8e3b0c0c38e472b807e1b3e16386ce8e530aec3944307860e0c2437d471d81e21c72394c12d00f51b7e16386de8e4f084402d472586020362066c0cf01990cee17f833a8e47028407a80d684570fd41154721888601ea223c457088e01ea38fc099037a1b0400880708d8306f40d3438786d60e1a22ac2c30d810cee19d83108017069c0d481610446002c22a80d88e3b028406b471b80661c6a020c04100b51c6e0e0807087270e4c38cc29906251c5e00881a682c70df40b144b9860212de05080d8896b00c40d0805a80c300dc01180608967008c03144b1806e01ea257c093058e0212255c03700a112a61608049010d127e014806c893700f423dc2e500d511e6002807a8423067c0d2821087a700f403543a98582012404043a7874e0ea21e6c2b109650dee15882cc866f0b0c19b4283879a0b72140c3d306f5036e03380da81b3019c06c41f584ee0a0a06bc06701ad077e0ef81f480f7019403d406b84ee0a02031c06300d501be031806e88e311ec238444f88f2113a224c47908910a6e25b829a88c312dc23044998956127a248c4b9095111de24d8476801712c400544838962124223fc4b108fd109e25a8426885312d424c439f895e0e7a14dc4830535002e214800a884f109c00546bd8572019435e43e587ae0f920c4c3db03111b161eb86c48d870f5c361428984f20a221f1c3d707c50dfe1ed837e850b09e414242e987ba0ba2177c3dd05dd0bb61ee82ec808f0b1c023471581261c4e02487118582020a386c1b9031910e60dc817e84cf01b421c84b704cd010e163808280830104021470981321b5e1558119037a01da259c0630e1111be04a870c8087010c108446981320aac36b4203840611bc259846903991c3e01280608e1b0aac08c870b805e01ca384c0230e1110d623c84348e1301ac220c44108f2123c16640618192014202fc05f001a0182383c0390d5d117601c86f8808f011c0414453896e114a219c43308b91c162178703896e10e2380c0250df11bfe33c83fb0d011ace0f486b28dfb14cc29e84190a71099e2178050845707a4133822a87530ea41bf839c86a30d4418946fb83d208aa175c3dd05d51be606580508def0704256c165035512a6256839e893b005c0bf4459893a1162239c6b908e510ce25484328deb0b5c18846f38622124c24344a5894a12dc243444b896e112a22dc0c701591136258844c80af009402b445188a212d422d445f807e0224041441188f2117a071c30b01c50cde20883368de309f41d746ef83820632376c16502f91bae08586eb00e511d625b84748dd70a8407046e9804a0142371c00f01c910ae01981650dc50a5e23c844085270a5c149842a8dcf12a422e4493896e124a36cc08b0db2003404046e586aa0b4a371c1c102f91b861ac82d28dbf00fc04480808dbb040c189408f807e023c04046db86a60b4a36cc2ab01161b5e08c80728dab008c03646a186a61a82369c11b02bd1b3e04980828d431b3c15982b50c6e1a8436983550cbd1b4e024829d0da304ec04346cf85620d4c34546af8046014a22bc4a908ad1ab61aa860c8d570d5432b46a982ca05fa330c34906aa19821a5c48f092e0b2c149831086830d041a5833f06921aba1a5c3410d560cec356434186820d4c1a586a88d9b018c01480fb00d504d609a813904210fa61a782d284d30f6413483e888270f6420941fd83ce08640fe46cb80da1b2616584a3888211e42474431896210c2233c4b709490f9e1eb83e687cb08841f3421f87ae087c1f2442b8142035a0c4c18906fd10361eb83e488170f5c10f83e687e703d431d420f8956119a100c1e7040105061f78408827f04fc107814087db0f5c1e1821b07c90fa61f98412874707a41ec83f3075d07ee0f381fa83ff079c0ff422587da0784112418d82ca069a0b1c16303190dd618480e083f3079c0fc4371881a0e8420540d386e20e8c1ba40d181a6082c06843a58856128a143c279050d0b861eb821f07d10b6e16d83a505c11b1e0e380748d8b08841f446c3877e0f8a24ac4a90929119624d84648d830c2c154406d80c601b235fc03900a50f9e1de83e680fb019403e447d896a11f235ec03d00f91ad613583ef0d691aee21b8443896a110a066c0cd04211ae625a8450894f129c24d843e88c710ec25884628d6f0dac1c846b587b20ccc20946b384d20fcc11546b1858e021a1bdc36506f5) (ReplayFast.packedGroup 6 0x14616983590d4d00fe349803f0cba07641bd858a807f1a4c0288339015a1804047803f0d3e0acc164848708a601fc04781350d3d02b6028833900ae1a4c02a804d00460b4c243870300da06bc056815103b902b61d4828c80a31a4c05b802302760b4c24384890e0610c425980ad0182014401c8689075204c4078864a815b03a40af80ad04ea192c07b867e8277075c3494135824204c438e864a816f1cac3004091837a1c5a02bc693026a197402b8091011a18d415a82cd013b023431a8489086202da048c057026a1974349861d0122013404e813b055e0ac43448049050a1a9c35182e306a60f7c06586db05fa120c244413b8cba049e0ec82cc81231a4c30080910c6a0ad410e82cc807700ec093807a80af04d432e80570d260d542c3413580ae1a4c0c8861d0132161c09a8635056a04ec34d85a508de11a408c81d30c0200840af815b006e0304090815782ae014209dc69300ae064430e80990692161a09ac69303b61a7c09d82c50db204d20c8c0570d2606440cb41d783ae04ec162808483b70cfc34941d7867e1a7a0cbc58706a61a9a0c8c69303b6024c04d86350c020ad40acc03700460b34243848509121c0c2218431096601ec02880e9024203040ac405780ae1a8a05bc0970292180203ec03f0122010a02bc693016e187419c82d3090e1c0c03e860100ae026c366865c80af015403e860100ae017a05bc3390d260b4c242847d00fa180402a802f012e017402f8573006a00fc02286350d120ad40fa83830d8a163203ec3390d2601540eb863505a6121c2448703086201f407480b7096618740a4832d0ae607740ca81c70cdd052601b8700816f01540ed82370ae501f60eb8635006e1a4c15a833905a61214221807b091210c411980b700fa098c02a85df0bb6052419685730322065c101432d8cba075c31a80370d260ce416984890862026430e86af046f0654386866e829305240a2859f03b615ba119c0370dd1015e36280570d4d075e19c869303ae023404982d3043b187432e81d98e62121a0ebc055058e1a9c1ef8083001a005c2b9858d032a0fb436181810cdd0696006849c833f009c35f4155806210e202bc3df0b190156349839b0cba07440ec85dd0bc2015430081a1033e19bc31a80570c3a055434d802b056a0b34243870300c601b407481b10cfe03c4325822906121d820aac5e10bba0e6c32e81d900aa18040cf863500ae187415a875f0599015e2f085dd073619740ec81d100aa18040cf8635056a06940d081d7005e11bc038878b0d3603a4085867f03f2192c02b839b0cba0154300846f026b0d2434d405786020b24243849308a60c4c25c83f7044608dc1194055873619740eb81d9031e10bc31a87130d120ac401c83cd059a1214244847d085210c43c0837700aa0ce402b8155024204ec098869f0c960c0c196840f058e0e7202bc0c100ad01560c785dd0bc2057c0ad80c1043a04d402a819d004e19ba1e6c1d9085e18d4389868903a203a41e687170c3910be0c7802500a70ad401b82cd094e014a1cdc1d103b2063c349839b0c0210bc31a82b5059a009401b84890862030c027442f885e18742c4858b8e261a222c4c37b094e1c1a217c589001a020c03f829d058a048406180770d3e015c0748347085d162603a829d010600d402486890b030dec2bbc48908621c021cdc1a503421a4c0eb81d103b20e6c02285770e2218d41aa82cf090e1c0c22986cd0c3a00bc038807505561a6c2c1867f0cde07e40f9858104de1a9a2c1c1110c96048c05080d68aef0abc15a858287371a8c0d080d30cde1a4c0e881d90d120ac4353835905a6121423e857706ee0e6c0fa8035007a160e04186348aef0a2c2c585770b1205c41c0858307da16320cfc03f034a067c09a807e8da709d4369478b822e072403847898556044c3854217842e07e23c3c11700e10b4619e82d08d430b3435082d28e8f08a40d4474186aa032c3bb4717811a1d0438b80748e830a743a34481893600f43a0848081af0c0407780d68f0b0d4c165478382ca08a40d54781807207d23bfc08b02760ea23bec02900c6128e251837a8d931b24031477b801e0dd23bcc67f01fa197205dc0bb05d51dde01b82b505e20142133c03704cd1ac60fa847f059916ce09086b08b5f0ac41aa82ca87a70ae41e945ad856a0b2a2d5c12d09611696155811900ed168e202836e88af0c741e38406846b189c31a836b0c650366050802908ae0362119c2330b6616ac11785ae846708cc2d682350b4908ce119823d0b45099e01182668eeb0dac30d4773888201b222bc457087a01ba3b8c3db07b20e723b7c33f05a30acc16842a1854201e400881aa8edb0ad4166429b85fe0acc14d476b807a07d2149c0eb05251d9e38184430ece018a3b4c11d039201da393c0cd0e4d1c8e180872286770b5c19d472781361c9a3b3c00100f51d96150876384521d86072801b03551d7e24387030ebb00a408380628eb708a4072445f858e117a09cc13901090e46015836b07211d661f7840684cb099437d4757856a0b34224807c8e7f026403b4721860a1cfa363c02b036a01b221bc37b08921af217bc0330d8d043e0878309064d0a5e14b834a85e3129c16541578e4210b2056c0930262055a035c02901e202840318437087611f4226806b05e20bdc05647558e06)) (q (ReplayFast.packedGroup 6 0xa2608486768097012c15f828887a70f4c37f867e87a70ffc1fe869a86ff0dec23f83d2832f0ad4093406b80d60dfa008c0110d8101ee15a812300f6110c0cb4075805e022403a44398cee19f430882870e1a198a198c36b0d3109c6138865a85db0cc417642bb8926119c15d42718cba0dac32740d7856a035a130c48706920b4a073c12101cd01560958054844b098411241258e6611240cd40c3824a030a031c02900c5055e0dd8270827b06e40ab4081827a0202005c06700150d1e1a486f4804b00941a480c90eed072e15881ca842b0ad410a4185856e00e419f8184818707d41a380eb01861142139c27303b910d6014813280030004002843381fe116a0edc2cd094e12aa06fc0270e81010e1638042810b00941a480c903b5010e021801700320aa404280df03590e9e0df84ac82ff0e9c0bf440f8eea183a1cac017002201721a1c2d70c2d01561a18054867703a419d437f81e2103a0c2c18505950d9e0448788842b0cfc165847f0429076e16b81da8317062c1b3837e8583048c3a142bb8e320e5214ac1bd0e7d0a1e01581b505760a543b9404980920b04143421d81d60872216c0230ee505162438767090900de15a8023028a10b41658037096505de0168176885f0aac39d40d781ae065e242819681af110c35c80d6885b1c0c243876c85e30ac417844058d9a03ec06184050879103e01486c8881b0ac401c85770ea502de05b848885ef028417b44058dce053409084a885fb03fc30b429b85360bf2201c0390b010bc601181cb86aa0bc2077c30101de072a1f1c1bb0e8d0f360848401062d0f2e18481150ec508061e4820087671b3438184870b5d0ebe24582d081fb14040b78506815700b407e81f301550d460db81b50cc505de0f98176827700a4016860e80df04140f9813b00dd0cde030805e81e7100c0794229833a05f206bc12308f2035a073c22901cd052e184811b0ec5051e1588754806f051c0a5803684e309c40ee432b87ce10341e08328828b0ad4243848509121c0c2218431096612c40a284aa861f0fb40c042c58376069a0cec3cb03f905560d0815482af06740ee4037806e055a0f5c2ff061d07a60dd81dc826b1b5438284aa82670ad43b9410d826a0102071c133021a08a40714041819a01020e5c3fb06a1003e024800e83470d0c195408b81da0532019c1e903d606b200ac03303450036006801481030d6c1828336801f0b14368400d801a003c0458131021602020c2c47f0309068e0e58786819f00c406781a2875312941cb42f185e21172144c37d051100d601a85b2838300cc0e086a88727040c1c943a784a60602195c2e506550e6e11180da86230c041884391855604740e1872c862303bc188432b824a0c0c19542a1838608a4088876505421b8c03c435984f20a3c25f433987b60a22196c28b00b9068e0d1805a80c703c403142fd890e0b4217bc0ef088d0b8e15c848081b303c406c42bb836a0e4210ac2b90935054610a8150802b022c00a42af81321e2a152c2b90ed50a760df8782852f0aac3b44139858e04e2146c0f509710a161aa85ac846f0f2c1b7423383ca0784392422b82660c2c08680e084430884206421d86aa01520fdc02f037a025c038408181c20a94040419b8566066a0fbc27b0de107d6075872e83b70d2c21a844f0e7105ce0758734809f013c003817283b300e40c241d786921d7408382d7052d014e0ca805281bf037c115419b868e0b2a0cbc2b50ea506461d386fa830b0adc23d415f830a066a0a8c3b303bd053e1de83e28277118c0bb40bb84360f0c0fd407384f209ec05d40158262042c3758073002a0a740404135806207dc0d1817c81ef00bc04a878681e710141d740b788621c3a056c2bb0b55014e013805280ff00cc03f409d838601e203fc1cb00f1018610c81f880ab031c0a6403f8d2600fc30e806100aa0b32030c2b5056218d43448057811a1c4a02ac03f0c3a015c02a8601091210c432e8091029218d202ac03f0043187404b80210d360aac24b4021807e187402b865d004219fc030869307d20d3c2478411005e025c02a86c10d4e005c137805b0182053a02bc0210cfe018401f861d0d26015404c807f02160464325869b013a19bc02b802d03e618040568487059a0b441bd82b50d3e1a243bf8634815b00bc050844b08a602ac25c80c10446016c0de80170355027617b86a1090e114c25c82230ded015e026829100ad01fe01f861d0132018402a871b0ad619bc069857102da01de0de856c8043018401f861d0d2601540e480210132045c38d856d0ad619bc0b680d30ae100860e4865d0042047434d83e9090e114c2c180910c69008632e80ad001e008401786010186159c0468635056a00dc149809d0df2192c3a9842d08661a6a030c03f0c3a1a4c02a80e900fe048405b81c9015a0084017860100c2197407f869b055601dc0468635056a00dc22240618392018205bc67f0ef2042404c86d70d3502b6038807901321a8404e865c80ff03a403f867f0ef20424079869b0c961dec234407f839201fc32e806184ea018203fc0e901d603fc325869b06ea0aac007807880c302640ee403f8d2600fc31a82b5059a121c2448703086201fc030860080ff1b3432e8055013600a424f8063035e041433f827503b900fe349803f012619743668703090e) (q (ReplayFast.packedGroup 6 0x5441b4810f010e0064104808307860c7c1e7816d04fa09ec210841b0a3a15941d18529045e04ec0f6825a8277198c0b7817109fa0744285410f8412020c07e808700320c840bc83d90646054413e827b006603cc0bd84250a36043c0b7817102760744284410f82f20a7c331826f045e193c293810f0d6505ee2a2855105f60bcc26780730a9905e60bc8555083615420bcc425083a158a09dc4f7084a13ea07ec0830032021c104813b06420ef407e8179031a087c27b841d09fd05e61eb801904fa09ec079820507cd03f609d83bd010e0064190815106d2020c1048179075a1754204825901f905e61de83d704fa09ec07981f7031a0fc416c816f0cc608bc292841d0a5504ee151803f02a20e3c09d850503aa12fa0a8c0d30a7e04ee13c828a810705440698019010e05b429a80830a760c8419185330a5e04ec27a840b02f904ee0b68535010614ec01f803302a20064043827d04f604ec12c818901e603f42eb413b82da021c00c80830a760c8c29783210a6605f40b680830a76007c1de840901770fc40d64083807e054400c808702da08241fe838f0a0602ec29c841f0a660c7c297813b09ea020c331816f0a2a018417d84cc810700fc13c8082827705b40e784bc817705b401f820907fa054400c808701760b8427a40bb807e09e405d8083837e020c33240bb8cc602ec0b78514810700fc1c785030236045408e81bf0c9e04ec31e860f0d76020c3134151810e007c0bd801302f205fc116816d0a6a00fc0c485150776054417085388313095c129853b071e140a0bcc16d02f614d410482510a760ed401f83fd071e140c16f853902a205e427a83850cf9054629a816904fa007c00982790a2a06040a8818908da14dc24c838106ca0db216fc25102f60064153829f003e004c16f832507820fb410f818085bf05b400c8087063e14bc1f686c508461452128c17b0032021c0b68321064614cc297816d003e004c17c853908160c3a0bec2f90a7105ee13e817b02fa0f141b7417d82da082429d803f07fa09f433e836f077e0f7c29c417b838a021c0bd824b074d05ee00f8013026a05f200cc087003205b40bd82510a7505ee0b6820902f6034c29a813d07f600fa0dfc38f02de140c129851482f705ec10483f702da00fc1fd8539082a14f434c83990a6e0e0c16f835282f709f40bd820907a6007c00982e102fd006610482eb07a60e5419881bf00310cc61ca82090842029e0ea84c68033029c104803f07f619a40e8813d09f2004c00c81d50d321b140ca805b0bf50bae151808704a30dc412c801f04a10b7e13c81a106610a8e00f820b834e07b60ea84c8814f09f4053415384fa05ec00f801307da0b840c040a7877e0dca043c08709b2054c1f684e4810f054c272808704f6082c26581ed09ce0ef416f80a683db07b40a984e5010e05b426e820904fa09ec1fb841707a613a412e83a30782029a105c1530d8a13920a9c08702da13741048421084a106c27384e309d21d641e384df05f6132c1b184e302a612ea043c16d09ba0824153827d04f60064151801d08a2082c27284250836138c274831d07b21ad41f7803309be021c07084d701e607dc35983c909b61364117863f0c560bec09184cb0976054c328420b82da1374228820904fa09ec1eb820b09c61074274803301e60632105c16d09ba11441f284cb063a137c153829f04f609e4195820b05d60bd4270445184120a9c14f827b09ce0ca421084e505bb0f0416e4449878e0b72053c0a709bd111600f82c483a70ccc134416d83a60e52083c107088905ae06a863e81fb03f40b5816d0a310f0e1e18561084a154a223c563082e1582211c0a709990fd620f853287871084211855087730f641f781f6876714e41c0853483bf084c0ef43af870615021cac01f034d0d660ab850c86a70d4c27e4347868e15721a9c4f5084213ea1a3c55b084214da198c28f065b14b42a084210a850b6628b841d0a3d082613c868b05b2082432f83b30d29020e00c82a303aa020a16cc20d0c3d094612881aa84731454114c0a90a5d083600f86c084131a54104809b0126180c31b870d0ce2014c352420986b21a9413c86950026006419681a10ce2082430f82870d4d082614f873a8323137429082390a7503d618080f5068d06361f783bd081105ee1df836e82cb081c1048205041a082c39341578a2210842874147801e1834075860a827b1a6c1988668826b05ec0c6410d835a0b14359819080db0ad4365400f801e03c42f78135006603ec078863b013601f401481050c9618fc2e886210c9a09d415a8353059e121c381806d0d8e06bc31e8031034204f40b281570219003e078800f0c8504d60788642820f03c40838644801f032407d80f10c7600a4114813500da1c0c0a384870c421904007876f0c8d08a607d80f10c7606bc11481b5034a188c0d380170d9d06960648029034908a60c6863c83970f1c16c4027804e072a02fc495075d01760d0805d072a08a402f43ab8e8611241bd42fd8de60b22132c3f501ba09920efc3b9047a077a110c3c10441086e1e1821b03fd02b622180ac85df0dac2da40bd866a09ac05e841307560bba0edc1db05fa1832222c60b01ea185a1f9c0ff07e501c6017807083b7041c07d865680bb068402e41a5856a076a02ec031034a01721ffc33f0cc1) (ReplayFast.packedGroup 6 0xac4052866d010e1924038813b0cf9021e22f80870c6504ee0d98401069e1d4c243849308ce0e4a038c09700e104d603e862682230a8431540038d32000c09a4071839204440384003814a19bc01e82b105ee192c1508002826b039422f863482530a8433d410f8582110c24286e4820f00240bb40fd88be18ba072c0e50149000e33f810303e60d3c16b80c70696113c00140f388021b72078c0910bd9039633680270bfd038620685f281b70e7c11240d5854217ba033c0670e99029605286528027004c39040bd8026115205dc0130551029632e80a50e1a193c25186c6814b029430640b5842e0cda057c1c900e2068437b824b0855029632980130176194c05e80a5015e09dc01e80d5039201c407481110c76195c18080a10e1a02d400540d58cae194432e84010e1a193c0d9865b06f60dac1d440bd812e029205dc2ab015e1c8410a8658816f0ac41668487092603d205ac02d0c9d02be312845f014b02942f8405f85fe0cf402f83128087070c02140a9836a1dca053c70d0c9d029632980a3807202dc1bd409d83c607942134087807a01ea041c0db000a1ca2001c0b5000602ba03fc2b10d6100ee15c803b0e861af4094820280f30eac1bf84370172098c101407385c619aa037c6110802185a00cc02d0031007e15b81a2803b09241324019836201ba009c01901d2004c039801d003e01fc03c82db01e101e6104801f00f2006400e84170a3a020c05184d28107004c00f801d0a3a0064110808280f30064009801d02da145405180a9099a0884297401f80260f5c00f83bd006602ec0fb4073803a05b403c80730a2a14ec009801901d2082413e827b00fe0f4c12e83a3078208a203cc013003203a4153829f077a0fbc1dc8407040a0caa039c013003203a4153829f00e60884194807900320074009807304421474041c0a90a9101ce039801901d2004c03f807980f200fa03fc2a7053e09ec16e832880f30064120801d01d205b437f813504be07240ed40738032007426980a30a3900761f68013803205b4104801300f201cc041807f0ac200fc00e810f0aae0e3c0538508803b0f0c2938231003a03a415380e504f209740a0867505da0ccc2a782e50cf5020e0398079010602740f383c90771020e104816d04f20a2c196407380f2007400c80e9054e004c072816d041209f413c85390a420f440f080730a76064401f839907620fe41fd841f068e14cc05284ed04d602f4199853108260d641d0818706de14d41d9836505021a1c34e84a105ce1242039c16d0a7201e401983b9079201ca03cc01d003203a4153801301ca0834083816d00f2020c28a8539041214f420a80fd0a75020e104816d00f2083429c853d082a051c29d407984120064009815100f2106c29582310066020c04383df0cf9021e13e827b01e6168c1ed85d90ab20e042af4083803a006407482a7002603940a9810680f308240a8816d00f2020c00c4013803205b4104801300f203540a883f10276115c04e808681ab08240b6801300f2006429c853d082a14ec1f8813b08ae08e203cc1790df9004e0b6820904fa09ec1d1826901aa004c1e1853907ea14ea009c01901d20a9c14f8013003a0f1c1938371049e01e4083822b03b5035600c80e901c2111435940a58a4203a4153829f04f6035431f8645014a09720a0c1570842149c0a084f082af14a40a084f281c30a9c00e80e503a603820a8c4470842106c2b240a585060ca203fc01901d20824153801d014a01cc0f383c9027603941dc8151083605e40a9810700fe0c7426a82fb0a95054e074829f00261cf20a8c1e707920ee400c80e902da082414f80130a7a1064299814700f209541b881fd063a133417d852e828f05b410481e707920ee429e84190a66007400c80e9054e04ec072827b04f2041c0a3807f063a0d6c266852f05d20bd4298407382da027428a80fd05b614bc17d82f3099a01cc29840fd841205b400c803301fa14f420c8533063a08a207ec3ef07b207dc1e38228813b082413d841b089203f404e4135803203a4153801d026a03941158268813b0dc400c80e9053e004c04e8371003203a4153801d0eb504d6074829f0026027604e810681fb006407482a7053e0c9c07e80e9054e007407886b501c21acc09a81410a2602a42914141846205aa09ac4eb015213ba07ec27d04f603c41ec803301e503c62a580a90a3d029600c816d041214e407e8083826a0c742a38083041200640b6853901fa0c742a380e9054e007409d80e500fe0294268407f8792079c074829f04fa09ec10c81fd03fe03cc03f85d101e2172209dc3c907e20934204413584f6072c1b88019003e04d41f8808704aa06aa09ac5470032101c1e4808281fb05e41ec83ef006607dc1e383c9010f151c041c0a90a35006600c80fd010e05a4041816d041209f409d836f078a050428d8561088e084c0ef839908da0d1c0ab820f02a204d41a94151830e09e40af8199075e01341474141841204ec13e836f078a020c21082a28277021c0098019003e06040e88182803303f400c410f84fa08da07ec153010f03f410d80fd0033020c00c80870412007c0878421041608241908257079205040bc410f803e131c0ea81a681fb020c00c8087041209f413d815106d203f408783c3063e0f3c09d84470746007c0d6413b81fa)))) (q (q (ReplayFast.packedGroup 6 0x14c01b80a6807b012401e863500ff1c3403f403d804a0124055803d0d461c34029866e807b02bc01e81b50e1a0d44335809d07c61214056863c815f0d6c38682b5085a0d4413a8158815718bc386869900a619a2051c0af004606d409940498146007c00186130c3a1ab430d829100920b4c1bb848d074a02ac386860e8147181c38680a30c1d02c60dd814a810704b404140af8e1a19b201ac43b086210f437380cb0df200d40a640ab832a0e1a054c47102e502160de81a90016037405d4025810a02440128601015202ac2f7830100ea17d420080f9037a1c340d485f3044606cc0f984b708e6091a055c0850122009400380a98c0217ac15a85f10e1a17cc054813b0be902a606b80d4804b00fc054808501220094055805301320c3403a867d080206cc0de83710afd02ae0b4830d01a608d40de871f022e18ac20081b306e216e2012c085012200940428091015202ac029865b010a024405480df01571894055862107d2121c24980ef0c6d02ae1a78169046a0fa4243810307c618aa012c0250c6902a60428091004a1c3431340a380a6186a04ec76d0c4d0216186809d0286076c0eb80850bc5027600181d70bc618343098715004a181a049c11f0e35023605a85bc8113000c341407f8c660a1c313402b869200aa036c02900d900ae16b802a80f3070421582a10339017e1c6805e80ef1a741b5866a80e7041c055406b816611c418a406981f6051200fc715003d019e04b80ae80730ac401c405d80620172030c3dd0671016e34e83450d490146028805b0b7e08ec2e0405b848608fc2dd40518b4e16dc11e85b0808f030c320400980120b42021c35f07fe161a01ec0c904cd00ee19a839c80730acc15a86388013121c249800880570bfc08482fc804f0c0406c400d836e127a001c70d0005002619e81ea80070034001860f00121d440138003001a1872013c00906d60dec24683a5004e121423e800d000600ac1bf82a507aa0de42e380788057003400185e3001a000c03e8606804f064c1f08388801b00340d2802a801b003413f802b004e0bc4052874b0c4d003613f802b004e1d3c17880a5030a18a40068672805700ac004803d05620eac3ab807f04c60de40e6846b08b2049c015837f007a1d5c1d58263017200e4158806b025d00e610a802b826a009e0eb82b1001200ac143827f0ee61df40d781b101f6003c33f80a502961a6a00fc093095e1b3c09c8047058e04c400b810c80130024001861a8023075c3344009801219b2006c09306a209d40f4818f0b11002601582b101521a8a001c00900060aac005c0110e79000e004811300050026386800b00120244317400b8012000c158827f0016007c00680a5069e1d4c24384890862067c04885eb00e208d431a81030c55003600580090019007e005800900d209fc021800d8006003431a8003001a026408581110366042403b400b8012000c13f800b014a189c03e80e0801700343134009807e01a413f800b0086029401e837b090e1234242837f00fe112c23083a506f2007c01380090cd1009e01e807f06f20dec24683a5090e1184225837f090a000c004837f07aa0dec243847501fe17cc2e98071037a06a43318079044610040f7826d0489007e13f800b06f6122421881490149002e001800782161c7a001c70d0006002c00387510c79002e00180270556002a004c3d5088600f40328277005a0dac04e803b018a07c40c981750712002417980b080171cec2f74007804e0aac034827f00a2007a001c0030806016a001c02705560184001811d052e049404685ea8007018402d8039004e1c34155873b028609fc034800306f61224218848708c2119c13b8091037a01cc2f380a101d600b40d9836b0d6e05dc14c800700150186087805a80a3046414a4039804e0aac39d805b00c203c401c870108621224028406185820a4c22184850dc2181202dc02704fe1c240524027804e09fc322805b014a100c2fd837b090a110c16080fc80b7009c033869b005e0abc33c8095037a1c3433481f3036615d403082170e8a016a03ac1170e3d019e01380a30bf5009e03482b104fe01d4052804307e61d4c242844308fa019c32585cf0b9a009c04b807d0c420a941bc81bd03f61bbc0d4803b023e18f4069824b03e20dac2c2406785621d4c243845309260d3c13b830101ae019c188823306260fac1db80910c6a172c391828d05aa03cc1c580da80eb026405b864b037a1c3431e80890bde03dc03a863e81130244012862080eb06cc20081f30aea08042bf40738cc6067c2f44043803e1bbc30d4027880617ba00fc61b0007000c052807b003e01cc1718285090e1214225844305821d0c323812102260dd404f80c7015604a200fc07b014a01d415582b106aa0b2c242848f085210440138089003e010c31081130249010e1558042811318c41b386df0c8e048410e402786aa0ac416584850852009c15585fd0bd6007c16385ef061202ea03ac07b014a0ac4313866b06aa0b2c242847d0852076400f85f306ce18f2021c089008601d209ac1350be5049604b870a81cb0aac18280ba817b07d42f740878c62030c310407b8556004a001c0a500060394043803d00f6182c15680bd024a1862081c1b30802040c15d40e5800602943368609004e01f42f240878c2e000e001869901ca) (ReplayFast.packedGroup 6 0x71c0d0827300610016006800500150036004802b001600fc386801101a606d41b5800d007606ec1f1800f0352004c01b8223004d00360da8019001a04140f98161087e06b423b8223048e0ff4017400f83760f8c08d800f0b39002e00d8021003a10bc010801d0556002c021401d803a0022010c0370066007401082db0e1a00ac16b834d0022034c1b583630b8900ce01c803701960d3406882db05ae0d8c2cc40298e1a004200ec03f0e1a031c366843d0dce0074009803506ae00ba00ec0fb0d9a10ec226843f08ca00440da8029006600dc069802b06d6007401d81150ae207542ce403381f61b3421e86e700aa00cc1858495087611341a680c7009210cc0a6803b013e039a012c30d007e034c008802b06d60b5c012403d837a00fc0698011007a00aa021c013052600e201ec1b305220bba000c001051100ee0008676807300042fc403780021a32019c0010d1d00be000869480570004348401b8002195200bc0010c59004e000864280230004333400980021852002c00108de17e2001c02f055d000601f800100fa004a000c00300fe0002001c70d0002000c00282b50012110436340098cd60cfc0364005800600040d781b506a219ac15a80050c9e04ac034819a800b1dbc243848508a6110c004863d060604b43948005073606a2004c0b10021000e00184350001000e00081b506a2000c0cb864e80070ad4071863d0882018a000c0170006002401d8013008a01f404b802b00360ffc1af84c3098a00043a481c7096a03a42bd80c10596123c2088033006e017c14d40378026025c25a81a100fa196431880d700f2191a019c62f0d2e1cdc32b400186be004c04b83ff00fa00ac0698595027a09c411a8077059e121c242844b08860004399401b8026025c01d802f008a0abc0b28033002601f400d802b85660ad4318401b8036004c01782af0592121c249802b006e0cec0fd403781a6004c01782af027a00f2015c697009619ea00dc349067e1a5a004c013002e186403e860700ca006c30b802b006e0714004860d01ae0a7430540098026026c16d83430af20024260838d053500de30b806f06860022015c01b0c2e005c30c876f090e119c009807d0c0e034c307840f005600dc30680d707c6182a01bc61900260cfc04d835d0b2900ae03780470c21006e38680170c32004c03e8607067e034c207802b0c1a04ac00d81bb079604fc1b085a080571dbc2428443090e114c009807d0c0e006c058802b0c16088c1818082805706ec0d4401b802601f400d4003802e00dc01d8013012e0a2c021801300fa00e401d802f055e000c3428683005619d2028c097038e017201dc42f002500de00986130c3201f410a8606803b031c03940178076005c00e80510026025c0d0803700a6015c03882db0ca2031c16b80790ad1015e009807d00ce194431580d70c7d014e00981c70342025c116805d0516011425a80790026025c116803701250146009807d0c5e1d2407481a1012e00dc32b86ab050a000c24786830822011425a80c1029a048c03c8644806f004c04b81c7005e0abc02e80330515007601d801701a6007402b801300a2014c33e865b0cda01c401b864880a70d24009809700a6072403882db07e60b4c243849305ae15e418b838f0b1d014e009809700a5015e009802f055e0074069809700a219f4029c66306d60dc434083fb0b2d0146130804b89260d24024c2d70799011e0d98396803b034c0098097005e01f4317813d0cd20ad4166848f082206f42be81b30cf20abc0388657003a191201bc02d006d01060f98301014201aa01ec6690cf206cc0fc81f3037a16a201dc03b002e18343868013081e034c16d8343018e163c2e180590b3500ee009809b002e185c16d861b05ae187c1fd83df0b26053c2c840338026011401e4017802610bc3868017002601f430686070d5a0b4c247841100360f8c00e860a802f004c04d835b0066005c02282bd00c20204018804704ea1b4c08d80cd02b60df401d804a80630114019809b0062068406781630081011e009846f011e006e3078607081e184430f81b3056a0ff400d403d807a12d200bc70d002600cc04d8016807b06840188155037206743764017802611bc30d801301a6005c009846f087200f41b581f30516023201ec01308de183a01bc2d7018e02a407a40358246022a00dc3a90f09005e1618771058609d404d81bb058a06a40ee801b002e062c0b3822704220e740668137017e0cbc0ae400b8226002a012c29105b6170a009c013004a17ec01a87090be2000c2fb82bf006e17f40cd848708a60aac04280bc806f000c2fb82bf01c900d600985e30bfe1804143870d0be50076091821c8027009401a801d01120aac0058013022604640528003008e1a1200ec025006a015c15f803d0e12007431282ab010a004c043401d857e1c2415581bd010a1c3400580bb0352004c1c8831906360c1c00e8037040e014c0fc805b00a219f201ec057015500de31e864f018619aa01ac0370092000c01180350d1200f434282b3067e1b2c0da870d0cc900f63a5803c806b00dc0248715013a197401a810101da19fc1f1864a813b012401b8715013a0d5438a8405013b196c14380a6807b029407d803586aa008c01a84b2806f0124011803d006e18d43a0865c806f00f4024807f0146)) (q (ReplayFast.packedGroup 2 0x1d401d807b000e00dc20080010022004c01682d70081000e0078003009a0034005801500761c3401e4015813200540128036801f0034384800a800b00ac1b580108007001401c800d0016000c00c8051001e0a2a00cc00b001a000c01d8037080206f41ae834106e216dc0d98010801f0afc0228061012a) (q (ReplayFast.packedGroup 1 0x10ec218843f08ca008c386800b002200ac0028195009d002e00080030072007c065801a800f00fc0da8028800701f4000c017007e002c00680030e1a) (ReplayFast.packedGroup 0 0x1000602440044003807e000c01c80070daa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12709 : (runProg 5 (evenMask 217) (s12709,get4 s12709 0) p12709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h74 h85 h88 h98 h108 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u88 (R u85 Z1178 85) 88) 119)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u118 := (R u120 (R u119 (R u88 Z2889 88) 119) 120)
  have u116 := (R u120 (R u119 (R u88 Z2892 88) 119) 120)
  have u128 := (R u120 (R u119 (R u88 Z2894 88) 119) 120)
  have u104 := (R u120 (R u119 (R u88 Z2895 88) 119) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s12709 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1358 u74 74),Z3178,(R (R (R Z6845 u34 34) u98 98) u118 118)⟩,⟨(R Z348 u69 69),(R Z1787 u36 36),Z3651,(R (R (R Z7696 u34 34) u98 98) u128 128)⟩,⟨Z685,(R u37 Z2285 37),Z4320,Z685⟩,⟨Z933,Z2649,(R Z4827 u8 8),Z933⟩⟩,⟨⟨Z35,(R u91 Z1430 91),Z3277,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u101 Z1891 101),Z3786,(R (R (R Z7762 u34 34) u98 98) u128 128)⟩,⟨Z724,Z2371,Z4472,Z724⟩,⟨(R u88 Z1027 88),(R u121 Z2931 121),Z5292,(R u88 Z1027 88)⟩⟩,⟨⟨(R u65 Z116 65),Z1516,Z3380,(R (R Z7353 u34 34) u98 98)⟩,⟨Z565,(R u101 Z1997 101),(R Z4015 u8 8),Z565⟩,⟨Z774,(R u44 Z2441 44),(R Z4580 u36 36),Z774⟩,⟨(R u85 Z1127 85),(R u121 Z2975 121),Z5736,(R u85 Z1127 85)⟩⟩,⟨⟨Z193,(R u27 Z1565 27),Z3489,Z7474⟩,⟨(R Z666 u69 69),(R (R (R Z2169 u74 74) u98 98) u108 108),Z4160,(R Z666 u69 69)⟩,⟨Z830,(R (R (R Z2486 u104 104) u108 108) u128 128),Z4724,Z830⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u44 Z3072 44),(R (R (R Z6560 u34 34) u98 98) u118 118),(R u57 (R u27 Z1267 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u91 Z1380 91),(R (R Z3206 u118 118) u128 128),(R Z6897 u116 116)⟩,⟨Z380,Z1817,Z3691,(R (R (R Z7738 u34 34) u98 98) u118 118)⟩,⟨(R u10 Z690 10),(R u101 Z2311 101),Z4360,(R u10 Z690 10)⟩,⟨(R u91 Z971 91),(R (R Z2673 u36 36) u56 56),(R (R Z4862 u8 8) u36 36),(R u91 Z971 91)⟩⟩,⟨⟨(R u10 (R u1 Z40 1) 10),(R u85 Z1481 85),Z3321,Z7090⟩,⟨(R u10 Z478 10),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3823,(R Z7803 u104 104)⟩,⟨Z732,Z2380,Z4508,Z732⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),(R u121 Z2939 121),Z5437,(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1529,Z3390,(R (R (R Z7358 u34 34) u98 98) u116 116)⟩,⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z4044 u8 8),(R u44 (R u10 Z580 10) 44)⟩,⟨Z783,(R u44 Z2446 44),Z4616,Z783⟩,⟨(R u88 Z1135 88),(R u121 Z2979 121),(R (R Z6064 u34 34) u98 98),(R u88 Z1135 88)⟩⟩,⟨⟨Z247,(R u91 Z1592 91),Z3539,(R (R Z7525 u34 34) u98 98)⟩,⟨Z671,(R Z2217 u108 108),Z4188,Z671⟩,⟨Z883,Z2541,(R Z4742 u8 8),Z883⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z3103 u108 108) u116 116) u128 128),Z6737,(R u121 (R u91 Z1293 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1393 91),(R u119 Z3257 119),(R (R Z6982 u34 34) u98 98)⟩,⟨(R u88 Z385 88),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),Z3727,(R (R (R (R Z7744 u34 34) u98 98) u104 104) u116 116)⟩,⟨Z705,(R Z2351 u38 38),(R Z4416 u87 87),Z705⟩,⟨Z999,(R (R Z2776 u38 38) u56 56),(R Z4873 u8 8),Z999⟩⟩,⟨⟨(R u65 Z64 65),Z1503,Z3353,(R (R Z7132 u34 34) u98 98)⟩,⟨(R u10 Z483 10),(R u37 Z1959 37),Z3854,(R u10 Z483 10)⟩,⟨Z752,Z2415,Z4524,Z752⟩,⟨Z1112,(R u57 Z2947 57),Z5457,Z1112⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1536,Z3441,(R (R Z7434 u34 34) u98 98)⟩,⟨(R (R Z613 u74 74) u108 108),(R (R (R Z2036 u8 8) u36 36) u56 56),Z4112,(R (R Z613 u74 74) u108 108)⟩,⟨Z813,Z2451,Z4664,Z813⟩,⟨(R u120 (R u88 Z1240 88) 120),(R u57 (R u27 Z3003 27) 57),(R (R Z6256 u34 34) u98 98),(R u120 (R u88 Z1240 88) 120)⟩⟩,⟨⟨(R Z294 u69 69),(R u88 Z1634 88),Z3596,(R (R (R Z7530 u34 34) u98 98) u128 128)⟩,⟨(R u10 Z676 10),(R u44 Z2224 44),Z4244,(R u10 Z676 10)⟩,⟨Z901,(R (R (R Z2590 u98 98) u116 116) u118 118),(R Z4762 u8 8),Z901⟩,⟨(R u10 Z1321 10),(R u121 Z3138 121),(R (R Z6783 u34 34) u98 98),(R u10 Z1321 10)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1423 91),Z3270,(R (R Z6996 u34 34) u98 98)⟩,⟨(R u88 Z393 88),(R u37 Z1885 37),Z3750,(R (R (R Z7755 u34 34) u98 98) u116 116)⟩,⟨Z712,Z2359,Z4448,Z712⟩,⟨(R Z1010 u24 24),(R u120 (R u119 Z2837 119) 120),Z5022,(R Z1010 u24 24)⟩⟩,⟨⟨(R u1 Z92 1),Z1510,Z3373,Z7140⟩,⟨(R u27 Z531 27),(R u37 Z1971 37),Z3875,(R u27 Z531 27)⟩,⟨Z758,Z2435,Z4544,Z758⟩,⟨(R u88 (R u85 Z1122 85) 88),(R u57 Z2953 57),Z5497,(R u88 (R u85 Z1122 85) 88)⟩⟩,⟨⟨Z185,Z1546,Z3465,(R (R Z7448 u34 34) u98 98)⟩,⟨Z643,(R (R Z2164 u98 98) u108 108),Z4140,Z643⟩,⟨Z826,Z2455,Z4692,Z826⟩,⟨(R u120 (R u88 Z1246 88) 120),(R u121 (R u91 Z3038 91) 121),(R (R (R Z6556 u34 34) u98 98) u116 116),(R u120 (R u88 Z1246 88) 120)⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1698 65) 101),Z3613,(R (R Z7691 u34 34) u98 98)⟩,⟨Z681,(R u44 Z2235 44),Z4292,Z681⟩,⟨Z920,Z2604,(R Z4804 u8 8),Z920⟩,⟨(R Z1354 u74 74),Z3160,(R (R (R Z6840 u34 34) u98 98) u104 104),(R Z1354 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1377 27),Z3194,(R (R (R Z6847 u34 34) u98 98) u128 128)⟩,⟨(R (R Z349 u69 69) u87 87),(R Z1788 u36 36),Z3663,(R (R Z7735 u34 34) u98 98)⟩,⟨Z687,(R u37 Z2291 37),Z4328,Z687⟩,⟨Z934,Z2656,(R (R Z4828 u8 8) u36 36),Z934⟩⟩,⟨⟨(R u1 Z36 1),Z1447,Z3280,(R Z7065 u118 118)⟩,⟨(R u10 Z471 10),(R u101 Z1894 101),Z3799,(R (R (R (R Z7763 u34 34) u98 98) u116 116) u118 118)⟩,⟨Z726,Z2374,Z4480,Z726⟩,⟨Z1029,(R u121 Z2932 121),Z5431,Z1029⟩⟩,⟨⟨(R u65 Z117 65),Z1518,Z3382,(R (R (R Z7354 u34 34) u98 98) u104 104)⟩,⟨(R u10 Z576 10),(R u119 (R u101 Z1998 101) 119),(R Z4021 u8 8),(R u10 Z576 10)⟩,⟨Z777,(R u44 Z2442 44),(R Z4584 u36 36),Z777⟩,⟨(R u85 Z1129 85),(R u121 Z2976 121),(R Z5755 u36 36),(R u85 Z1129 85)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u27 Z1570 27),Z3491,(R (R Z7512 u34 34) u98 98)⟩,⟨(R Z668 u69 69),Z2170,Z4164,(R Z668 u69 69)⟩,⟨(R u65 Z859 65),(R (R (R Z2487 u104 104) u108 108) u128 128),Z4728,(R u65 Z859 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R Z6721 u34 34) u98 98),(R u57 (R u27 Z1269 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u91 Z1381 91),(R (R Z3208 u118 118) u128 128),(R (R Z6922 u34 34) u98 98)⟩,⟨Z381,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z3692,(R (R (R Z7740 u34 34) u98 98) u128 128)⟩,⟨Z699,(R u101 Z2317 101),Z4364,Z699⟩,⟨(R u91 Z977 91),(R u37 Z2706 37),(R (R Z4863 u8 8) u36 36),(R u91 Z977 91)⟩⟩,⟨⟨(R u1 Z41 1),Z1496,Z3326,(R (R Z7118 u34 34) u98 98)⟩,⟨(R u10 Z480 10),(R u101 Z1940 101),Z3830,(R (R Z7807 u104 104) u128 128)⟩,⟨Z733,Z2404,Z4512,Z733⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u121 Z2940 121),Z5441,(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,Z3413,(R (R (R Z7359 u34 34) u98 98) u118 118)⟩,⟨(R u44 Z583 44),(R (R (R Z2033 u8 8) u36 36) u38 38),Z4052,(R u44 Z583 44)⟩,⟨Z790,(R u44 Z2447 44),Z4620,Z790⟩,⟨Z1138,(R u121 Z2981 121),(R (R Z6131 u34 34) u98 98),Z1138⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u91 Z1598 91),Z3542,(R (R Z7526 u34 34) u98 98)⟩,⟨(R u10 Z672 10),(R Z2220 u108 108),Z4204,(R u10 Z672 10)⟩,⟨Z894,Z2554,(R Z4752 u8 8),Z894⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u57 Z3110 57),(R (R Z6738 u34 34) u98 98),(R u121 (R u91 Z1295 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1395 27),(R Z3260 u128 128),(R (R Z6992 u34 34) u98 98)⟩,⟨(R u88 Z387 88),(R u37 Z1879 37),Z3743,(R (R (R (R Z7745 u34 34) u98 98) u104 104) u118 118)⟩,⟨Z706,(R Z2353 u38 38),Z4424,Z706⟩,⟨Z1004,(R (R Z2777 u38 38) u56 56),(R Z4874 u8 8),Z1004⟩⟩,⟨⟨(R u65 Z67 65),Z1504,Z3355,(R (R (R Z7133 u34 34) u98 98) u116 116)⟩,⟨(R u10 Z484 10),(R u37 Z1960 37),Z3861,(R u10 Z484 10)⟩,⟨Z754,Z2418,Z4528,Z754⟩,⟨Z1113,(R u57 Z2950 57),Z5462,Z1113⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1543,Z3443,(R (R Z7444 u34 34) u98 98)⟩,⟨(R (R Z617 u74 74) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z4116,(R (R Z617 u74 74) u108 108)⟩,⟨Z821,(R u44 Z2452 44),Z4668,Z821⟩,⟨(R u120 (R u88 Z1242 88) 120),(R u57 (R u27 Z3014 27) 57),(R (R Z6361 u34 34) u98 98),(R u120 (R u88 Z1242 88) 120)⟩⟩,⟨⟨(R Z295 u69 69),(R u88 Z1640 88),Z3598,(R Z7558 u118 118)⟩,⟨(R u10 Z677 10),(R u44 Z2226 44),Z4248,(R u10 Z677 10)⟩,⟨Z906,(R (R Z2592 u98 98) u118 118),(R (R Z4789 u8 8) u36 36),Z906⟩,⟨(R u10 Z1324 10),(R u121 Z3144 121),(R (R Z6796 u34 34) u98 98),(R u10 Z1324 10)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1424 91),Z3271,(R (R (R Z6997 u34 34) u98 98) u116 116)⟩,⟨(R u88 Z396 88),(R (R u37 Z1888 37) u38 38),Z3756,(R (R (R Z7756 u34 34) u98 98) u118 118)⟩,⟨Z713,Z2365,Z4460,Z713⟩,⟨(R Z1011 u24 24),(R u120 (R u119 Z2838 119) 120),Z5023,(R Z1011 u24 24)⟩⟩,⟨⟨(R u1 Z99 1),Z1511,Z3375,(R (R Z7297 u34 34) u98 98)⟩,⟨(R u91 Z548 91),(R u37 Z1973 37),(R Z3980 u8 8),(R u91 Z548 91)⟩,⟨Z759,(R u44 Z2436 44),Z4548,Z759⟩,⟨(R u88 (R u85 Z1123 85) 88),(R u57 Z2955 57),Z5601,(R u88 (R u85 Z1123 85) 88)⟩⟩,⟨⟨Z188,Z1548,Z3469,(R (R (R Z7449 u34 34) u98 98) u116 116)⟩,⟨Z644,(R (R (R Z2165 u74 74) u98 98) u108 108),Z4144,Z644⟩,⟨Z827,Z2465,Z4700,Z827⟩,⟨(R u120 (R u88 Z1247 88) 120),(R u121 (R u91 Z3040 91) 121),(R (R (R Z6557 u34 34) u98 98) u118 118),(R u120 (R u88 Z1247 88) 120)⟩⟩,⟨⟨(R Z322 u8 8),(R u101 (R u65 Z1703 65) 101),Z3620,(R (R Z7692 u34 34) u98 98)⟩,⟨(R u10 Z682 10),(R u44 Z2239 44),Z4304,(R u10 Z682 10)⟩,⟨Z922,(R Z2616 u55 55),(R Z4806 u8 8),Z922⟩,⟨Z1355,Z3172,(R (R Z6842 u34 34) u98 98),Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1378 91),Z3203,(R (R Z6882 u118 118) u128 128)⟩,⟨(R (R Z350 u69 69) u87 87),Z1813,Z3689,(R (R Z7736 u34 34) u98 98)⟩,⟨(R u10 Z688 10),(R u101 Z2304 101),(R Z4332 u36 36),(R u10 Z688 10)⟩,⟨(R u27 Z941 27),Z2662,(R Z4832 u8 8),(R u27 Z941 27)⟩⟩,⟨⟨(R u10 (R u1 Z37 1) 10),(R Z1469 u21 21),Z3283,(R (R Z7072 u34 34) u98 98)⟩,⟨(R u10 Z472 10),(R u101 Z1895 101),Z3811,(R (R (R (R Z7765 u34 34) u98 98) u116 116) u128 128)⟩,⟨Z728,Z2376,Z4488,Z728⟩,⟨(R u88 Z1032 88),(R u121 Z2933 121),Z5432,(R u88 Z1032 88)⟩⟩,⟨⟨(R u65 Z118 65),Z1523,Z3385,(R (R Z7356 u34 34) u98 98)⟩,⟨(R u10 Z577 10),(R u101 Z1999 101),(R Z4023 u8 8),(R u10 Z577 10)⟩,⟨Z778,Z2443,Z4596,Z778⟩,⟨(R u88 Z1132 88),(R u121 Z2977 121),Z5796,(R u88 Z1132 88)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1580 91),Z3495,(R (R Z7522 u34 34) u98 98)⟩,⟨(R Z669 u69 69),(R u44 Z2175 44),Z4180,(R Z669 u69 69)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2490 57),Z4732,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z3100 u116 116) u128 128),(R Z6727 u116 116),(R u57 (R u27 Z1270 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1382 91),(R (R Z3210 u118 118) u128 128),(R (R Z6936 u34 34) u98 98)⟩,⟨(R u88 Z382 88),(R (R (R Z1866 u98 98) u104 104) u108 108),Z3694,(R (R (R Z7742 u34 34) u98 98) u104 104)⟩,⟨Z700,Z2329,(R Z4380 u87 87),Z700⟩,⟨(R Z985 u87 87),Z2762,(R (R Z4865 u8 8) u36 36),(R Z985 u87 87)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),Z1500,Z3351,(R (R (R Z7129 u34 34) u98 98) u104 104)⟩,⟨(R u10 Z481 10),(R (R (R Z1957 u98 98) u104 104) u118 118),Z3835,(R (R Z7811 u104 104) u128 128)⟩,⟨Z739,Z2406,(R Z4516 u36 36),Z739⟩,⟨(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R u121 Z2941 121),Z5443,(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117)⟩⟩,⟨⟨Z141,Z1533,Z3415,(R (R (R Z7361 u34 34) u98 98) u128 128)⟩,⟨Z596,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z4080,Z596⟩,⟨(R Z799 u8 8),(R u44 Z2448 44),Z4624,(R Z799 u8 8)⟩,⟨(R (R (R Z1170 u21 21) u24 24) u55 55),(R u121 Z2982 121),(R (R Z6253 u34 34) u98 98),(R (R (R Z1170 u21 21) u24 24) u55 55)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z1618,Z3568,(R (R (R Z7527 u34 34) u98 98) u116 116)⟩,⟨Z673,(R Z2221 u108 108),Z4212,Z673⟩,⟨Z896,(R Z2565 u34 34),(R Z4753 u8 8),Z896⟩,⟨Z1307,(R u57 Z3112 57),(R Z6745 u118 118),Z1307⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1398 27),Z3265,(R (R (R Z6993 u34 34) u98 98) u104 104)⟩,⟨Z390,(R u37 Z1880 37),Z3746,(R (R (R (R Z7747 u34 34) u98 98) u104 104) u128 128)⟩,⟨Z707,(R Z2354 u38 38),Z4428,Z707⟩,⟨Z1005,(R Z2778 u38 38),(R Z4883 u8 8),Z1005⟩⟩,⟨⟨Z88,Z1507,Z3359,(R (R (R Z7134 u34 34) u98 98) u118 118)⟩,⟨(R u10 Z485 10),(R u37 Z1962 37),Z3866,(R u10 Z485 10)⟩,⟨Z755,Z2427,Z4532,Z755⟩,⟨Z1114,(R u57 Z2951 57),(R Z5467 u36 36),Z1114⟩⟩,⟨⟨(R Z165 u36 36),Z1544,Z3445,(R (R (R Z7445 u34 34) u98 98) u104 104)⟩,⟨Z621,(R u10 Z2124 10),Z4120,Z621⟩,⟨Z824,(R u44 Z2453 44),Z4672,Z824⟩,⟨(R u120 (R u88 Z1243 88) 120),(R u57 (R u27 Z3015 27) 57),(R (R Z6362 u34 34) u98 98),(R u120 (R u88 Z1243 88) 120)⟩⟩,⟨⟨(R Z296 u69 69),(R u88 Z1646 88),Z3599,(R (R Z7688 u34 34) u98 98)⟩,⟨(R u10 Z678 10),(R u44 Z2227 44),Z4272,(R u10 Z678 10)⟩,⟨Z907,(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z4800 u8 8),Z907⟩,⟨Z1329,(R u121 Z3150 121),(R (R Z6829 u34 34) u98 98),Z1329⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1428 91),Z3274,(R (R (R Z6998 u34 34) u98 98) u118 118)⟩,⟨(R Z401 u104 104),(R u101 Z1889 101),Z3763,(R (R (R Z7759 u34 34) u98 98) u116 116)⟩,⟨Z717,Z2367,Z4464,Z717⟩,⟨(R u88 Z1016 88),(R u119 (R (R Z2858 u87 87) u117 117) 119),Z5096,(R u88 Z1016 88)⟩⟩,⟨⟨(R u1 Z101 1),Z1513,Z3376,(R (R Z7310 u34 34) u98 98)⟩,⟨(R u91 Z557 91),(R u101 Z1995 101),(R Z4008 u8 8),(R u91 Z557 91)⟩,⟨Z760,Z2437,Z4552,Z760⟩,⟨(R u88 (R u85 Z1124 85) 88),(R u121 Z2973 121),(R Z5611 u36 36),(R u88 (R u85 Z1124 85) 88)⟩⟩,⟨⟨Z190,Z1549,Z3472,(R (R (R Z7450 u34 34) u98 98) u118 118)⟩,⟨Z654,(R (R (R Z2167 u74 74) u98 98) u108 108),Z4148,Z654⟩,⟨Z828,(R (R (R Z2482 u104 104) u108 108) u128 128),Z4704,Z828⟩,⟨(R u88 (R Z1248 u87 87) 88),(R u121 (R u91 Z3041 91) 121),(R (R (R Z6558 u34 34) u98 98) u118 118),(R u88 (R Z1248 u87 87) 88)⟩⟩,⟨⟨(R Z323 u8 8),(R u101 (R u65 Z1704 65) 101),Z3642,(R (R (R Z7693 u34 34) u98 98) u116 116)⟩,⟨(R u10 Z683 10),(R u44 (R Z2248 u36 36) 44),Z4308,(R u10 Z683 10)⟩,⟨Z930,(R u119 Z2639 119),(R Z4807 u8 8),Z930⟩,⟨(R Z1356 u74 74),Z3173,(R (R Z6843 u34 34) u98 98),(R Z1356 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u91 Z1379 91),(R (R Z3205 u118 118) u128 128),(R (R Z6891 u34 34) u98 98)⟩,⟨(R (R Z352 u69 69) u87 87),Z1814,Z3690,(R (R (R Z7737 u34 34) u98 98) u116 116)⟩,⟨(R u10 Z689 10),(R u101 Z2310 101),Z4348,(R u10 Z689 10)⟩,⟨(R u27 Z954 27),(R (R Z2670 u36 36) u56 56),(R (R Z4861 u8 8) u36 36),(R u27 Z954 27)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1475 85),Z3317,(R (R Z7085 u34 34) u98 98)⟩,⟨(R u10 Z475 10),(R u101 Z1898 101),Z3816,(R (R (R (R Z7767 u34 34) u98 98) u118 118) u128 128)⟩,⟨Z729,Z2377,Z4504,Z729⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R u121 Z2935 121),Z5436,(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1525,Z3386,(R (R Z7357 u34 34) u98 98)⟩,⟨(R u44 (R u10 Z578 10) 44),(R u119 (R u101 Z2000 101) 119),(R Z4040 u8 8),(R u44 (R u10 Z578 10) 44)⟩,⟨Z781,Z2444,Z4612,Z781⟩,⟨(R u88 Z1133 88),(R u121 Z2978 121),(R (R Z6061 u34 34) u98 98),(R u88 Z1133 88)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1591 91),Z3512,(R (R (R Z7523 u34 34) u98 98) u104 104)⟩,⟨(R Z670 u69 69),Z2181,Z4184,(R Z670 u69 69)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2529 121),(R Z4733 u8 8),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z3101 u108 108) u128 128),Z6734,(R u121 (R u91 Z1284 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1388 91),Z3211,(R (R Z6949 u34 34) u98 98)⟩,⟨Z384,(R (R (R Z1867 u98 98) u104 104) u116 116),Z3696,(R (R (R Z7743 u34 34) u98 98) u104 104)⟩,⟨Z701,(R Z2350 u38 38),(R Z4412 u87 87),Z701⟩,⟨Z989,Z2771,(R Z4870 u8 8),Z989⟩⟩,⟨⟨(R u65 Z62 65),Z1501,Z3352,(R (R Z7131 u34 34) u98 98)⟩,⟨(R u10 Z482 10),Z1958,Z3841,(R Z7836 u128 128)⟩,⟨Z747,Z2414,Z4520,Z747⟩,⟨Z1095,(R u121 Z2945 121),Z5452,Z1095⟩⟩,⟨⟨(R Z162 u8 8),Z1535,Z3420,(R (R Z7401 u34 34) u98 98)⟩,⟨Z608,(R (R (R Z2035 u8 8) u38 38) u56 56),Z4096,Z608⟩,⟨(R Z803 u8 8),Z2450,Z4640,(R Z803 u8 8)⟩,⟨(R u88 Z1239 88),Z2998,(R (R Z6255 u34 34) u98 98),(R u88 Z1239 88)⟩⟩,⟨⟨(R Z272 u38 38),Z1622,Z3575,(R (R (R Z7528 u34 34) u98 98) u118 118)⟩,⟨Z675,Z2222,Z4220,Z675⟩,⟨Z898,(R (R (R Z2588 u98 98) u116 116) u118 118),(R (R Z4758 u8 8) u36 36),Z898⟩,⟨(R u10 Z1319 10),(R u121 Z3132 121),(R (R Z6769 u34 34) u98 98),(R u10 Z1319 10)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1422 91),Z3268,(R (R Z6995 u34 34) u98 98)⟩,⟨(R u88 Z391 88),(R u37 Z1881 37),Z3749,(R (R Z7754 u34 34) u98 98)⟩,⟨Z711,(R Z2355 u38 38),Z4444,Z711⟩,⟨Z1009,(R (R Z2779 u38 38) u56 56),(R Z4892 u8 8),Z1009⟩⟩,⟨⟨(R u1 Z89 1),Z1509,Z3372,(R (R (R Z7136 u34 34) u98 98) u128 128)⟩,⟨(R u27 Z518 27),(R u37 Z1969 37),Z3868,(R u27 Z518 27)⟩,⟨Z757,Z2432,Z4536,Z757⟩,⟨Z1115,(R u57 Z2952 57),Z5492,Z1115⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z1545,Z3446,(R (R Z7447 u34 34) u98 98)⟩,⟨Z640,(R u44 (R u10 Z2130 10) 44),Z4124,Z640⟩,⟨Z825,(R u44 Z2454 44),Z4684,Z825⟩,⟨(R u120 (R u88 Z1245 88) 120),(R u121 (R u91 Z3029 91) 121),(R (R Z6364 u34 34) u98 98),(R u120 (R u88 Z1245 88) 120)⟩⟩,⟨⟨(R Z297 u69 69),(R u37 (R u1 Z1672 1) 37),Z3603,(R (R (R Z7689 u34 34) u98 98) u104 104)⟩,⟨Z679,(R u44 Z2230 44),Z4288,Z679⟩,⟨Z908,Z2594,(R (R Z4803 u8 8) u36 36),Z908⟩,⟨Z1344,Z3158,(R (R Z6839 u34 34) u98 98),Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 Z1429 91),Z3276,(R (R (R Z7000 u34 34) u98 98) u128 128)⟩,⟨Z406,(R u101 Z1890 101),Z3780,(R (R (R Z7760 u34 34) u98 98) u118 118)⟩,⟨(R Z720 u74 74),Z2368,Z4468,(R Z720 u74 74)⟩,⟨(R u88 Z1021 88),(R u57 Z2929 57),(R Z5138 u36 36),(R u88 Z1021 88)⟩⟩,⟨⟨(R u65 Z115 65),Z1515,Z3378,(R (R Z7343 u34 34) u98 98)⟩,⟨Z560,(R u119 (R u101 Z1996 101) 119),(R (R Z4012 u8 8) u36 36),Z560⟩,⟨Z772,(R u44 Z2440 44),(R Z4568 u36 36),Z772⟩,⟨(R u85 Z1126 85),(R u121 Z2974 121),Z5636,(R u85 Z1126 85)⟩⟩,⟨⟨Z192,Z1552,Z3475,(R (R (R Z7452 u34 34) u98 98) u128 128)⟩,⟨Z660,(R (R Z2168 u74 74) u98 98),Z4156,Z660⟩,⟨Z829,(R (R Z2483 u104 104) u108 108),Z4708,Z829⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u44 Z3069 44),(R (R (R Z6559 u34 34) u98 98) u118 118),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u87 87),Z1765,Z3645,(R (R (R Z7694 u34 34) u98 98) u118 118)⟩,⟨(R u10 Z684 10),(R u37 Z2278 37),Z4312,(R u10 Z684 10)⟩,⟨Z932,(R Z2644 u116 116),(R Z4811 u8 8),Z932⟩,⟨(R Z1357 u74 74),Z3174,(R (R (R Z6844 u34 34) u98 98) u116 116),(R Z1357 u74 74)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12709 ok12709)
