import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s26066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10604339230) (lf 57349) (lf 57349)) (node (lf 95119098552483) (lf 9298023798844391161900) (lf 95119098552483) (lf 95119098552483)) (node (lf 7449731143) (lf 8707908122574102265882) (lf 7449731143) (lf 7449731143)) (lf 16443416757)) (node (node (lf 1188963496369373188) (lf 1117010364661170262) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 103365704188044) (lf 126459138850916) (lf 103365704188044) (lf 103365704188044)) (node (lf 68725987057749) (lf 140753327095916) (lf 68725987057749) (lf 68725987057749)) (lf 9445881521099734106334)) (node (node (lf 954862087519273092) (lf 10201333784) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416524441) (lf 16577708126) (lf 12416524441) (lf 12416524441)) (lf 134705812644037) (lf 3227941)) (node (node (lf 121508719730829) (lf 774706003769131038) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341855) (lf 103363488743436) (lf 8523341855) (lf 8523341855)) (lf 139104127639781) (lf 3318163))) (node (node (node (lf 1138823) (lf 1135014319756378152) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 136351119769646) (lf 11342766243) (lf 11342766243)) (node (lf 14295916741) (lf 8191345248612301635616) (lf 14295916741) (lf 14295916741)) (lf 8523849851)) (node (node (lf 147337511141389) (lf 6346382606463792283672) (lf 147337511141389) (lf 147337511141389)) (node (lf 434227) (lf 1144052852273938528) (lf 434227) (lf 434227)) (lf 69825498701911) (lf 141304359002361)) (node (node (lf 10805780631) (lf 9298194924635115274264) (lf 10805780631) (lf 10805780631)) (node (lf 35738222026797) (lf 1112519963132674118) (lf 35738222026797) (lf 35738222026797)) (lf 108203214755541699262988326) (lf 3359031)) (node (node (lf 122606218076311) (lf 1035914782559698974) (lf 122606218076311) (lf 122606218076311)) (node (lf 11806492703664705568800) (lf 8781641047976964751372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040911023) (lf 3260783))) (node (node (node (lf 4630618117) (lf 13087703092) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 125356405981236) (lf 128104447385737) (lf 128104447385737)) (node (lf 8120885333) (lf 120958896275516) (lf 8120885333) (lf 8120885333)) (lf 70926889361469)) (node (node (lf 1171593) (lf 92369177608216) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123072213014) (lf 1112518859728715788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6510338141) (lf 3178761)) (node (node (lf 8043492070650799079562) (lf 9150341751067296202780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810925) (lf 103363220307976) (lf 68723570810925) (lf 68723570810925)) (lf 66527500738601) (lf 3195205)) (node (node (lf 35736342749209) (lf 9150422822457658785832) (lf 35736342749209) (lf 35736342749209)) (node (lf 1859779) (lf 9445471634152094990350) (lf 1859779) (lf 1859779)) (lf 111830139851395718072385586) (lf 3383707))) (node (node (node (lf 1543626759) (lf 1116999922857476160) (lf 1543626759) (lf 1543626759)) (node (lf 1342130966965370914) (lf 139650862661696) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8255152219) (lf 129755660517446) (lf 8255152219) (lf 8255152219)) (lf 139104664527037)) (node (node (lf 12147990675) (lf 9150368770466037219352) (lf 12147990675) (lf 12147990675)) (node (lf 1515577) (lf 11006271524) (lf 1515577) (lf 1515577)) (lf 15504007331) (lf 3293455)) (node (node (lf 10478164998020239958028) (lf 864776896805077020) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 139100905971869) (lf 84671790792716) (lf 139100905971869) (lf 139100905971869)) (lf 876643) (lf 3342667)) (node (node (lf 12953329823) (lf 9372080988917983051816) (lf 12953329823) (lf 12953329823)) (node (lf 117661100425350) (lf 87971265249306) (lf 117661100425350) (lf 117661100425350)) (lf 9224480056518695862450) (lf 107212585041944)))) (node (node (node (node (lf 155655) (lf 107212987695134) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 139649520484396) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731087) (lf 103364830920736) (lf 7449731087) (lf 7449731087)) (lf 974951)) (node (node (lf 1188972293469052932) (lf 136352529055840) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062952877763625100) (lf 139653412798566) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12839492374438441861148) (lf 8781641074365243818044) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105473)) (node (node (lf 10671562903) (lf 954846690329395224) (lf 10671562903) (lf 10671562903)) (node (lf 4094124059) (lf 16577790056) (lf 4094124059) (lf 4094124059)) (lf 134706081079461) (lf 3457321)) (node (node (lf 52229017165851) (lf 9150395795362336374814) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114341567) (lf 122055186694156) (lf 17114341567) (lf 17114341567)) (lf 15906676909) (lf 3408231))) (node (node (node (lf 1204363) (lf 1116987274916986924) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1116988373153349678) (lf 15503581351) (lf 15503581351)) (node (lf 16443416773) (lf 108862657576996) (lf 16443416773) (lf 16443416773)) (lf 16980599019)) (node (node (lf 11611119757) (lf 8412417942723020161048) (lf 11611119757) (lf 11611119757)) (node (lf 1466531) (lf 12013600776) (lf 1466531) (lf 1466531)) (lf 105785658228184424664186958) (lf 141304358969537)) (node (node (lf 12416393353) (lf 6641539521041959993372) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504349) (lf 1112519964743286878) (lf 33539064504349) (lf 33539064504349)) (lf 131407277777095) (lf 3522871)) (node (node (lf 122606218043535) (lf 9150611968144450551838) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728417) (lf 8781695091172493295628) (lf 141300197728417) (lf 141300197728417)) (lf 140203773452463) (lf 3391859))) (node (node (node (lf 13221568645) (lf 864793392365174842) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 9298023806540972556346) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8120885273) (lf 130854501072956) (lf 8120885273) (lf 8120885273)) (lf 114852675792889672121417788)) (node (node (lf 1319049) (lf 6641602569237720039448) (lf 1319049) (lf 1319049)) (node (lf 1515671) (lf 693632415926796302) (lf 1515671) (lf 1515671)) (lf 6510338081) (lf 3293449)) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 122054918258696) (lf 106115557187765) (lf 106115557187765)) (lf 128108608659625) (lf 3342661)) (node (node (lf 53328528777241) (lf 136350717116456) (lf 53328528777241) (lf 53328528777241)) (node (lf 1459221259480481796) (lf 120955809267726) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2007251) (lf 85771235647516))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (node (lf 7315234853) (lf 9298276011418640646208) (lf 7315234853) (lf 7315234853)) (node (lf 14832853203) (lf 127558113624156) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345131196)) (node (node (lf 14295474329) (lf 8412526029114077249560) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 12617932860) (lf 8120639541) (lf 8120639541)) (lf 64328745951333) (lf 3277083)) (node (node (lf 10537361549) (lf 138548935098396) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401697948) (lf 8781343810401557757964) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16040943843) (lf 3227993)) (node (node (lf 12953329817) (lf 6862999537914772619308) (lf 12953329817) (lf 12953329817)) (node (lf 876623) (lf 107762474844186) (lf 876623) (lf 876623)) (lf 8389566549) (lf 837755301926486044)))) (node (node (node (node (lf 548883) (lf 1144001176099864606) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 8486313017503677579310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698602707) (lf 122056528871456) (lf 14698602707) (lf 14698602707)) (lf 2023639)) (node (node (lf 756688309476966532) (lf 139651063988320) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049777679) (lf 963886874932985940) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510733455517) (lf 9445804930211334963268) (lf 121510733455517) (lf 121510733455517)) (lf 70927023808609)) (node (node (lf 14429642899) (lf 1026904284635856920) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393243) (lf 16577839214) (lf 138001394393243) (lf 138001394393243)) (lf 9003074085041039229092) (lf 3309867)) (node (node (lf 52228882915343) (lf 9150422816960100646942) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 140746884644876) (lf 12819226783) (lf 12819226783)) (lf 61030076833839) (lf 3178861))) (node (node (node (lf 1597587) (lf 864786795295408174) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 9150620984139798331438) (lf 57727112241161) (lf 57727112241161)) (node (lf 122609976631495) (lf 129753378816036) (lf 122609976631495) (lf 122609976631495)) (lf 17114816731)) (node (node (lf 1216014782356905990) (lf 6641539518842936737816) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363716799950966136882) (lf 806232303625043980) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 122610245099679) (lf 17249050817)) (node (node (lf 50029859676187) (lf 711654509474201628) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860061) (lf 84671522357256) (lf 68723570860061) (lf 68723570860061)) (lf 131407143297191) (lf 3309885)) (node (node (lf 8191210140627843104918) (lf 774711501327269928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231119008) (lf 8191048001141289992206) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1958121) (lf 3408249))) (node (node (node (lf 1351813) (lf 1135009370007896122) (lf 1351813) (lf 1351813)) (node (lf 7181033517) (lf 1026922976333529146) (lf 7181033517) (lf 7181033517)) (node (lf 8120967193) (lf 122058944790596) (lf 8120967193) (lf 8120967193)) (lf 139105067180253)) (node (node (lf 1237139) (lf 7822194189957278826520) (lf 1237139) (lf 1237139)) (node (lf 1466519) (lf 16577052686) (lf 1466519) (lf 1466519)) (lf 70925010313249) (lf 3244301)) (node (node (lf 33537051025421) (lf 6862999529118679597084) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 140746616209416) (lf 139100906021037) (lf 139100906021037)) (lf 15638241449) (lf 3260743)) (node (node (lf 10625756950164884652056) (lf 1026913080728879144) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1026937276495052932) (lf 130851414065166) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023635) (lf 774702708119928856))) (node (node (node (lf 10134610055) (lf 16644137080) (lf 10134610055) (lf 10134610055)) (node (lf 33538124849165) (lf 139652204838996) (lf 33538124849165) (lf 33538124849165)) (node (lf 16846151899) (lf 127558247841886) (lf 16846151899) (lf 16846151899)) (lf 9445872510601273245884)) (node (node (lf 14295474309) (lf 7896044216647034552344) (lf 14295474309) (lf 14295474309)) (node (lf 3825541145) (lf 13154312260) (lf 3825541145) (lf 3825541145)) (lf 59930162274341) (lf 3490077)) (node (node (lf 121506572230797) (lf 1035913683048071196) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 8117288045344570212364) (lf 1564735) (lf 1564735)) (lf 59930565189677) (lf 3244381)) (node (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 1486246157188972610) (lf 127553684439066) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16712114405) (lf 963856091493089308)))) (node (node (node (node (lf 1138821) (lf 11274838056) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9298023799943902789678) (lf 1368103) (lf 1368103)) (node (lf 6241820741) (lf 140748226822176) (lf 6241820741) (lf 6241820741)) (lf 9445854497302812360888)) (node (node (lf 1155085) (lf 1144050657881211000) (lf 1155085) (lf 1155085)) (node (lf 130854635823270) (lf 1144031961552781398) (lf 130854635823270) (lf 130854635823270)) (node (lf 138553297944732) (lf 8707908158857985982556) (lf 138553297944732) (lf 138553297944732)) (lf 70926889590849)) (node (node (lf 7895918115861830975622) (lf 8486529178191163850776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 17181892736) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9003074085041038983332) (lf 3391797)) (node (node (lf 105014166282395) (lf 125354929586206) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567457) (lf 8781532961585907662860) (lf 70922862567457) (lf 70922862567457)) (lf 13503584176538449985582) (lf 3309933))) (node (node (node (lf 872488965) (lf 107214061436974) (lf 872488965) (lf 872488965)) (node (lf 89464347826474012186542088) (lf 837768493180338228) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1108003719927611542) (lf 8781641061171104284708) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9372081034554964132026)) (node (node (lf 10671480967) (lf 8486213926217247342616) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 16577036300) (lf 134702591025317) (lf 134702591025317)) (lf 122610177982622) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 6641584557038233780252) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221912093) (lf 7305631303900850290696) (lf 35738221912093) (lf 35738221912093)) (lf 1908841) (lf 3440961)) (node (node (lf 1318945) (lf 9150368779262130241576) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 8117288046444081840142) (lf 680003) (lf 680003)) (lf 2105577) (lf 3391869))) (node (node (node (lf 1006706695) (lf 963875882702389312) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577880981538) (lf 117660629778496) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1549304248956256280) (lf 140750642741316) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224719037)) (node (node (lf 14161240211) (lf 9150359763266782461976) (lf 14161240211) (lf 14161240211)) (node (lf 1368215) (lf 16577151002) (lf 1368215) (lf 1368215)) (lf 15504023779) (lf 3162383)) (node (node (lf 51129505521677) (lf 8486313007608072929308) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557073053) (lf 8781641045777941495816) (lf 106115557073053) (lf 106115557073053)) (lf 1925227) (lf 3195211)) (node (node (lf 10805829789) (lf 1144006672785342504) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512300269574) (lf 8117459183229922230286) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2056371) (lf 10201686040))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 139652339056726) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956933029675162) (lf 129757942218856) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358985951)) (node (node (lf 954848893111255172) (lf 9150422813661565763608) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622837) (lf 14765416540) (lf 16711622837) (lf 16711622837)) (lf 130307497681061) (lf 3211553)) (node (node (lf 121508719763613) (lf 9298194926834138529820) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228341807) (lf 6936714439023520940044) (lf 4228341807) (lf 4228341807)) (lf 13429788191944845590572) (lf 3162463)) (node (node (lf 55528357437477) (lf 9150422824656682041388) (lf 55528357437477) (lf 55528357437477)) (node (lf 1794187) (lf 8117414153830718210074) (lf 1794187) (lf 1794187)) (lf 16980549845) (lf 1134992877333479452))))) (node (node (node (node (node (lf 155653) (lf 13087522846) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 11543511084) (lf 125905424130211) (lf 125905424130211)) (node (lf 5302181903) (lf 9445804907121590779930) (lf 5302181903) (lf 5302181903)) (lf 9298276040562678857908)) (node (node (lf 1188972292462395396) (lf 1144031966183538774) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129754989961380) (lf 136354743648356) (lf 129754989961380) (lf 129754989961380)) (node (lf 68725987057693) (lf 140753461313646) (lf 68725987057693) (lf 68725987057693)) (lf 9445881521099734106302)) (node (node (lf 2080579607) (lf 136349643374616) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 15570108467) (lf 16711622825) (lf 16711622825)) (lf 134705812644005) (lf 3309861)) (node (node (lf 8117414157133615939724) (lf 6862999530218191224862) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575611) (lf 107761535320076) (lf 12953575611) (lf 12953575611)) (lf 130307900350637) (lf 3342687))) (node (node (node (lf 1204359) (lf 837764098019508268) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 139649654702126) (lf 11342766215) (lf 11342766215)) (node (lf 134705007206597) (lf 8781641058972081029152) (lf 134705007206597) (lf 134705007206597)) (lf 8389615723)) (node (node (lf 1206988891270258692) (lf 6862891440528599253016) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 483379) (lf 9150621013826612281444) (lf 483379) (lf 483379)) (lf 53332690001951) (lf 17249067261)) (node (node (lf 10268893321) (lf 9298275989428408090648) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 1071977669606621276) (lf 35738222026781) (lf 35738222026781)) (lf 131407277777123) (lf 3424567)) (node (node (lf 105014032031887) (lf 1116979577060327454) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664571351072) (lf 8707863078881247084556) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 17114718383) (lf 3285391))) (node (node (node (lf 4630814725) (lf 107214464090164) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 139650057355316) (lf 128105521160329) (lf 128105521160329)) (node (lf 5839167513) (lf 122058407919676) (lf 5839167513) (lf 5839167513)) (lf 68727329366109)) (node (node (lf 1319055) (lf 8486258962213521129496) (lf 1319055) (lf 1319055)) (node (lf 1515699) (lf 1071955127001006092) (lf 1515699) (lf 1515699)) (lf 70925010329693) (lf 3211529)) (node (node (lf 8043618172539944263818) (lf 9297915703657241051164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570810909) (lf 107761266884616) (lf 68723570810909) (lf 68723570810909)) (lf 1621353597059760168) (lf 3227973)) (node (node (lf 53328528793625) (lf 11275075624) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 103363622961166) (lf 1613893) (lf 1613893)) (lf 2023669) (lf 3408255))) (node (node (node (lf 2617368583) (lf 1135012668542779456) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1116998268757999680) (lf 1417261) (lf 1417261)) (node (lf 6241869851) (lf 130855172161606) (lf 6241869851) (lf 6241869851)) (lf 139104664395965)) (node (node (lf 14295474323) (lf 6862999526919656341528) (lf 14295474323) (lf 14295474323)) (node (lf 4362543157) (lf 12013830180) (lf 4362543157) (lf 4362543157)) (lf 15772442787) (lf 3326223)) (node (node (lf 10805813403) (lf 9298023790048298139676) (lf 10805813403) (lf 10805813403)) (node (lf 139100905906333) (lf 7231817308207136849932) (lf 139100905906333) (lf 139100905906333)) (lf 16040960235) (lf 3162451)) (node (node (lf 10805813401) (lf 95669054717996) (lf 10805813401) (lf 10805813401)) (node (lf 126457193447558) (lf 6936696432321592819738) (lf 126457193447558) (lf 126457193447558)) (lf 2007157) (lf 1116999920173121560)))) (node (node (node (node (lf 286727) (lf 1116979578335592478) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 954857685445673004) (lf 125905424130181) (lf 125905424130181)) (node (lf 102157552558725185994768402) (lf 107762877497376) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2040055)) (node (node (lf 92919001325703) (lf 138547794247776) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (node (lf 12839492372788973043740) (lf 8781541999571487998020) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841401)) (node (node (lf 10268893319) (lf 9150539907251877609496) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 15839158380) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 130307497435301) (lf 3162411)) (node (node (lf 52229017165839) (lf 9297969747952281223198) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819325103) (lf 127552744914956) (lf 12819325103) (lf 12819325103)) (lf 16980484269) (lf 3457383))) (node (node (node (lf 1335435) (lf 1116999921515298860) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 1135002771931267118) (lf 15503515783) (lf 15503515783)) (node (lf 1098999269653364932) (lf 120957285662756) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599003)) (node (node (lf 774704907278172292) (lf 8486204919017992585240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466515) (lf 16577003528) (lf 1466515) (lf 1466515)) (lf 105784551419033653416149022) (lf 17249067201)) (node (node (lf 828750302635278472) (lf 6862900449926877265948) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 76974940848136) (lf 68723570860085) (lf 68723570860085)) (lf 131407277777063) (lf 3359035)) (node (node (lf 122608365592719) (lf 9150620975343705309214) (lf 122608365592719) (lf 122608365592719)) (node (lf 869299194305118368) (lf 9445804899425009385484) (lf 869299194305118368) (lf 869299194305118368)) (lf 1144045712696983726) (lf 3424627))) (node (node (node (lf 1155205) (lf 102263910301754) (lf 1155205) (lf 1155205)) (node (lf 1044936279962468488) (lf 12483035194) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8120967253) (lf 140750105870396) (lf 8120967253) (lf 8120967253)) (lf 114852675792886373586534460)) (node (node (lf 87970460827784) (lf 6862963498122637312024) (lf 87970460827784) (lf 87970460827784)) (node (lf 2023609) (lf 738668407637180430) (lf 2023609) (lf 2023609)) (lf 70925010329633) (lf 3326217)) (node (node (lf 18143888236557) (lf 94568469331996) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472891) (lf 127552476479496) (lf 139101174472891) (lf 139101174472891)) (lf 16712016103) (lf 3162439)) (node (node (lf 53330676293661) (lf 138549740404776) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940565910645915652) (lf 122055320911886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2007219) (lf 102263910064186))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 9372062987713613070400) (lf 4094009357) (lf 4094009357)) (node (lf 16846135515) (lf 129757136912476) (lf 16846135515) (lf 16846135515)) (lf 9445872513900345000124)) (node (node (lf 12147957893) (lf 8486313005409049673752) (lf 12147957893) (lf 12147957893)) (node (lf 4362543145) (lf 16577429564) (lf 4362543145) (lf 4362543145)) (lf 59930430971973) (lf 3293467)) (node (node (lf 12684861595) (lf 139648446742556) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401632412) (lf 87970325725196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16846282987) (lf 3277145)) (node (node (lf 1335331) (lf 7084360466799689891884) (lf 1335331) (lf 1335331)) (node (lf 745539) (lf 108861986488346) (lf 745539) (lf 745539)) (lf 8389566517) (lf 864776899690758172)))) (node (node (node (node (lf 548899) (lf 1144021518340046878) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 837765194645454894) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 127554087092256) (lf 14430134419) (lf 14430134419)) (lf 8658034793)) (node (node (lf 1155211) (lf 1117019164512288870) (lf 1155211) (lf 1155211)) (node (lf 11142328850567594819598) (lf 9150548947436481200212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 139103053717661) (lf 8781641079862801956934) (lf 139103053717661) (lf 139103053717661)) (lf 70927023808577)) (node (node (lf 10671546503) (lf 1116976278525444120) (lf 10671546503) (lf 10671546503)) (node (lf 855787295844221082) (lf 17180917811) (lf 855787295844221082) (lf 855787295844221082)) (lf 8707908163813707907236) (lf 3326251)) (node (node (lf 86441664369572614550798358) (lf 864777996316704798) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 7231970430594467725324) (lf 17114325167) (lf 17114325167)) (lf 69826438324271) (lf 3195245))) (node (node (node (lf 1597603) (lf 11678081070) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 9298194936729743179822) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609976533143) (lf 130852890460196) (lf 122609976533143) (lf 122609976533143)) (lf 17114816699)) (node (node (lf 1216014783430647814) (lf 7084261376612771282968) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11363716797751741530148) (lf 9395658764) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 140202699612319) (lf 17249018049)) (node (node (lf 50031738724379) (lf 8412426952121298173980) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221977645) (lf 7231817306008113594376) (lf 35738221977645) (lf 35738221977645)) (lf 9076870068535266394310) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 9150359772062875484200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620096901280) (lf 87970459942926) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 2105583) (lf 3449251))) (node (node (node (lf 1613957) (lf 1144021520219095098) (lf 1613957) (lf 1613957)) (node (lf 7181017123) (lf 1035930175722487866) (lf 7181017123) (lf 7181017123)) (node (lf 1549304248956272724) (lf 127556503011396) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139105067180221)) (node (node (lf 1269907) (lf 7895981166252251250712) (lf 1269907) (lf 1269907)) (node (lf 1564839) (lf 990890333842407438) (lf 1564839) (lf 1564839)) (lf 8657838113) (lf 3260685)) (node (node (lf 51129237069837) (lf 7084360458003596869660) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138605) (lf 8781496930589865377800) (lf 106115557138605) (lf 106115557138605)) (lf 136904835899561) (lf 3293511)) (node (node (lf 10625756967207516225564) (lf 1035920280117837864) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1026937276495052932) (lf 140747018862606) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023603) (lf 783709907374686232))) (node (node (node (lf 11208351879) (lf 16644595832) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 14362083414) (lf 59927477723173) (lf 59927477723173)) (node (lf 14967070875) (lf 129757271130206) (lf 14967070875) (lf 14967070875)) (lf 70927023726687)) (node (node (lf 14295670941) (lf 837753100017549336) (lf 14295670941) (lf 14295670941)) (node (lf 8120639513) (lf 16577495108) (lf 8120639513) (lf 8120639513)) (lf 128108474425541) (lf 3440927)) (node (node (lf 121508719730843) (lf 1116978477548699676) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 8707583855704349605900) (lf 4362592303) (lf 4362592303)) (lf 1639378441399517284) (lf 3277149)) (node (node (lf 1017911383462019235) (lf 7822257251347178405932) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794243) (lf 129752707727386) (lf 1794243) (lf 1794243)) (lf 16712114389) (lf 85771235885084)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 11677728814) (lf 3154452519) (lf 3154452519)) (node (lf 12544308438262509879364) (lf 8117414157129253093408) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153058410315284664)) (node (node (lf 1206988891270258692) (lf 1144052856904466556) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130853629116558) (lf 1117019159478976608) (lf 130853629116558) (lf 130853629116558)) (node (lf 1135028616763703452) (lf 9445804944504986124382) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889394241)) (node (node (lf 1253401) (lf 9150611964845915668504) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078618) (lf 1071964475467087940) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1892455) (lf 3473717)) (node (node (lf 122606352326811) (lf 136350046027806) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705601592) (lf 8191246158425383026700) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040943847) (lf 3342701))) (node (node (node (lf 2483101701) (lf 1116999921649516590) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 9150422829054728552500) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108007568553853078) (lf 8781650068370359042084) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 11745353871) (lf 9297870665461944008728) (lf 11745353871) (lf 11745353871)) (node (lf 12685058213) (lf 846775145632071692) (lf 12685058213) (lf 12685058213)) (lf 139652943790238) (lf 3318163)) (node (node (lf 10404369013426501156891) (lf 92369446043676) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311917) (lf 8191075019440519381000) (lf 68723839311917) (lf 68723839311917)) (lf 66527500755045) (lf 3522881)) (node (node (lf 18144022470681) (lf 8486313014205142695976) (lf 18144022470681) (lf 18144022470681)) (node (lf 1614019) (lf 90169483231246) (lf 1614019) (lf 1614019)) (lf 140753462198504) (lf 3416479))) (node (node (node (lf 1543577607) (lf 105562445185088) (lf 1543577607) (lf 1543577607)) (node (lf 1342130966160048162) (lf 12885688384) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794139) (lf 120959567364166) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 10537345171) (lf 9297933715856727310360) (lf 10537345171) (lf 10537345171)) (node (lf 2023591) (lf 846761400327438362) (lf 2023591) (lf 2023591)) (lf 15772459235) (lf 3211535)) (node (node (lf 51131384602653) (lf 9297969746852769595420) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472877) (lf 8781650052977196253192) (lf 139101174472877) (lf 139101174472877)) (lf 7449976939) (lf 3244363)) (node (node (lf 106113677910173) (lf 9150620980841263448104) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 8191246159524894654478) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1859795) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 963886881576763476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 16643981408) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810525) (lf 130857453863016) (lf 1810525) (lf 1810525)) (lf 141304358887647)) (node (node (lf 954862087519273106) (lf 9297996766251510611992) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12953526441) (lf 16577691740) (lf 12953526441) (lf 12953526441)) (lf 125909316706469) (lf 3244321)) (node (node (lf 12684861581) (lf 756691605259616286) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 8560027917512914272268) (lf 4228341791) (lf 4228341791)) (lf 1639378441399468076) (lf 3211615)) (node (node (lf 55528894308389) (lf 9297996777246626889772) (lf 55528894308389) (lf 55528894308389)) (node (lf 1925259) (lf 8560136011600552755226) (lf 1925259) (lf 1925259)) (lf 16980549813) (lf 1144000076588236828))))) (node (node (node (node (node (lf 286725) (lf 963857191004717086) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 136350985551916) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449862223) (lf 90170691190816) (lf 7449862223) (lf 7449862223)) (lf 991351)) (node (node (lf 9740061028098481635332) (lf 126456924258400) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129753983254668) (lf 139653278580836) (lf 129753983254668) (lf 129753983254668)) (node (lf 12839492374438441861204) (lf 8781532987974186729532) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099733975230)) (node (node (lf 5838725143) (lf 139648178307096) (lf 5838725143) (lf 5838725143)) (node (lf 16711622809) (lf 15570722920) (lf 16711622809) (lf 16711622809)) (lf 128108474179749) (lf 3326245)) (node (node (lf 1302559) (lf 810734800788160542) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 108861046964236) (lf 12953575599) (lf 12953575599)) (lf 139104127639725) (lf 3514795))) (node (node (node (lf 1335431) (lf 94567328907308) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 1026916379263762478) (lf 15503532199) (lf 15503532199)) (node (lf 14832804037) (lf 103365099356196) (lf 14832804037) (lf 14832804037)) (lf 8389615675)) (node (node (lf 10537246853) (lf 7084252369413516525592) (lf 10537246853) (lf 10537246853)) (node (lf 1482931) (lf 9298276032309361573990) (lf 1482931) (lf 1482931)) (lf 69825498701903) (lf 141304359002305)) (node (node (lf 10805780617) (lf 9372062965723380514840) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311931) (lf 1112519964609069148) (lf 68723839311931) (lf 68723839311931)) (lf 128108608643271) (lf 3473719)) (node (node (lf 122606218076303) (lf 1134993975838244894) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115691421857) (lf 8781650055176219508748) (lf 106115691421857) (lf 106115691421857)) (lf 131407411994799) (lf 3309935))) (node (node (node (lf 1122437) (lf 1116999922052169780) (lf 1122437) (lf 1122437)) (node (lf 828755251310133384) (lf 9150620987438333214772) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8120967255) (lf 127555966140476) (lf 8120967255) (lf 8120967255)) (lf 68726792364093)) (node (node (lf 1155209) (lf 9150341748868272947224) (lf 1155209) (lf 1155209)) (node (lf 1564857) (lf 1112519959240359948) (lf 1564857) (lf 1564857)) (lf 53332690051105) (lf 3227913)) (node (node (lf 8043618171440365453450) (lf 6641602571436743295004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 108860778528776) (lf 68723570745373) (lf 68723570745373)) (lf 1621361843598295080) (lf 3260741)) (node (node (lf 53330676293663) (lf 125355600674856) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459221260487139394) (lf 107761669537806) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 2056437) (lf 3539327))) (node (node (node (lf 4764852231) (lf 1144019867797536832) (lf 4764852231) (lf 4764852231)) (node (lf 4094009381) (lf 1135012667535917120) (lf 4094009381) (lf 4094009381)) (node (lf 6376087579) (lf 140750776959046) (lf 6376087579) (lf 6376087579)) (lf 139104127525053)) (node (node (lf 10537345157) (lf 7896017195049270280216) (lf 10537345157) (lf 10537345157)) (node (lf 3825639465) (lf 11006828580) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 3162395)) (node (node (lf 103914654638235) (lf 126454307012636) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084401006900703232156) (lf 7305604284502109274124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15906726115) (lf 3490133)) (node (node (lf 106113677893785) (lf 783720899605282860) (lf 106113677893785) (lf 106113677893785)) (node (lf 1035945575395639430) (lf 90170288537626) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389599349) (lf 1134990678310223896)))) (node (node (node (node (lf 548871) (lf 1116999920575774750) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 9150539918246993887276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430150867) (lf 108862389141536) (lf 14430150867) (lf 14430150867)) (lf 2089207)) (node (node (lf 10268778629) (lf 138551552344160) (lf 10268778629) (lf 10268778629)) (node (lf 3154436111) (lf 139654620758136) (lf 3154436111) (lf 3154436111)) (node (lf 12839492374438441811996) (lf 8781641078763290329156) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023841377)) (node (node (lf 14429659287) (lf 963853889584152600) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 16577822828) (lf 105016045559963) (lf 105016045559963)) (lf 134705543946405) (lf 3195179)) (node (node (lf 17044242358287) (lf 102265185058846) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 129751768203276) (lf 12819325087) (lf 12819325087)) (lf 1135037413930598572) (lf 3539303))) (node (node (node (lf 1597579) (lf 1144021519279570988) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1144009971320225838) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 122056797306916) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 1171471) (lf 6198817661073102192664) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1112519958971924488) (lf 1482805) (lf 1482805)) (lf 105785658228184424664121374) (lf 17249050873)) (node (node (lf 17044376608787) (lf 7084261378811794538524) (lf 17044376608787) (lf 17044376608787)) (node (lf 33539064438813) (lf 8781280757807751200776) (lf 33539064438813) (lf 33539064438813)) (lf 128108608413863) (lf 3440955)) (node (node (lf 7010483411371519295630) (lf 9298194927933650157598) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1153027620231151800) (lf 84671925010446) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040960233) (lf 3539315))) (node (node (node (lf 11074117765) (lf 107214866743354) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 136351925076026) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510256153) (lf 108864805060676) (lf 6510256153) (lf 6510256153)) (lf 141304224768221)) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 738668412200583182) (lf 1564851) (lf 1564851)) (lf 8657838173) (lf 3178765)) (node (node (lf 33537319477275) (lf 6862972507520915324956) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665325) (lf 129751499767816) (lf 103916399665325) (lf 103916399665325)) (lf 15638257833) (lf 3211591)) (node (node (lf 53330676293657) (lf 139649252048936) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561454579844) (lf 127552879132686) (lf 116561454579844) (lf 116561454579844)) (lf 2056439) (lf 702645114081869848))) (node (node (node (lf 11208302727) (lf 1138784) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 9372081002112122585152) (lf 7315365933) (lf 7315365933)) (node (lf 14832853147) (lf 130856648556636) (lf 14832853147) (lf 14832853147)) (lf 9445872513899808129212)) (node (node (lf 14295441541) (lf 9150395792063801491480) (lf 14295441541) (lf 14295441541)) (node (lf 4362543129) (lf 13153894451) (lf 4362543129) (lf 4362543129)) (lf 59930430971941) (lf 3326235)) (node (node (lf 14832345243) (lf 8412679153700431380508) (lf 14832345243) (lf 14832345243)) (node (lf 9298010295745849426076) (lf 6936696424625011425292) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1126030764565946594) (lf 3178845)) (node (node (lf 303139) (lf 9297969755648862617644) (lf 303139) (lf 303139)) (node (lf 876611) (lf 120956614574106) (lf 876611) (lf 876611)) (lf 7852564533) (lf 10470121500)))) (node (node (node (node (lf 9518817198302440767492) (lf 783718703467708456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 9150422825756193669166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8043744303020015894674) (lf 129753110380576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 113643749955258445950943288)) (node (node (lf 1171595) (lf 1135043458626453624) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 1117009263874277460) (lf 131404458745999) (lf 131404458745999)) (node (lf 138553297944788) (lf 8781650087062056714310) (lf 138553297944788) (lf 138553297944788)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 1134990677303361560) (lf 14429708439) (lf 14429708439)) (node (lf 1126004373065261234) (lf 17181335680) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9003056068993060733092) (lf 3440943)) (node (node (lf 86441664369572064459407374) (lf 117658348077086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 8560136003903971360780) (lf 17114325151) (lf 17114325151)) (lf 13503584176538450182222) (lf 3244397))) (node (node (node (lf 7158066364012550996100) (lf 13087653934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 7084387492795500675124) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951430) (lf 140748495257636) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846250171)) (node (node (lf 1216014783430770703) (lf 711652310450946072) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685090997) (lf 12013633548) (lf 12685090997) (lf 12685090997)) (lf 140202699579551) (lf 1157564759124410560)) (node (node (lf 50031738740763) (lf 9150296715071022415900) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738221977629) (lf 8781343808202534502408) (lf 35738221977629) (lf 35738221977629)) (lf 9076870068535266394278) (lf 3375425)) (node (node (lf 8191210140627843072142) (lf 9297933724652820332584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 7231844330904412749838) (lf 565315) (lf 565315)) (lf 1941737) (lf 3187075))) (node (node (node (lf 13221798021) (lf 12886040640) (lf 13221798021) (lf 13221798021)) (node (lf 7181131821) (lf 9150611983537613340730) (lf 7181131821) (lf 7181131821)) (node (lf 1549291054145634328) (lf 129755526299716) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 139105067049149)) (node (node (lf 1728659) (lf 774702705234247704) (lf 1728659) (lf 1728659)) (node (lf 1564823) (lf 1112510063769780238) (lf 1564823) (lf 1564823)) (lf 6913040483) (lf 3293453)) (node (node (lf 51131384569883) (lf 7896017197248293535772) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557138589) (lf 8781532959386884407304) (lf 106115557138589) (lf 106115557138589)) (lf 16712016041) (lf 3342663)) (node (node (lf 10625756967207516225560) (lf 1116985074618466344) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1630279) (lf 7305793436785970806798) (lf 1630279) (lf 1630279)) (lf 2056419) (lf 878304192119652376))) (node (node (node (lf 13355835527) (lf 16912572540) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 126458199326806) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569883) (lf 130856782774366) (lf 14698569883) (lf 14698569883)) (lf 115457138711704186634747998)) (node (node (lf 14295670917) (lf 8412553050711841521688) (lf 14295670917) (lf 14295670917)) (node (lf 12953526453) (lf 13289021510) (lf 12953526453) (lf 12953526453)) (lf 128108474425509) (lf 3490079)) (node (node (lf 12684894365) (lf 8486529180390187106332) (lf 12684894365) (lf 12684894365)) (node (lf 4362592287) (lf 9445453618654073847820) (lf 4362592287) (lf 4362592287)) (lf 1639370194860933164) (lf 3293533)) (node (node (lf 1351717) (lf 837764095133827116) (lf 1351717) (lf 1351717)) (node (lf 1925315) (lf 130852219371546) (lf 1925315) (lf 1925315)) (lf 16712114357) (lf 107212853477404)))) (node (node (node (node (lf 1335429) (lf 107213658783784) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 125356003328046) (lf 6912548903) (lf 6912548903)) (node (lf 121510330785989) (lf 8781496943784004911136) (lf 121510330785989) (lf 121510330785989)) (lf 1121531563521933496)) (node (node (lf 147336437276676) (lf 5829873772398985314328) (lf 147336437276676) (lf 147336437276676)) (node (lf 130854635823246) (lf 1135043453861691488) (lf 130854635823246) (lf 130854635823246)) (node (lf 138553297895580) (lf 9445795942803289505896) (lf 138553297895580) (lf 138553297895580)) (lf 70926620958785)) (node (node (lf 18143619768329) (lf 9298185917435860516888) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548349) (lf 1112519962998456388) (lf 1548349) (lf 1548349)) (lf 61029942616135) (lf 3506485)) (node (node (lf 122608365609119) (lf 139648580960286) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268288241696) (lf 8707754992490189996044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17114718443) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1135002772938129454) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 9297996781644673400884) (lf 101716168319113) (lf 101716168319113)) (node (lf 9076798001593970114710) (lf 107764756545596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889492573)) (node (node (lf 783713206178758790) (lf 6641584554839210524696) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 1112497969007476748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 139652943757470) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 756690505747988508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311901) (lf 8560009900915381501960) (lf 68723839311901) (lf 68723839311901)) (lf 57731273498665) (lf 3547567)) (node (node (lf 35736342749213) (lf 9150395800859894513704) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630403) (lf 7305649321597894688782) (lf 1630403) (lf 1630403)) (lf 1007733) (lf 3539325))) (node (node (node (lf 2617319431) (lf 107215269396544) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965370924) (lf 136352327729216) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6376104027) (lf 122059079008326) (lf 6376104027) (lf 6376104027)) (lf 141304224522429)) (node (node (lf 12147957907) (lf 6862972505321892069400) (lf 12147957907) (lf 12147957907)) (node (lf 2023575) (lf 12013797408) (lf 2023575) (lf 2023575)) (lf 15369789603) (lf 3244303)) (node (node (lf 51131384569869) (lf 7084387479601361141788) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472861) (lf 9445804897225986129928) (lf 139101174472861) (lf 139101174472861)) (lf 893035) (lf 3260747)) (node (node (lf 10805829785) (lf 9298275998224501112872) (lf 10805829785) (lf 10805829785)) (node (lf 127008023044231) (lf 8560289127390813863950) (lf 127008023044231) (lf 127008023044231)) (lf 1859763) (lf 954870333587488792))) (node (node (node (lf 1122313) (lf 116561319559252) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 16912449632) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725987057755) (lf 140753058660456) (lf 68725987057755) (lf 68725987057755)) (lf 141304358756543)) (node (node (lf 954862087250788484) (lf 864774697781821464) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526425) (lf 14898937907) (lf 12953526425) (lf 12953526425)) (lf 130307766132933) (lf 3277089)) (node (node (lf 14832345229) (lf 9150341752166807830558) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 8707601870102859120652) (lf 8523341883) (lf 8523341883)) (lf 15906726117) (lf 3244383)) (node (node (lf 88255274378863047984037892) (lf 105564659515436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128657491771530) (lf 8781532969282489057306) (lf 128657491771530) (lf 128657491771530)) (lf 16443547861) (lf 783713205909569566))))) (node (node (node (node (node (lf 548869) (lf 86870747512862) (lf 548869) (lf 548869)) (node (lf 95119098552453) (lf 138550008840236) (lf 95119098552453) (lf 95119098552453)) (node (lf 6375989263) (lf 8781388857392947822624) (lf 6375989263) (lf 6375989263)) (lf 1040503)) (node (node (lf 1188972293469052934) (lf 136348770959456) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 129754989961356) (lf 136354877866086) (lf 129754989961356) (lf 129754989961356)) (node (lf 12839366271999406669852) (lf 8191345264005464424508) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445881518900173848766)) (node (node (lf 10268893331) (lf 7896161310237346398232) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 15570231400) (lf 1531963) (lf 1531963)) (lf 134706081079493) (lf 3375401)) (node (node (lf 18144022454287) (lf 8412526032412612132894) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575583) (lf 120955675049996) (lf 12953575583) (lf 12953575583)) (lf 16980484325) (lf 3359079))) (node (node (node (lf 1597575) (lf 107213927219244) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1035923578652721198) (lf 15503515811) (lf 15503515811)) (node (lf 16443482325) (lf 107763145932836) (lf 16443482325) (lf 16443482325)) (lf 17114833147)) (node (node (lf 11610988677) (lf 702645111196188696) (lf 11610988677) (lf 11610988677)) (node (lf 1532083) (lf 9372081032898448162936) (lf 1532083) (lf 1532083)) (lf 69825498701855) (lf 17249067257)) (node (node (lf 12416458905) (lf 9372080980121890029592) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504365) (lf 1071978769118249054) (lf 33539064504365) (lf 33539064504365)) (lf 128108608643239) (lf 3506487)) (node (node (lf 122608365592731) (lf 1144001175227203614) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197744829) (lf 8707908114877520871436) (lf 141300197744829) (lf 141300197744829)) (lf 140203773485231) (lf 3482023))) (node (node (node (lf 11074084997) (lf 1144021519816441908) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 864793389479493690) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510272537) (lf 129754989428796) (lf 6510272537) (lf 6510272537)) (lf 114852675792889672658288700)) (node (node (lf 1319053) (lf 6420241640352802766872) (lf 1319053) (lf 1319053)) (node (lf 1515687) (lf 693632411363393550) (lf 1515687) (lf 1515687)) (lf 8657838175) (lf 3260681)) (node (node (lf 8043618172539877081226) (lf 6862963500321660567580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 95509714830349899919622172) (lf 120955406614536) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15638257893) (lf 3293509)) (node (node (lf 35736342732825) (lf 126455112319016) (lf 35736342732825) (lf 35736342732825)) (node (lf 1459212463387459588) (lf 108861181181966) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2007267) (lf 3277185))) (node (node (node (lf 4764917767) (lf 14228217940) (lf 4764917767) (lf 4764917767)) (node (lf 3020201997) (lf 1144019866924875840) (lf 3020201997) (lf 3020201997)) (node (lf 14967087323) (lf 122060555403356) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345131228)) (node (node (lf 12147990681) (lf 810731502253277208) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 16577232932) (lf 3825639449) (lf 3825639449)) (lf 1876069) (lf 3195163)) (node (node (lf 121506840682651) (lf 136349911810076) (lf 121506840682651) (lf 121506840682651)) (node (lf 9298023808194401697964) (lf 8191048000041778364428) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16846266603) (lf 3211609)) (node (node (lf 12953329821) (lf 9297942734051098345516) (lf 12953329821) (lf 12953329821)) (node (lf 745551) (lf 103364428267546) (lf 745551) (lf 745551)) (lf 8121131061) (lf 783712106397941788)))) (node (node (node (node (lf 286739) (lf 1134993976845107230) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 1116987273641721900) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14698586323) (lf 120957017227296) (lf 14698586323) (lf 14698586323)) (lf 2023655)) (node (node (lf 11342651529) (lf 139647305891936) (lf 11342651529) (lf 11342651529)) (node (lf 7449468943) (lf 139654889193596) (lf 7449468943) (lf 7449468943)) (node (lf 139103053766869) (lf 8781650085962545086532) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841345)) (node (node (lf 10671546515) (lf 9150548914451132366872) (lf 10671546515) (lf 10671546515)) (node (lf 138001528627387) (lf 15973376110) (lf 138001528627387) (lf 138001528627387)) (lf 9003074085041039229124) (lf 3260715)) (node (node (lf 34636696870927) (lf 8412553054010376405022) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 130851279847436) (lf 17114325179) (lf 17114325179)) (lf 1957999) (lf 3309929))) (node (node (node (lf 1335443) (lf 837765197531136046) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 8486529190285791756334) (lf 1384489) (lf 1384489)) (node (lf 6376054855) (lf 127554355527716) (lf 6376054855) (lf 6376054855)) (lf 17114816747)) (node (node (lf 43433863667727) (lf 6346391613663047041048) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 806229005090111500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699612375) (lf 141304224751809)) (node (node (lf 32437673631771) (lf 86871887822876) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860077) (lf 78074452492296) (lf 68723570860077) (lf 68723570860077)) (lf 131407143526599) (lf 3506491)) (node (node (lf 8191075032088930599054) (lf 9298275992726942973982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027620231151776) (lf 7305604285601620901902) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1958125) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1116999922454822970) (lf 13221601413) (lf 13221601413)) (node (lf 3959808045) (lf 139650460008506) (lf 3959808045) (lf 3959808045)) (node (lf 8120868889) (lf 120959433146436) (lf 8120868889) (lf 8120868889)) (lf 141304224768189)) (node (node (lf 5570256915) (lf 94568200896536) (lf 5570256915) (lf 5570256915)) (node (lf 1466535) (lf 12013649934) (lf 1466535) (lf 1466535)) (lf 6510321697) (lf 3195149)) (node (node (lf 51129505521691) (lf 7084333436405832597532) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021045) (lf 130851011411976) (lf 139100906021045) (lf 139100906021045)) (lf 16712016101) (lf 3227975)) (node (node (lf 10625612834976808796184) (lf 954855486422417448) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 125357547602052) (lf 129751902421006) (lf 125357547602052) (lf 125357547602052)) (lf 2023651) (lf 711652313336627224))) (node (node (node (lf 13355786375) (lf 1597536) (lf 13355786375) (lf 13355786375)) (node (lf 7315234829) (lf 136353669906516) (lf 7315234829) (lf 7315234829)) (node (lf 14967070931) (lf 140752253354076) (lf 14967070931) (lf 14967070931)) (lf 9335178535360133824700)) (node (node (lf 14295670937) (lf 7084387477402337886232) (lf 14295670937) (lf 14295670937)) (node (lf 8120705081) (lf 13154803780) (lf 8120705081) (lf 8120705081)) (lf 57731139018789) (lf 3375389)) (node (node (lf 103914386186381) (lf 1026906483659112476) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808193998979228) (lf 7231844329804901122060) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1941613) (lf 3195229)) (node (node (lf 11208532131) (lf 7084387488397454164012) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 122056126218266) (lf 876635) (lf 876635)) (lf 16980582645) (lf 13087506460)))) (node (node (node (node (lf 1106053) (lf 11275427880) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 7822284274044454305838) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1744981) (lf 130852622024736) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 1269899) (lf 1144050654123114616) (lf 1269899) (lf 1269899)) (node (lf 104465350049934) (lf 1117010363385905238) (lf 104465350049934) (lf 104465350049934)) (node (lf 121510666338460) (lf 8781650099156684619868) (lf 121510666338460) (lf 121510666338460)) (lf 70926889590881)) (node (node (lf 14429642887) (lf 1143997876692320280) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 17180917879) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 88521357615255) (lf 10603986974) (lf 88521357615255) (lf 88521357615255)) (node (lf 1581121) (lf 8781496932788888633356) (lf 1581121) (lf 1581121)) (lf 13503516619794991923246) (lf 3260781))) (node (node (node (lf 1089541) (lf 95666840535086) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440740) (lf 102266661453876) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1108007568553951382) (lf 8781532974780047196196) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846119099)) (node (node (lf 9961593105864873598982) (lf 8412426949922274918424) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416622757) (lf 9396215820) (lf 12416622757) (lf 12416622757)) (lf 139652943790294) (lf 3162371)) (node (node (lf 10404224882845128286226) (lf 9297870667660967264284) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311925) (lf 87970057289736) (lf 68723839311925) (lf 68723839311925)) (lf 9076870067985174806694) (lf 3408193)) (node (node (lf 8191210140077751713934) (lf 6641611585233067819048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 7305631307199385174030) (lf 581699) (lf 581699)) (lf 2105581) (lf 3219847))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (node (lf 7181131823) (lf 9150620990736868098106) (lf 7181131823) (lf 7181131823)) (node (lf 12691900407449786155032) (lf 130855037943876) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 141304224719069)) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 12013748250) (lf 2023615) (lf 2023615)) (lf 7181492323) (lf 3326221)) (node (node (lf 33537319477261) (lf 810733701276532764) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 8781541966586139164680) (lf 139101174472885) (lf 139101174472885)) (lf 1117020816129425576) (lf 3162443)) (node (node (lf 10625756967207516209176) (lf 1134999473396383784) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12027736550504854511682) (lf 8707745986390446866446) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2056403) (lf 864774700667502616))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 136353804124246) (lf 59927477723149) (lf 59927477723149)) (node (lf 16846119067) (lf 140752387571806) (lf 16846119067) (lf 16846119067)) (lf 115457138711704186634616894)) (node (node (lf 810733705035399300) (lf 8486340027006813945880) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416622745) (lf 16577511494) (lf 12416622745) (lf 12416622745)) (lf 130307497681093) (lf 3178785)) (node (node (lf 14832378013) (lf 9150620974244193681436) (lf 14832378013) (lf 14832378013)) (node (lf 8523358271) (lf 90169349013516) (lf 8523358271) (lf 8523358271)) (lf 1639378441399517228) (lf 3342685)) (node (node (lf 29140078370853) (lf 8412553061706957799468) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925339) (lf 140747824168986) (lf 1925339) (lf 1925339)) (lf 16980549861) (lf 1116999920441557020)))) (node (node (node (node (lf 1597573) (lf 1116999921246863400) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 126455514972206) (lf 6912598055) (lf 6912598055)) (node (lf 14832804051) (lf 8560172043696106668064) (lf 14832804051) (lf 14832804051)) (lf 1153058410315186360)) (node (node (lf 147337511018500) (lf 6198808653873847435288) (lf 147337511018500) (lf 147337511018500)) (node (lf 1071961176664227982) (lf 1144050653250650208) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1826911) (lf 14167680482238421467232)) (node (node (lf 2214797321) (lf 9150620972045170425880) (lf 2214797321) (lf 2214797321)) (node (lf 35738222026805) (lf 1112518863621029958) (lf 35738222026805) (lf 35738222026805)) (lf 108203214782563847118798886) (lf 3522869)) (node (node (lf 87421577519247) (lf 1026907583170740254) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705601568) (lf 8781541968785162420236) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 17114718439) (lf 3211631))) (node (node (node (lf 2483134469) (lf 1144009972192886830) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 9298023803242437673012) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510272597) (lf 108864268189756) (lf 6510272597) (lf 6510272597)) (lf 70926889492541)) (node (node (lf 1171597) (lf 6862945483724127797272) (lf 1171597) (lf 1171597)) (node (lf 516153) (lf 1112511163147206668) (lf 516153) (lf 516153)) (lf 1144036915530088606) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 8412471988117571960860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661785629) (lf 90169080578056) (lf 33538661785629) (lf 33538661785629)) (lf 66527500754985) (lf 3178821)) (node (node (lf 53328528793629) (lf 837761896110571560) (lf 53328528793629) (lf 53328528793629)) (node (lf 1728707) (lf 8191093037137563779086) (lf 1728707) (lf 1728707)) (lf 1007699) (lf 3359103))) (node (node (node (lf 4764803079) (lf 1116998270033264704) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965354530) (lf 138551351017536) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241869907) (lf 127556637229126) (lf 6241869907) (lf 6241869907)) (lf 139104664527069)) (node (node (lf 14295441555) (lf 783709904489005080) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361316282518) (lf 16577200160) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15772475619) (lf 3260687)) (node (node (lf 10478164998020239958042) (lf 9297996768450533867548) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100905971885) (lf 78074720927756) (lf 139100905971885) (lf 139100905971885)) (lf 909419) (lf 3293515)) (node (node (lf 106113677910169) (lf 9372062974519473537064) (lf 106113677910169) (lf 106113677910169)) (node (lf 126458200121538) (lf 9445777878926756741134) (lf 126458200121538) (lf 126458200121538)) (lf 1728691) (lf 83572212629528))) (node (node (node (lf 9740061028098481635332) (lf 1117009268907638868) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 17046683744) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725718605853) (lf 130857722298476) (lf 68725718605853) (lf 68725718605853)) (lf 140203773386943)) (node (node (lf 954862087519223940) (lf 117657945423896) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16711688377) (lf 14899634270) (lf 16711688377) (lf 16711688377)) (lf 130307766132901) (lf 3195173)) (node (node (lf 14832607389) (lf 7084324430306089467934) (lf 14832607389) (lf 14832607389)) (node (lf 4228243487) (lf 8781388846397831544844) (lf 4228243487) (lf 4228243487)) (lf 16980484331) (lf 3277151)) (node (node (lf 88255274414894044026257412) (lf 864785692898099244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6375989319) (lf 8781650062872800903194) (lf 6375989319) (lf 6375989319)) (lf 16443547829) (lf 864777999202385950))))))
set_option maxRecDepth 524288 in
private def p26066 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c5c88c19030e052c3e681b70ffa0a3c64147cd812e2fdc04a8bd3030e0a6c2d08d248f7f0e1468e4675870e0ec416481ac86e7329c3664361876a026e020809b01390d76206843883670ed404f809b878e018e36b87330e91018604b8bf701262e4458c80190052026c030814902a2052c0a98c4b183231bc332866303ba03dc640835f056a09bc30d8825105211443e84061830a02545e98b17162606cc0dc81e103b207743e687eb05da0d843db86db00c210241ae4061816202d4031806119e10dc60498b9107f201046778c5886c3025c5fb809317220fe436786e7013a000c020813918b2118c6778c6e8367026c0c281b306bb06dc64142098e9e1ebc36e41b3812602540658c1917a62e4401580190b1e1024147829b016a20dc3f386db0f6e1b3c696826304ce09ac61a8c4b06ba0d84418820d039a023c3e9409b812a2f4c58b809717ee0fe404982090366026c0ec8c19035e032c24f84b7022a06b41b8838d070e0e440db8c83051e20fc417883d106e20c43108677061207343df87d30f82023c39a881505d60e6a0dbc093172200b400c85af0b62320463e826f0aba028436a87810f3233542ba8c5909ce0f3a04dc209036602545e98b1707f21fec24c87f30ff2188463787f1022a06dc24f809b081219d43df87c1099e1cd460c81e103ba1fac3e6837705da0e8204dc20903661fec3f88115036e127c04b8bf707f21264637846301262e443fc86210f92061404a8bd3162e2c5404d83f10abe19d43df87c10e6a242c3f4813b071a1ba418981ad0f460c740dc81e10dbe1fac05a8373073d242e10487c901262e441fc849918de025c5fb8463012a2f4c04d83f1060e095c69584a5995602d20dbc09717ee0fe424c8c6f08c6024c5c882090fe61f240c2809517a631dc0db84a5071a0e4404d87e91a52095c1f847f18fe61fec1fc84b70fe2128463b4209812e2fdc0498b9107f2052469341b3896a02545e9802d004206cc2018208836712d40c280931722242c3da86cd0366001c04e490b812a2f4c01680210db202c4032820987c231920d9c0931722025c5fb809517a6061404d8395096a1c7c1fd802d005600640108d2b03b206cc0d680cb0592242c1d88d2d04c609bc133826b190230d4625858d06ce08240484d2d812602845c8409b8eae1d643ae87b50f6e1e8c36686db0dd202d405880010012026c12781369a57025c5fb809317220fe424c8c6f02a6118c05087e904aa0fc2694c09717ee024c5c883f90fce349e24c815318dd34960498b91012e2fdc0a5809517a600b401085af07c63204632826f1a47100c03280a1195602c2690c7c10e55347e0e287ce9a3707040e688068fcb222c0e687e48f631ec415845538c16154c30c46f385460dec097860505e6040c3794d178bee161c3334d13870e0ec2688c5f71a21338e0498d1299670bec432c3890759217e432885e8e0f08dc1608cb30e0d1bce0c982c119c61bca432cd1710c91c7e1c78d1a8d7b1af438f42b185420ac23d3c60d0c4e1a02384c7a70e11347604a83b1058e0a5a68dc0971a330a9c319831a911f024c1438093005600642c4821305012196432869d111d1ffe0e187fe9a2f1a44349885a9a2b189c3344d138b160a1a688c5870cd11ec638c87b09a1f04241ca81ac835f06bc16a81b29a1b074436787b70df1342e2ea8666896b0e5425a473b8d7a1cea25ac097012a045425a478b8f4e1e2a684c60b0bea0be430c47198f761c62390c6330d091afe35f872105811e1e3e087869a0f176416f4d058c4e178225ac4b5036d340e15282bc9a03099c1348b8c99ff30c41378b7699fb09bc2ae8576853b189c341429b85360b4c14e48d191b2112c468467188da0502336c6710b8a19b267dc2a70c5a0c6267cc611021a103421b4cf78baa144267ac2a7062533ce2fc866e99e30dcc1d0890d858232cc39a45198c162432289c60f044e138429a43b38a26171c28c43af87660b141d74caf995e1d5a677c17719db109424b4ceb8bfa143a0cec12b033a0b7a674ccd709d61e3e3a385430d771aec3c74ce799aa335c3cac7950e871ebc3a14ce585fe187a3b3c7410f6e1d9a38ac04f079d0a4e14982c10e2a338e3d98722912f0ef41f148878c160c0c30f485f912e221c34a885e849b093416a868699c317142eb842a921f0434095424d8c1a10dc2eb868084930924163824c9217042408384b907f200d2484c9091216243c21f891299bf0c1430f490d860a1872484c907121a11044844907888a112c4834cdd8452136429a4cdb8be2185a66cc7b50e15335e1da84eb007a0f2235cc09f0da21ae43a183c899ab13ac2ba4cd38da633463d18772999f0ed42788043079133362fb85e0999700ec119808299931aec3884cc7806600ac662c56307f907fe02183b5079207fc661c7470e071e04381470d8f6e1c32660c0b3194b32943864cbf88e60ff2380c03f0e02027a65ec05f010532ee2f7861a99730bf41d8474b8f6a1d2a65bc6ff0f6e1b0a65ac2c10e2e32ce3e0872099631c2c657c7b50d9932b603280b299571b34654c7b50db1329e3da86e4994b1edc36d4ca38f321e0436a470183fa1b443d78700994312042f4864681b7036c07280348417183c11282de8407080c1058034993f089429a451f821a10da103c4d50a3d080610082070069) (q (ReplayFast.packedGroup 6 0x3da6afc2570d850f4e02a84230a1a0f4a234c46b08d1357621783f107b21d643db874c8f4b1e043d2450189e614042f045998ce61662367c7b70d9d1ae6020827509e21ae2367c6cf1ab51c1e03587069ab709bc04f470780da0b7a178c6e901020bc43834d598f2a15d25cacb9309d62e526abc44301011b2e39986ca9aab184c53d4d538c8a12226a8c05f0dd1353e08f84cf03ad085e02f8d38841f085c00e820e88d311a42f04d4d801e04f26a5c7e90af11cf666486ea8e530b0439e87289a4f04ec373c7b70dcd1bf669386fc9a9300bc07e4c1b850e085a1e6c3bb07992f8e5f1814b02b22fe25f1cc1b02a62f8a6a3c6c31a8b1edc3674d43877601541e74d419a7a0272400c09710011dce3b987a30e892786233849693bb18c415e49d78c8a15da385c9dd13ae1a444f046f78dee1c2a69fc83d09310c5e153838d062d34f636787b71a771b0c69cc11f010134de26884889a6b178443383c107f934ce16382989a630adc1064d2f881a17823d4c7a90b8134ae695813c9a5b012c0b480d301fd1bd63c286f49a57003c12f4d29800a097a693c7a30d8d349602084eb0d71347e26784869a3b047c0434d1b831234562648089823e0742043c0890002021a687c41906c133c616a83aa91170eec44584949977108c20e886692170eec4854caf9946028a485c05307a5222e211841d10e910e625b8611022a10e237bc7b50e7d0c5615383148dcb1b943da86f690c7119c431488188ce126243ac86707f90d76308835c90cf15ac2b485e090c705f424c485f88ce05dc24c485b8516097242cc2b705bd215668a84ba907f05dc24b467f8cfe12ea41ec62d062920de1e085e08ec31d84385483185fa0eaa3ecc3bb0fb11b5e39986d6905f054405048298f461bf23b7c7b70edd20963088438902b3344244481188ce19ec25d480f88ce12ea405c5f90cd1201e0ad8488900b025c06986709003034c23981408fff00e404f47fd8c22183425f47fb8c22183425b47f9859e177429a478f8f1e0f22374c039010519663d186e88c9f193c32c85e08fe71f9404f47f18c8a09dc0ae8577194602823f5c5770fd31e643ba47e785560aa401a47e5994615da3efc029003602aa121c243025202423ecc053084a0f32103c21d040d1f5e65185748f331e043cc4721860204aa342c3f7097116762ce83fc869b044421b43138c1a0e3c39042bd8c1a1a12102c2a7069a0af41898051040a034c01a4675812e0a9c33a47c183da1c023dfc0b10f27020436cc6d90ec31ed4360474196d6054c607472b80b21bbe04f86cf0f6e1b0c04046c58dae1574399867d8ec20fc233ac38d0625186e305861a86170a8c312837b025e0c2c39587c10dde057a30fc30902a21fa21d0c083026b1ebc362402d805a04d40dc8097012a187c0d783a1100e1ac43df461f8126025406583f900320084358867509761f4c17e82fb012100b60168874826b00b409a8874896b1edc3c9418d812a1f9a09ac13510da21540e581cd0fb221c422587ed01d2219a09ac135037206343a084b50d5a018225ac68910be0f8e3058cba831b04d41fc84bb0742200209ac02d0372025c04a81350d46218c44581c50fca343c407413580c2134c436402d90da1efc09a863b03720fe404b802d004202540c681af0e8204240d682d705a619f41c384b70d6a16cc2dc861d0b92171c21c853507c5063640083f9074212ec0e286ab10a904d609a861f096a1f5c355818d0f7f134c030418d826a187c25a87d70e3e06e43ef884b100e0e840dd87f30fd619ec1d787bf03191fae04a871f10960a6c35583af031b0d640c647e7979a1f3e1478c7a8c3f21b43ec8135039a134c228844700c222043548858826b06e41fc8097012a04d425b81af0742201440384470f9d04d609a87e703720fe430f84bb0742201c3e786b308a2202a30fc097012a0e1c08a81ac826b18ec0dc83f9012e006401480950fae06bc3a084b70c22045409a86b50b7218742f985f501f904d6308802d0042018442f81350c3e172421c854b07c51f5e3eb885b1a361f7a3ebc7eb1a3e1f5a3f5c1cd0ffd1f9e0dc83f900c219d425d83a1100e1a3440847d387121aac1d847d185fe0ec22d4c5a916c21f360ac8bec8f970a8c097830a8f930a8c1854741812e0254388c2c9058a06b233ac097012a19d22d4c14b029e2e1a1d0c097012a0e845f7818717950e8604b80950312062c5d6437188ca064409c41b785aa0ec20c6c837049e209209ac61b10bd02be0f383ae80c306dc0c68177036e06341b8806107f2025c5fb809517a61f340c88c7709761c7c0498b91093204d4097815102621f2c6258665190209bc2ae809f0daa1b5c3c087330e221d8412e80af07e104d658c83f900c2025c5fb809517a61f340c88c770972063424b840d162a12ec24c86270bf2178431d81b706e21c7c0498b9107f600b401587e9013a0c2436a8c4b0f0219943cc8c8104de15742bc813509ce0a6c2d484e4831b025c5fb8093172231bc0a9818c851b1b6c12bc7b70e81063e3a58790826b1f243f387e9015e095c127813507e232bc050418d836e06e4030809517a62c5c04b8bf716260fe440087ed031e06340c881e303ce31dc3ec885509760bb41d087390f661c8c1608219051a20cc1c982968f9b018440041b780c202545e9809717ee) (ReplayFast.packedGroup 6 0xa62319c499092e17e431485e0871f18cc1c786829d070e340a24e819982361a73fc7690ea12436486839a9cfb11dc23a8e7b89ee141c2f04e7999a20fc273bcdbb1c4e39d637187769ce7361c6528cac9ce3061c4834e2f80b238ba68fc4191a3d138611384e103e5340e02284251aca03e407f85ff0252340a737c11508751d9e1e3876708a939b62328e6b880a1c923bec14b08ca0624255877b0efa1b9c3a7813900120f62734c4150bc1399e70380a29ccb056404d4e63883e3812730c44303a1397e0d481ab05bd397620988249b7713146dd4e5b82da396606981449caf393c10b4d91842e017c1ff842f1b2139561fe81451ca718d418a4e5188ce1252727c6c31a8a359a726c26f0dae027a725c1850179392606a84310829391e13785749c8b0b140d84e438312119409c40738abe096a038c07100e60b7a720c05508ee11d46bd83d09ae310046b84e3f9c0a0ff2372c463030e04e437281d09a7b016469e4e3d884235ea6d0c463030e368409c409b876e026a71dc867197d38e62ae826f04be32c40504e379a8e085a71acca5016938ce1de8cc49c6306140584e2f831613247138e2d83a220a436f4e2b8d8232a47134e2980f20b7a713c407031602c2712c0650806061c0a58e23816232ac04e4e21851e02d265fc097197d387e24d81450eb70e343ad4e1d846632f270dc11f1ad9386602084eb1c2f381c04e4e1584de1e12261c4c30909384e02580aa9c2309f402680aa85f317d417c4e0f8ce2051424c81990eb5026e20c809a9c1b101c0c880b49c1703dc30080f88c5b18b418b4e09813e381e03183c89c0b159c2b285e09c071c346c34e01885e0f626ffc2671b0f157c0f68d869bfb11a42f0856707f937ee16a829c9bf31d5c3bd4df787760ff26fac4010a3a0f6c3a68df38abe1d5a6f8c5db086d37be20387ba9bdb014c1e74dd9880e376217cc2f90c3537ae06a84149bb7142c6a141019bb6354207dc101003603ea6f4c267013d379e01c82331b66357c3744de58b020ff26f1c2670ffd378623a85e09bbf351c04f4ddd80a2084401780f89bb7351c3ff4db18db61b746a28257026a36c43ff4dd9832202c26ebc2671bab1ffc6e9c6cd1ba332a43c54dcf8a1635926e6c447090d1e8e36a86cd199232a43d14dcb801602ca6e4c6db1a8a02826e3c6cd0145371602a850b07a120f626c85348f17102441e47238f161c8a6e1ccb104b5370620684369b7f357c1e34dbd9ae61db26ddc45d090d366622e8d989b731b5c04e4db7878e36d63a5873e9b6713bc1e44db1808235440fc83c89b5f12ac3bf87509b5b1d346a2809c8cd717e43354dab8e961b026d4c03d0e86360a6d3c67b096d043e0878da5822600d26d1cca90161368632c86df0161367e05b8ca504b536760f6825a9b3714a41ef4d998982121a6cbc3cd1b2b17f42884d938db602ca6c8c6c10e960f626c7c7250f21362e6c5825a9b1b1db42434d8b8e2619f2291c1f10a4536260b18d689b0f0a3c12d4d858082360e20c83c69b0307bc01a4d7f884217826bec3ef09111ede0b187b69af713ec28685e09ac301446b04d79851e1e942cb4d73994e118c6b981389aef105c2434d75994e118c09e8d7380221c926b8c51d07b535be3d287529adb01640404d6b860e097a6b4c0d30281359e01c809c9acb014c21283d09a7f01041e34d25885e1ea2672c55d0e49241e02c80b0824f048409382de8a4713d429184e4907b01643e3c28f01651eee02c80b28f7301d405e47b781a603e23dac4bb0f6718cc1c7831486e306441b887af801202c23d6c02f01ed1eae29488968f5301941ec47a38166002c12d42f180720bc23cec2a71a7d1e3e1da878e833b04240ce4785876a3492379c1bb0de51ae61da86b88487011412142078c12081a126c60d049919de22889068a43182429043c7876a0f1a1e5c3b507950f161da83c487930ed41e446158c0a1852303c6070ced0f5e1db83d687b70edc1ed42af85420aba159c2a105650f661db83d88eb70a9c41e47338f661d6a35bc7b30d6d1c4e39987128e0b1ccc38246ed8e661bb2371c7330dc51d5e3db87568dff1edc37f47658f0a1d92378c7850de11e063dd87a88ef31eec3dc47318f021cc23b5c7a30f8d1da63d1876a8ec71ebc3b4474f8f5e1d3a205c7b508151c963da8724802b1ed400a475f8f6a1e723aec7b50ef117063d685c08eb71eac2e0440b8ec6102a1f8c75d07e11d663ad83f08eaf1d641f847278ebe0fc2392c75707e10b0639382c08e471c9416046b78e460b0200ac6b7002932b62018cac8aa701241e7434d88260d3214ec60d05390c0e181855299671aac6594671812e19c266fc60b19bd336e3058cda99bb182c6724c9f8c1e33720a1c097028504fe04b813e828b025c0a24147812e051a1efc3bd07bd02f604a80bc8d031834340431b854e0c6a18cc2a706311a0e30686828283025c0a04415877e1052055c09301551876305861c8c33182c30c46178c16185a343c60d0d0d14de30785368a67183c29947f98c1e327a29ac60f0a690f961de83e487c30ef41f044e5878213921e8c3bb07a10f3e1dd83ce83e70aa40f9451f8c22147a21ac611086910f6308843c886f184421b443b8c2210ea1e9c3bb07a5174e2e987f88e2b0eec38a4d63882e125a3bfc7a30efd358616f8127056e))) (q (q (ReplayFast.packedGroup 6 0x353634786078c42181a1c5c38b063500ae015801905f2221c109425999b2329c12e825907de35321b9c4091c6a361a09cc46302720dcc0504fa18cba1262727c03900b2393c041435f86be126a03fc13500fd21963a187588d530bfc35488649f3f17cc28c4f7b9ef612aa7cec6e30f053e6e1ac83ae9d4311747504f9982b202820c0c1811f1d3e5e33185e09f2b0c3414c4f3180b63cc27c9c07500693e460f6825e9e2b101c78a4f8f809a09e40554f8d826a34727c5c1f300693e260328d709aeb0c242af8d749f0f0fd401a4f8581a6362423a86711c1610ac07c4cad8eaa1b8c6564a1b851e286a7c1c69514b93e062668a7a804b009428988969c3b00ec70e43db88020f6a7bfc0651ae21d54371840901653df603788968a6713642994f7b8f061b8c0584f79851e278a7bbcdab01093dce01f8de8997b1b043e3cca90f8d0fb602f8cbd1b5635c21f5c3eb00220fb47b983090dd63dd6664825e9ee70c240aa813c832f035c0cb81409ee30aec1064f6f80ea1eaa7b6c16b10013dae11d81ef041904e60a981389ed3334c0504f678a1213e42f04f6585d20aca7b1c2a306f61ca2290c21d0a413d8602882bb042600bc1548f5f83de3582290c4d50a413d760c58da29eb701d429788968f53100c3d447278cca05e42c684990a1213e423443f18aba09b418483f10e4e1964664813d001e3bd2748cd2500ca3a443aa4f5980be10bc6d783d89eaf118c0a781389eab056c262845d1aa53d4e0ab80a29d1b11743ae8ca9098a389c0c580571d191ea63a58ca900ca1ea4058842d1e0d379e02c8de69ea30fdc2bf849a87b7017c1ed4f4f9a721b0c6a28257013a0f1c6b1c1491ac53d3601c8e5782b2395a3b9c3c70ee612127a5c7470f3215ca7a4c1591d3d3d1e2068f45822a10da7a1c547193d3d062448db99b721dda781cf0301453cfe0a98d0e9e7b1d0c1e24f3b86e6027275fc4671d7d3ce678180a09c5301dc7144f37834a051a79ac10909713cce02783d09e63017435f4d4988020f62507c0511a920852505ca0f089e282a797c03d1c353cb611b8f2b9dba0aca794c31502893c9e1de83fc9e4b052c7784f2380ea0f82790c14d031224ba78fc10d10493c7616a82c502551bbe02c80390ddd3c6e01782129e3301241e84f1788061ea232bc65f0cae320278ac191120d3c4e13880a29e2305fc07d49eb872a1a1a35bc2d30761181630282f302061ada4f4c0ed01be00d24a4cd7b128b01541e8433986720cfc1968a34863f27a41918945063e2522191c9e906460ca44f54da380b2368c041498d83220c244c649e9928e27a419a89ee93db27b4500c26f04da2e024f6ca731719042e0858a0113da0c7c4fd410b821627bc19589ea82170c9419b89e8820f042c08380349e1f00f40404f0d8082027a3c9c0590f2602ca785c65d09390dc66538ca9080e0dc270bc4eb07910a361468cd6974f010470b4b7b822200d254bc52f07c929de1fb860f0c1a16aa539cc4704e230c247fcb7b09e22e9a224c8ff089224042228902889311242238a7a91ff29cc47f845114ed02de0328403016d18562f38614836701040d94a9580ca01645a24a9380b2020a548c077112d24ae02880f69213034407b4677926e24a4195892a8887242433b8a91088e110c54a4a919526113454b4677889e19dc2248a909e131c1c0484f07830a12e2782c6cd1ab53c0e66984869e0301941ed4eff80823b3277eccd109193bee33984ac8fcb1f94051448b8ee6122a3bec3ff085e1df277cc3c70ee6121a77bc03900b21eec05886e901020dfc081821b05e10ad609482b501ed3bd62ae825e9de7017c1ec4ef180820272777c20d0422153c6844eed8b423bae11485349dd311cc0a1462b8c5218ac1fe4ee7802e009410a4ee580de1eaa75cc03f09da3ae2351c6a30726168c14e439d8d1e0ddc1ce4a838b3e1a1a540c59d0d05271e54089c9138e14ec4e24a819506150429f8a8095072a1c29e8a829dc7189c15e4ee18322119475680b09dbf119c1fe4ec1807e09d404f4753876e3b022a1c5430d761d4a342c685096e0e543414edd8e121c6a741ce831ad13b6e23384b89db3059c23684969daf0fdc24b4ed5809605f40554d7f885235fa769c4731da305a46b44ecf80723b360ac809c9d9704d410b4da39b461b026b5c70d1a8a15741378757013e116c0028d6b02893b2620b8d2982a6118c24341338e1a35142ae826f0eae028404f81331a513b1e0b1819b1ad139e66cc845d1cf13b162ed856c9d87061c05847058e0a1e6a760cd710ab63a4a3e0c2670f813afe32d849483fb07b40fe4ebd896a15d275dc0391d7315d4651809e9d6f136444b4875877a21d275ac73f19523a52759c47303693ac601e8d829d5f095c1e34ead8dc619f269dc03d1a7520060d288009d4b08cc7524e4b8516392a755c3150c6a0ff2754cdf909553a9e20c8e889d4b00ec2768e1d196f32dc0fe4ea380763642750c42f0955330e66181fc9d3f00f420c8d1f0ee60f1a6f9c4011be53a76238846f1cf5363e6c785749d3711c41fe4e99808613c41e54e9788c6347a74ac065080602c2749c74f0eb13a463718e269c5f047c7174e8f8aba1d5a746c4ab085a0f8212dc55d04b53a2e0a2875b02813a261e387731b753a1e31e84d1091918561748614995b0a3c6564e8585b2) (ReplayFast.packedGroup 6 0x396c3ad9036a1731b2c6b650b783da3bd285ac3091dea003c09b50798ab613ac6ac46f79cd641e2039c6f700e5428e0b190a2a0a718fc8294dc79b8e3ac2859c4f120d542c62038724a15f18f482950ad8bae199a2bdc57b079142ae31d8498a153156c2b947bf80b21efa832c2bb20c9429e017801d01fd3bde36186db1ded429684686daa147034c6b05065a0ca3dc2850c4670f51427e3a68fcca01f13c481d419788da065c0bb8051012e11b46c480d3201d422e845909d8c7641aa84dc04109d60f243a490998dae425e13787fe8523102402c86cd0da232a409a80b101660a4404050958ab6339a23fc47f0145424e3a68d24a1231024847c28f0f471e8c04f50699bc2051a757c6dd0e9e3492178c4171d5d0a46081837f05220bc26e3d0690e7d0966184815104b2371a846cd4504ae358a27ac50309ea178269bc63d1a6d422e02084950932105c0a48062a02711b48095033857640ca6abc05f1aad40de0b69036a0ef41dc21b4f6182ea3d82820c4c92081398621f8e60a113052c0e84fd7898a3f5a7a8c4731ea13c2e0bf8f0aa10f156c66a4e178082385a842c1670285420e0bb849ca1030ffc8114f3b82963cec83e507f878207c401a507d8296390a67ec63b19f941ee20c848b1d6141e639f8eb0a0ef103407c5075885a06147fd50738c22183425e50719d8e2d82837c64502aa1222836c385053141ae1e487950af141a63a58fcca0cf103428f80f6a0cb00bc49550638ab610043924e9f88c63a7a343c3890d0d21660288858a0c310b47794efd9dfa1d1282fc635063141760a68309203d416e0be8496a0b31d243658d1c921f0d3407f80f905ee243a82bc1f109c941561318ed4a0a7156c2bb5051842600bc07f4fe981fe00bc10a4e5982d239623c0c7810f12081a1f8c46507e10ade22e8fe8825304a415b4df988ca37e4255504f8006329c7ab4e8585aa3a122bdc7470f3215ea826c70d04b5412e15282a9042541261648246847b000c7ab40d1808a048c06880f8847708f411d82dea08f20145b05045884e1782821c16b0289410621784aaa07f042416f42b7856e24aa08cc12301a2046281ec17f092d36766678747199215741348d9ca077156c6ac4f1188c605541f84d31808e08f46984e1f85763c4242cc09502da201406980ff033e068c42c4d2d88c640ea1afcd2d02d211b476a835f1c3d40ee0a78486a07309e47b8503788da126a81ac7990af112ae0c4846509551fae7aa86450fd540ce069816b1255050e23681429d5311742628ea89f8b11cc7e250318c660ff2817c38707553ece0b48fb28cc7198c2344e5b88da396a816c4d10732074a815c2a505520852814cfc50305409e231815309113d460d280bd0046051a643c60f0c2201d41f24c239ea216325f1c14902ae2f8c4008c86983b30740ae8c2280c7028c03183c680e707b4039502582b236ea811c4650e4939ae22e855f1cd5408602f8d70a03f11940c4813aa03b0a94153836ca0370aac1538144a03310640d95017882e3ce280ac0d302d6014415d80fea02705cc24c4de188ee3782808c1a51009403e0cc900d9b02358222cc61308b13fe6308811505bd3ef633281791101166620285989987010c6614fb188023ef27c2c1631f0935d60aa8d749dc3101c7704da1829e3682372c14f0dc93d763d38fb086e70a3c1b9413982a604e27acc3ff1eb13a462018e908673101c7ae432386720c8a75cc2751d710fae01e8d388057336c015401380260faa692c4031a493d4e01c8f52905f09dc41742b5808a0ad26d9c0431b65102e01d8db287730ee42054f6b89c63fe26a6c0471ed50dde1bb8d4c9e03100c78045218a7a14827b2c5e71ec9081e29e82069ab335641e4500b83560e4c05e5009809e0f32803c10d06b9148e2b48522869b18441a643038be20c0a802c55f04bd32c6658825ea00704240da50018cb612627ffc46d02ce12627fec6651fe13fee22e84aa9ff318d42b6412780a2049a7fbc73f1b091ede02281250f6d3fd612880b284870f8402283bd012e034c2368671028a00d408a838d004a089c12182de8a9313642a487f89ee301447b8412785763604093892a9ac734fc6b18ef09fe7013c055480582da2012787c05f1e1d3fc6236817309353fbe0b2830d033204fa7f6c19b08e605940a04feb89de2e9a7f4c4c9085e0ffc2554fe7860a186a7f2c51d051e287a6abcd5707b13f8e20c8d989fc31cfc3a48ca90d963bda7efc4191fb53f7620b8fdb84de06ca06ec0dd006936a66d486d090b3360442c4fd980b2389a7ebc45d09113f560ac8d0e9fa70ff441bc3bf106d3e367c686d09c5701647158d389c3f05f4069846d1c3e3b427e8c5f30c2d14162828d429f9f0edc22e83ff0e493b1e2398ec69f9b017c7004fcb89fa0f3a6fac05f076e37d26f9cdf30e993f2602f86cd0e963802746c4071d193f1e02483cc9987330c1e44f7b8316101c262845d1ef53f1606981469f8700e470d4fc1880e02c27dfc4171a7d3ef603287529f77103421a4fb988ba39aa7dbc55b0ae93ed602983cc9f67034c09f4d81877a01e46c04e0187fe38027d8c68706260e241b545a78b4e0ff27d7c6250c8d3eb62f682b09f570aec10a4fa984de311a11bc21b046d3e9e2f582b09f4b15544434fa38d5e0bfc1f14fa182f23e8271ac5ef0c2d)) (q (ReplayFast.packedGroup 6 0xae208cc46f1c9101ae03581188223044472e4243a246090a093c175024d1e76233879c9cab025c72a472784f61c9a319c3f70c6545a631783fc8d771aec3645167899e3ce2827c187099e10642318d1f1df2413c3b64dbf9b7e386a8b2c0d31d06048a6b8c03b1ae134f669e8ece84ab1084280413d813a028423180030eae095409e4cef88da33ba8b1c0d302d211cc0c28140a2c3061476844a38946310a8afc40719521c940068e269ae7054c20481871ae61b347668001000636828aec27d1da913960f8852f09c938f671e83cc996f00ec65b8a92a2b7176c2885159809e3f2a89cc0531f95423e22d8f389bff1b546648dfe9e8709d42ad9138995b336c7e8890a8b4316847a1472b807209bc395449b84de423a0a2ccad1f11036623680d90936051206cc0d70046036421b83e08937035c24d875a8ce3008c03a86708eb7035c79183e1004619c68638670893711b46e0834d09361d6c33840d780ee035c1f081150ce1455e1ef8a911b8145561de862b0b7216d43344e8f9e2e11747474d6f9f1235bc28e855b0802165a5bec5a307261a0a28bc5f71a16145a532c68b0d2229922efc2d10bbe10da47fcb7d11fd454e13a8c2696fb13ac2778b7c86bf10941af51518da21d0c6c2514f80fa032a77bd08d1ded4536236816d092d16962d282292239452e81281591cee1ddc00090438dae3b327f8c4772085340e02480d302da1094681834f869e3fc2799c4e71e65075e1cc81d6a29314bc6ca51478092154c1e685fd228b136c2885029a0523ba2652c473012e3c9a130cca504c1384e2338cee84ff09fc7094daf81263b540be8dae882b17842108414a287005c03c883d079d45062f9861ca27f069425d51379d62433e01e8059219d32ee65d91369aef1b4c0298cd11aee0f3287ac5531b2a3f1a794c4670cca3c660bf84989b5f43d424c416f82de3e3a6bec1871d29257605086d50da61e6466889539afa15e2244c64504ee028436a86d30f3233442448e4d07de105c78c8578869f05fc069834f1cb51e06203842f1b5e3c5a0afc2b102be1bc438e47078a9e336a26ac60909aa1e02091c0d30252025c2e8895319c2011c383895d01de048c16f823b03de084c01a85fd106d25760698ce11c1640cc215840f1e5117462e185d092a7177c2e5842a8647142c2a9431f863e0c8c4ae89510642254a4aec333064e25727d5c0511f5513962b284e4a09b413436d513d9cf6154a89dc26f218544e631e87f2a26f0eec76f4fc182a60272695c059030e368400187be8e2701647e046ed8be6186a099c6ed0e2634aa003cd451ab6001c099512f80ea225a052c2cf058644bc05284ff049544d62e585df054a0aac21580fe814b0aa4152827d1c22029410a513385520a940288212a26308cc554512f85520a94026827d04193e4e04a82a905560ef47c9416782ce448a892c5631dbd3cc67988734a0370aa4152850b0425258e1338ae292c30a9c152896312a523f602a827b2255229616182d1054a0aac89241c3914a070c0dd8960914b23f40df88a49d670b3416882a7055604fc759901aa25b09ac861512b85520a942858214a2531b2c5494e8f9d1e1d326a0cf3b029600246a0496392c60cac4ae512782e6448a7d7c5eb1f5d449609580f6a24711b480d510381f20bdc07f4f8b80ea0ef404a8f23112e0d342968f8a9aeb052c6ba4e438d9a3bfa6bacca71cda004472143e9994e09b41f48d74a087034c18890429c9b056c881479b9c9a1e6a890c27720a53b1621b85d71d89447e6e0849aa23b137c29a42b98572140c1074ff78e4a3fda88dc7d701411eb63d68f709ea700e41358f52a23300cc7b583fca22f069405e4e4789ce391a88accc904b5444e23981a509713d4e71b8f52a2230c1c0a3510f8ea21dfc254510984ca4422886c1a51f890fb601d83eca217034c821510986124012883c463029e34da3a9c05f08021d4a1f6c23307d944161db845d1eef3a4c7e64df3876e3f3422e8df29bbf00ec6ef45438c7a42a21edc54307b535c602f82331eee35c20c7cd71031e15d2881c645091936366b98d8c9bbf085c13a8ddea20338148664f1382a200fc78950ff8f2215d287ec4db0ada17142884f1989ce3c6287dc5d70cd143e6086843aa00b07b480250b584d207f239ec26d216904de39e8136a1ef157c73650f58ca2197c2c28fd293ef0c244fb4c238082351412b809d07920f1c0a48c2297c705645f1407380e636ca879c66520253e5e32e90128cab19547cb4d078b9a341a878c5c70ad929ce1378a72a1df107c06a80f89fd30aec0288fe8a1db17f421585db0a2904ee09b813b001e0fbc12f50eb8732134c0e950e9878e439e20b90d8832f05dc0cb50e59d660512871d0a10d9a1cfc6b150e188061efa7abc4090f7d1ebe0c387af1ead3fa61e483c709ce105c7f450df80de0f82611c4e7082e308a86ec26b1895436e0a9837087d30c241f383e91a554366233883e953310bc26386731531430e2af90c2a1af34f404e50d58c821232869c409023e0a3c3c950d1880e1efa6afcd5f1d610d3e1a780fea19f1d243658d38a19b19942c645d18ba210aa77dc40908ca064477d50cb8cca308a864c18b1d290976652825ca18f0e340da50c582d635a2861c0412121430615282a9041942fe0c390b4a17b08cc0fe50bb900a) (ReplayFast.packedGroup 6 0x20a4368813500720564267811f1c3634e468e8d4f03a2017402d823506ea1afc16087350dea0e6c0ca8645204d0c962b78c6f02b2014c1dd8061064a30d413a84cf079a451c20b908f07f90c96637815900a60eec0088c77162a018458c84cf0182154c1e68bd30bfa13ec21085e1091211c462583fd1fe215642b58bf71ae6320a0e9c01118ee0184093c4671aca10941dd903d1ca237dc2fb862b0b0219a2008c33f18de11740938c190022316420c81d316a2047c01e8f491d622e443a480bf0d9635b45e941d3818203145e9914b1721004619f812718320c946328c6f00a60f3420b80111b32074c3b68b511d1a16f2008c053064a31941e784e70022320419f8c6f029205645c880bf1fe62f4c1318e8d0aba43fa0e9c053079a105c0938c19067e31bc6cc8e2f0eee2f4c36b80bf1d9e2e42093c33f18de13040088c81064a319422e80c9018e2d445c88039024e316402983cd082e074c5fb81531b321ddc36b8fc083a7014c1e78163190231bc0e98c4b0cda0574322896883a710a4210832518ca127c58a8b191fe2178426c9156824f03245a880c7172200e458a80611632106477c815302ba2fdc62580d31fde049c35c8c34819f030c60c401180222f4c0608b51067e31bc22e80c3183202fc5c88ecf0da6334481284171e923ed462c40118b6a0c94632833f18de0ef458a80611632101c0088b51008a01bc06483e1183210b4262818b1ff61dec3c18d450dce1b8c3d78bf701a600d40128cc708ee11d4062913d17223bfc62c4011880e0cfc637845d162e2c4c02c83a31722031c60c84c50316241c36d86df0ede1b9c414877f090e2fdc0a78da11fae36ec00880cf0bd2074c3ab4487818e30640b4827f1896056c71744019fde049a1d1c0590b6a31f41928c65067e31bc58a8b19074630642008ca91e2a1c4c5fb81851b1211dc23a84870da21d0c2478eb118b1123e0298e7b079d121e0698039162a018458c87ff013a05746258fef024e099c61a440180722c540308b190d9a1b047e0809d17ee05740698c4b1fde049c6658c3487473a343668ece867f0e8c63e85b519020e8c63e840117220cfc60c87d918b216c40618c8322762f4a1d1c33f183203243ec8b5118b2121c6408cd70e7e030c6548bd307461c4a243c33f1832121c2038670890f0cfc60c832518ca03245a887d918b210045c88039077a2c540308b19090e105c20f84271a7e37f470287490baa0ff436b846d091e2fdc3258c4b0e4e30d46f3867181862f4a325cb151632054478980a3186a098c7b3858c890f15bc19f8c19064a31940648b510fb231641da8401172200e40bb8b1516323b64841849717ee195c3328469189643740a880a30d9a1b4481187431b6630d4272855f1905100619f8400874706140c883a2867f121c641833f0b6231f219fc32518ca1f6462c80610c962d443388bf708da0cfc7198b911c2a3202338c7d918b2192c5a8803d0312047c2648623172202fc8688bd28c970c9463287d918b206e424f806f01820f8421684c901ae192c5fb40d7900a396c0b680d7218d192e0608bd3080e12ac3bd8d45018a3c945c844ad829619c2243c58f03720c94632849f00c21f6462c83b501b22fdc0c484871722012c76a817d017e03141318bd316a2192c02c8fd90dc612b2338c3710d9a3c92243c061093e0c9463281b90b1e03645fb87d918b20ed479290f70d9903661de8e5b08da05b406b83fd0eb603643388635223e225c33284868c4706242b0c14b1a1a3c92256cc810ab62f4c1928c65080a163c1de849f00c219f4770845b17ee39746b483fd01a6396c0da8f6b1b490e8e4028bf6864b0c945c883a3064a2e447488401818e3062192c32518320df45a88e910b790df601c8d90864b0c94217837d18b21f6463784c10ea21da43a6876f1a8a3ed420b8d9908aa054c0ae811b17ee312c8198f7318690df61ff83b700820df4637817708021d346a28257211a027c69f83c908b6105c3ab849d0ae2257c86e44019f9a34942de8b5086fb361439f874b064b030c20041d38c46062480f84ad03a2074c1be832505da0e6c39c85610e65257e3328c8092b7356c640495184d2361a3b8d08d0d85192e7088373186919267df8ed88b7b03045e944bf8fca3202243c4df0ad910066928bd2852b0a5405e407f80be047c1dd8b15163200ec200845b08e611c45fb8501029e31f4243823300fe1dc2200cb1500c22c641fe85591c0a219c26d8c81190617846ef84010c5e18d45c884bf1cb206145fb8463029e36321cfc3bb162a018458c83e11e460f7c03c8bd309b2178423883fd10ea18bc7028c830a6a12fc6408505030a30d41348372867f0e7c61a8233067d0e7e01e81691c22320405f8cd70e921b2c0638bd31c36306219fc03d067e0e7c3a486cb15260e8e05f8bd2873f36cc61a81691c210cfe01e8c81017e335c5e991290e910cbe32485bd0c950afe1d182bf073d0cb6196832706820cfc4af432d865a25441a28a3c865b0cbc196895a8f630d041978a348c2b179c3d886148667340467f432186420cec1998a3ca2d70b1c16c812a94e703145398b80a257105c2425123809242060378090a03713c46174fa984d63ea2532c69314c93ebe1958fae9d070edc84044e589f2139272ec0d31d05392602a901a85730154895423f847e)))) (q (q (ReplayFast.packedGroup 6 0xf8428d859b0ab2137c2188c490c6610240a48ef11af21b5200acb81007a00543248b1517cd00565c0803d013e098c778814917860054621812d0d821cfc6b68a93078e0f2408d822f082e139c0fc8968825b32a478a8b130e2500567788149007a027c1da8bc300b22bac5748467110228f46b18497211a17e461f873f0e861b6c763841f17ce00542048c491f52099c3288c2509ca178200ac0b1025a04c400a82530eb12c565e186cd0da232a43a18f1521d2310a324c6d10e86192458a4bd380b23dea5a8cca90e4a02c422d8f06963300f46c84b159d623102351c18b21a1158606c8b8107862c64621803d017e38ac5e140d9805a06e401e8099162a30fc5a88c451faa31042dc811f1896134c5e98f231ede10b43b3841701b22f9c31185611886061472887b90d46203a06cd01101b12f4e0dc914e96a32c5461f802d007a2bac5748fd518822d4436881350e8634e470d8d3f19ae102c0048bc3082e311c612885917ce3cec6218e5108ce06525a8cb15187e3f54620802d1de23c940a48be708da396c7938e5d1ca52c5601e837d042e310c3618b151a8a3b3c6204b19987a2c5461f803d005a119c793855915d62ba46d7817d1daa311c24b849904c6109c31d915520d613ac6224b15962a30f42338b191702109482d4b19962a30f42338039042e1b0c6a2809d029233b258ac05f08ce00f458a805f017e2f0c1f58b17a1421b0258acf4f17012c4e0c2880517cd28f623390e292d33774612495b994e32a4016818b080e389c74a80b5001230fc83e8be708da38cc1478c48899701041da8c4312b631042658c4509d6381c4b44a3588da3c9a4b4cc4312b631040648c090182257e06b8f2517cd132e0648c09005a310c03783e1085a3b942dc8c49189610142ad84cb1bf203645f3495b8192302402081591d4d254e0208d850e921b5c0648ecd181120560628b808f6b00f470387fe8f5f088401a478389ba00d23bdc3291f591d6e31786808ea705fc86547398aba3dd22dec4670cb63afc24c84170b791cd61da8e6a8e6716cc0084727808232bc84346fd812a3312372cc05182a38445b546df985631a41198b468d7f34946da8cce8cfb0a3c6b746718b8a33da32fc4dd03e511e62ed85d508f1195e3b784b512a5192e01d90bc8bd3333c2c1874507de20522c1c043216515fe2ae910488ff0ffc882443b8bb6171c21543dd869a00d41ee8117087509fe03e812a848705ec13f407f87763a7471f4011819e00440628b5080c304cc3bb401188fe316406780c71832047c1218c6f099e0eec0088c7700c202fc5e9807f186a0e7c5fb84bf829e1b940c3800303a21bf470d439f88e63b4472c81a702de3aaa03fc0cf017e2f4c0638c190076386c363876908fe316406780c71832047c1218c6f099e004463b90090e2a105c210842908aa10b403f839f18c911fe1218c6f019e031c60c80c5017e2d4489b8bd28487033c0638c19002231dc030817d08ce049c05f80c518b2125c5e98b51082e00f46df41d39d3a160c6fb40cf8486033c0608b50832b19442bf865f1fa5033e0ca8c5908fe074c637801118ee090c2338b91008242343618c65042e033a23fc1d318de004463b824320222fdc2338b91032a31640208061077a030c1fe8c190ab2052c1b084171ca240f408c863b21ba1fcc58a8b191902195c702424383a631bc0088c7708ce2e440ca8c5900822f4c23f8c1904862d4402c8f4e848711fc60c81d318de004463b84671722065462c804100c2090c20b8e51229a40f424b863b17ee43740a48e2518ca0ef41fe85590afe12fa121c01118ee074c6378b9108ce065462c8243093216f60a4836084872e4423f8c1903a631bc0088c7708ce065462c8b15163216f4871836118ca05240a583bd00de3df4218849717ee109c71d82428b7b004463b81d318de2e44233819518b2018425c84b7072a189c54083bd21c6319223fc1d318de004463b90d9082e05dc4408b91032a316402081b31a7e43743a486650dae256a0e9cb91032a31648a881d2874711cc7e290c50f69074e5c881d3032a3bc462c41d3802231dc0ac8c1902a63b1c5fb41959722004463b8b1500c22c641dd805303a631bc0ca83a318ca0edc2de8bd3080614147e583cd079e30d46408421085200fc13a850108e218ac1fe82850ab2219c0f68c830536361c1478cc91b16279c36a847e8b7b319402980c10a0a3f2c0618b51186a32046ef8c188747065402983a317a644bc2a383ce874706545c891391902004463b805307762c540308b190a0a0f341e78c35084210a401f82750a0211c41fe88750ab24244641419583a631bc5c8801118ee31f40ca8c191d8e2fdc0a980c916a20e8c64080c31bb62f4c61a85818466393a1d1c01118ee03245a88c7d1d8e2fdc23181530ade0e8c63287531906160461a82331c9e19c22c0cb1900c22c54008848718ed122601c8dad1e01121e02983bb079a0f3c210842910ce3a6c6bd43a3802231dc0648b5118fa014c58a80611632030c1e683cf17a6108421485bb1c9e21d411984711af630d2192c5631bed065663e81d31722004463b8b1500c22c640ca8c81064a0cfe02983bb0aa60f342fe8e9d084238fa192cb9103a631bc5a88ecf0da204d468e82331bb630d20cacc7d18de004458b8b13064a2d4476786d319a2) (q (ReplayFast.packedGroup 6 0x154c3cf8ae315de13c44b040b780222c2c2ad89e315de02dc3c8857509ce13c415f8ae2816f0edc2ad82a7055632a43af9063016e166422d818515fe051c4078ad708c62be24f1c065161610242a984e71b2625862ad8ebc8c2b2c3c58585390ba63df46b78af4853f02a416782cd053e172c16185b50b6e174c5828619048a185241acb0f0a3a2bd2122cb0f051e2b3a100c0a905d20b0c167820104963df41228b048c2b287c4f18a210b1214ec50e4245859e0b3414f8b0f159e3f9457a4201815208045874241809a09e4815420181520ba42a885b90b6a091428282a50402225c0108ee715de0ed412082790c290906585855b159e102400880a90bba176457490530f221c9422d856d1e4d080616782cd01520a7c2a882450a0a090416782d100f60aac5678615051e024c41a820113c52056345868d1451091616782c3048a154c0628b0f0c2b2b3c57790c315690ba62a685d2857f011c825412d8e6e0afa067c2e90c2902a62d78b0b17ce16c406785b3181202fc06382c3059a0ec42e58619059e092c2ec82a905a20a9c15282ab00222b74612804d041a02a413c8815025a19a456b814d07322582612caa905860b3c12585dd0b96144457189c70e2a44c428d8ce915dd30262d88b0497cf0314067c5b10b5e16cc60480cf156a2c145858be7013e1b443a186d50f32385c2ae8aef0aea139c2a94be7960a2c2c16185cb0c3217640208aef0fb2184c5f34c1988ce3c62604c2c3059e16c412585af16162c1455a8aa90ffe1b5436887990e86335c577855d1d7215d457184e700aa412a5fbc04d20952f9e3338af90c7a2a2a03fc50700fd2f0e25789dc972309bc5c14b818afa451231cc639106d2d06239910a962b0e141d84b13970e099c6154aeb8156032a539cb910c7a2e321fdc3fb1f0d0a461488d5a8fdf2cac5c5823316ed1f2e1fa858c8c0f0dec3e544a7894e0e0430347ed8fda1fbc01a4967811e04aa463c8c712cd27660f885e092d300540ae815516c12596198895a84b309ac12c495f870e06c24adc6971895254e204849b8ab6126a49dc345188d231e49d853f12c920f634589d8902b439409f45e982b609cc32285e881d709dc322895c81bb03ac06e47af84461eba30bc63d090f184c5454457807234f214cc18b098a11743c041f98b460a6206cc56b07f901de8218776802b01dc40a80151882036461e895300ed036603b80d90192302206cc077002a310422b8b8102b207e42a9832309ce311c06c8c490ab63ea488d40d9802a310406c8bc300ee01241e684172296310c0fc802d15d62ba42434457818a01da0fccc25005a03645e18077009200546208aeb15d2056401f8ecd0aa61b5436984e7079a1e6466884172296310c19f8077002a31046238a731d0e312c2d98fb7189103660608077968204b45c08039002a31040fc8c3d00ee06e4766815901961b4436981350ec620a466880d9187e3c8c21684cf023e353c30b8c450c92123422b86990b72312a324c4171f69185e04384550466105c612857f80aa0f3206ccb41025a2e0401c80151882395c03bc1f9187a2d040968b81007200546208c0901862f0c03b857f187e100c06c8c431d8e2f9c7e0846302a61b3436886d30e9604d46688d571e2e37346b6457f80a63f2c6228b4115d62ba41e683cf1bb610a42108e7b184a09247028233102e393c793815308ee2f9a06cc407168201640968b81007200546208fcd220a1d343aa8d450dc63fd404f4077968230240618bc3025a2e0400a8c41188e03640a98be71d8e310c20380770afe30fa03bc015188230240968b81188e03640a98be71d8e310c260845d01a607e461e8053168200e45758ae9079a105c214842100ee312c31e84850eee1b5c7d4809e80ef0f3c04b83bb0b7216cc2b08025086e01dc01a40d983f230f40298b41025a2e0401c8015188202743698cd101b2310c6cc84170799036600a8c41025a2e045a08039013a1b4c66886cd195230240618bc31d8e2f9c26580d91895132e266863d204d03662d980d883f32d040968b81002a31040fc8c0901862f0c79f8be70c921ffc00a8c411d8e310c22e8407168201641da8eb10e7e32a47fa872483f304b45c080151faa3102096cb41025a07e461e412d8e2a40242fe80c7017e30245e184cb0812100c6248c3f0b6604b46258617188a13962698d548997402421080151882031c6048b41017e139461f811f178604b46958be70e2a40242fe809315d62ba42b0842d17a6310c65284cb00fe45122b0c3df07c2136411585e1107a11dc2b58f26825b2d040638c09017e047c5e180590e2a40242fe8417002a31045758ae90a0a456421085010ac2310c73b8149025915862108c47184a2f0c0498aeb15d211c443a829b0506312414782691fe603a446344e5817e2f0c0638c0916820054620811f1d2234ac6218be708e6132c612803b22c21efa265c09307760e7a129c429129107e600a8c41018e02fc6049137178504c62778233198504b61418ff2802b00545c080c7018a30245a087d90ac230f200ac0150fb204b206cc78b1891005600a87d9187900565a08099002a0364604401581860052096cc3d019203046048bc3025a310c0988e91187d04c66048bc3025a310c2658c4712b61b344af412d805a2bac5748467147a30fc7be8f2700de) (ReplayFast.packedGroup 6 0xace15982c106620cac4ac42c19896311c31e869717f226840978970856725e44d68a3314a62482103c329065625e20c9c677137505861c486ab06a632cc057888f075e07a40f087b316fa1a0c15e83ad05c21aa40b081931a22293451b820711e6228c37888fa840f114452541938b1e064c15989831322263c10381fb0f121c647b242b3843a18242c782b314aa28ec47c8a15040e0a8408182c085670acc51c845111c50ace10e86090b1e0a84159810308a22944509820705830dfc39142b3843a18242c788f511ba1f54103837f0b3a1e342578729020a23c20c9c8bf137e11444e0416187121aac1a98cb3015e223c1d781e903c21ecc5be86830b1e0af4774849f075a0b8416481b90d52183402681610a761dec2c58589056620dc2ce84af03250ace15e87b30d06162c2c481b90b1e058424f86030b1e064c5e1889e83270874159837b054618242f686f302060b0437a8193025e25b4223896e913f38cc1ae477b8d560ebc06382868de72474454891112361bc634b8343189517b6474837b0546182408182c10dea064c0978955088e255a159c21d0c12081c3c68f630206041447282070f121c640fd85ed056514ee1bd82a30c121bc433b853b128226e4462821f020632d43bd453b8a76289c44f845112791bc649c88bd137a1bc44db46778cee0052378c21f0de519de194832b1286344449f416182c225f44bd84511159058645888b90cee268c4d489350b12344419489af090605847d346778bce19dc498899f065216246888c4b188e2694158863d02c31c74378816101320a1a33bc8b71266344449b867712b522de1948c4b0d2e114445b8d11117522e64c48985130e24a46888965131522c610387890e3222e4458898908a2261245cc5ed03f60abc1948931126a114444e48ab8d06167c15e8ee9093e2df447b88ab135622e422889a0915722ac4e989db08a2230a455c8eb11562a8c48c8a2f14a625d2455c37b054622ac5188977123e086c194812f0ef6040c56d8cb49157150450888ab144f0ca409785b117f52846508845112e12846379821b08a2289a475ca11148a25644758a5384361bca47bc8f714ae1144529435385ea0d4c1d64b0b8c1e08a416f4b058e2240ba57fc4d121a92be620f84271a692bd6275901a83fb010c0fe47d78fae3b02577c26d00291dce20c87728af713ac2bd49d984f64402487c7ab1b36005c48746538ca619846e2850b0842276455a4ae98caa126253ac53314e92a8620e846988d240c254fc6110c1e0f7a533c26318451a6654f8aa10d32299a571c52f20ad2b76234841d10ce37da56bc2c9058a06d2567c053084a0d3a192ce9d06492ad613d8faa901705ec7c744c388ba18f426147f98c56202a0fec4ef03f91f262588f448a9b15343fc472f86f61f240c986f50e5d2aa62338fa0944311748584a1f8aba42c23d2c47302811b8614782691ce5165e2ad8eb8828f1e2c37087a50abe0a3c20481470b2d181e3128606943b0354028817f0576107c07f453188de0ff203cc0790a62225a4f1c6451d62106477e49c78a52455a4b1c55d04da275a445c4910926222a0c7c55b031d20d613a87fe8ebf154c26c90f48e7309bc75d46f79d62374439f4615876a1bda2ecc04102a6118c77c459980a60f4408c807e8b0f19147a042e985420dd465a82e88aa30bfc30c453d871227721edc2bb00a241421c8c391207d0ba62f58337055d0afe2f98fe685731a941ab83ac822f045c5bd42398bda07ec79582388557001405142a7882e3cca0c1c0f901fa0aec0c1429f84da07b4278855d199e160c0ff874706561ce2122c267218501ce147826700e50906147803f04ce1e8a100c2751e7102a615382ab08e63cda052ccab0e2501361008b0b014a2c140548263048a2b8c137826d156a005402682410aa24302122c245040302942da8b04814b02a41318201014a258c1358539059e0b3416182a7054a00542db829f0496083c2c38367203a079c1d8429f8a7208042d785d3014a02a4131896305722bbc02080471efa43048158835045e139c3c74201814a02a41378b0a814b14e414f80a50152098c16782c3156a2b8c10080c50495029614f8ab515c60314052429f853e02a41328ae8853f2ad406382c3048a16dc16680a904c60a9c15283b106ce161c29c82450b5e174c16182cf03ea091c2e585b70c32271a122cb0b04d202a2100c5dd0b960aa4152820d041e01542874147807a1e2c36d86dd04ae04d415f83c8820315d43c88cd91b0d02de0209078815302dc0548147020202fc55a41478abe2c3a080c0b70182040455481470b6a3aec58541479552040405480b7059e0b0c2e98b050496051c5719131225e2c3c57a883507b5051e58781471616339c2ba8aef0f2201543a58f9320422bd20a3c0391c9238245774101816e02a42e582cf0586139c0808b0b0b6a16dc2e98b050c32030412589c6820302dc06084e7020244cc57184f11bda2bba080caa9015202dc11782e9225e040457a40b7815208045878acf053e02dc5548147048a375455a42bf8a7a2a4a122c4e716162fdc57184f10e2a2bba0a3cacf016e2aa402c80a9161e0a7c585855b081209140598ebd0db502de054824501522c3c14f8b0b0ab62b3c2048201059a176430a8b050b721a0c05b8af51efa146c2a38597057e))) (q (q (ReplayFast.packedGroup 6 0xbb440d87db0aaa3e7a10fc377043e127c2508803065621aa081c10306860e243528193009a0be42df4343820621bc43c86b100221a447d18872820721dc08186ab10ee040c43783430d66114217cc5f90bde0be21bdc2cb05ae0eaa1acc5ef0b7d0d56135801486a711f43ab434989de13c463c43458082399a17cc37f05f2113c226888885f31f8417c87e286870fcc1df83bd086a0cee412811509750cae1df83bd022a10f2067c32b019d0cd65b8864516d9065e0aa819686170fdc342430383722f8a17cc44b06690b861df853085730e2415c42bf86761ec2158c3ff20810a8e233903c849f01041e4421f8d1a129a10ac5ef0561083620887c8820718ec081420b84da42fa0fcc2c70d6d065e66c83e882cf053c827412b82ce065a082c15b2059040e10a81e102060044082860b04161f4c17a83af063a0b84163838903f208342cf821f103e20ac41d884511261544095420d8022041430581e10712040c3e982c703f20ebc18e82f505c2085410583c1077a0e3c29b820d043f1a5c40e866b0a7e221210ac1e10022041430583890206007c0188f9b06a6191a106c84f049e20aa0f2c2e5025504160f081030a2a041417f87d283c30c0c42b41df83222f82081c30310ae040c28a83f3077e0ef40ef82d5059a0e241c3838307ea0e944488853102612ec2fa843d108e220c19584a283bf040c17f83ad003e00c40ef835906a60afa0efc1750a2a040c10a87cb03be0be41b641df8c1200c40f2820d066620b41dd8588820700440ef86970606217400881df0d2e06e41f98031061605243058389025e07840c98827101205043f083450b122134151862506f6181c081872d093e18143438a830b46221410f88388617079c3fa41e587060bd41a483ac83bf1454181886111320e240ef82f506a60eb4415860906aa1fdc1f988890932120c15d8b1283bf2114181886103be0d0c0f241df908a153c0ef81610fc507960f387f683bf222418188610a2a22640dc83f30062077c0f2880d02821fdc24185890616213a2c4c3891a31153e18188610a2a22641c483f300621c5c690854f0fc6077c0f2880d02821fdc3038d19109d153e08d830310c2007c01885e687eb0fd41f982d7070618e228ac87700221a34437430390ee004434d886e842b0854181854f0a2908562c48214857f03fc15f80f687773fb4189421587820eec2f8854f0a1d0836019801f041a0852335c827103a20e4421812b1119182600f86088c8f03dc17e87d28c372e4462a460b8c16186c448868b1119186e34886971135182e44a88990d1a2222081c8090fea213408187e08c13079c05546039d8e2fa22f6c395053917ae62b828f1789179e0f380f68bc7184c00845bf8c1a189c41b45518aa2208440f86971039154629f88728a2b0f041dd8033003e3bbc2f88514841b0c0c106424f849e20ea29ec18b1c4514ee373870d0e791486184813a89030bec58a445190e610fe222886a88571f6c22888728837357c10b420984121eea207c0390f250e462ad8af51ab10dfe43e887f066b0efc1de8451088a1f7478f887a866317dc287432f8832176206cc09508e203620dbc2c9036d0ca673f845485df172487d42e9892a03cc24c42e780a20aec13d81750f590b8e2318f4085631abc2a842af87821e0a11ccfcd21721d52047c08f0e4108de31385ef0d4219a210ec4930cd508661c381db0755082e17d87d283d307a4418420791a211342288a0c825334c4017812883f711cc89f415f9e7a1d62096c40f085504ae2f581f7055e3b7411b41058d66081c09689cd0bc617d452185f1150a057c182810514c204ac66f853903f60b940f48b151446086c796412d9f4a04ae08286b314c104162f88a850bea290c2f78a8f05c60cdc7d6815f0416337c08285551399041638b8787025626740af820b19be17bc54785f514860b8c2f88a850b9207ec2a58a890c12148410e83d505d23c7c0828a788257057c1058cdf0a7217d452182e3060a17c454285cb0c1604240ee812b00fa086409689cc8433086411c420b8d1217bc54785f514860cdc17185e305621c6439b820b133a0dd41cd420b8bc617bc54785f514860cdc17182b10d7a1ef438e87650e361c24344815f060a17c454285f314e2172c2e4860b02120b9c1978faf0c8e293c2df838d083613ac2788a7f087e29e478f8e29112e082c58589cd046e288a173c5f314e217bc547848114fd057e2f98a71120a113453f412d8602057a077ca8d025a290c53f82e714fe112c0778a70825b2a3453f812d089629c2096ca8d14fe298434e8451120a0ca42f382ef01d20ac44b58719039604b2194c33512d61144225890501d229c2173c4511209086610c821b0722288a0afc10903ba259a097c3890d56064c097853d095e18c434185b119ba1122097c6ab02be0e241a98359025e064c00c82c1a2d22a02038c07101790066014801901ed05861738fa6825f0e24355819302c1040e0978102856704bc0df8be0840f0bfc30d419383d232e2081c1030e5d057e1c486ab19660d4c447815f015e0ebc0f4862f0c620ff40b0c031003e03da0afc3890d560d4c65980af075e07a40f087b3075a0b840dc86a9057a2df4341849f1dd2167c0b088f71156139c2c48d111102064c1598a9b148a25dc4d58aa50906081c2f5812f02bd) (ReplayFast.packedGroup 6 0x382c09680f88d3f1a7c7064813a25a0052397c66d1fe2199a001c26f02a604e4001872e8cd7119c335434589d60d12406c41900c520264028bf2900f00f4715480399ca1cfa007c275001e04e23eec26f0fb91ff6069907f0d41043e087880483bf077c058410f88da025c028816d1cba043a068cd691cba03440da47f987fe3dda3fbc2d1059e01ec25147f588321f9e6db8d248d930f7c54886c88fc70c1c7d9473b80721cea3f0c7570f3e16523efcf2320ea1ee23eecfc90ffd1f6e1a6906701fd0efe0ae8f69077d1f562e4915a8ddf047c37747d3823e132422a47cd88ba1c82007c00f0e011f2e0ac90168f93219c57147c589ce25823e1c4e107b91ef6213841f08d11b261a690768cdf1c0c364808687a319bc679850d07a11ede6038c3902b22dfa3adca9f1641148613585208e6b1cd47214681962a0e1469946318eb61a0431883fc8f13046c84040a5814a1ffa3c1c6410f051e1e78a869f9f3a3bea220c69f088212a2103c2070f111ace3ac8cf5012e0ff2237c47108dd1a8689386a085db0264176460d8d66307221eccdb0f0d0afe30682be875b23f421e43418c220eb20f2c34103c90cde38f833685730bd415c4561812e15820c1c0510305065602681948f63321c42c475f8ebe3df21cfc097073d1e0e0ae8f4081df03bc3c1869394f6296c34980ee8f5f41fc73447ad803624aa30cc5c70c311e4e00a826b17091e3653f8a7d0d1629ea3c4ca0b11a910ce2198f348f0f3424443820e8e171c2c346869713bd1e0e3488f828ef728ac40a8a2c8ef31c2c41e89d480c701040314699805e3d7a193c051012e034c6c090a286431a645328a9d0d1e298a15fc5f91a09042e190810b057e28fc1938a4886430e5c190810a8ecb034c028916501fd1b6636c80b28eb318dc18a4741809605a4055439994ce1ffa1a3cda90ffd041632081050732061488883468e7b3e34766473b80b200ca39bc05919951cbe0048e228e5b011438e453f808a138438e412180a20aec0ba8121121113562778344848f14fc123419988c6054c7814125808e04943db81631f0a0664091446188c213520efc18b03bd1bd6032872c805700ac43844ff89fe09ec37a802f1f551cb67578dd88e4700fc712472182b2459a38ec09701a600d238dc0971cfa0ff238cc2331861092e16182cf0496430209ec6e71a8a054c09e471782a62cc2367c0390d9d1c2667590a68dfb419400a46f5857605d449546f3845614da378c15d00291af60f88f708d6f3fc46bf9014887b371421484211c0a142c21e46b382b2055c64446afa0660052355c185208d1a9e75f86a5884e398a350ca1d202a3fc48224687884a2b3c85d43838cca05fc13d82bb06da0dbc1c1831a8c87118c5b044e98c8613a42b9468588c641ba00dc01b1e3515ae2b3856a872b104421a4295872a0a52087c10f036919de20c8bc88cd705dc80046579d8e2f92237c46f0a02154a329c17108da43cc24c85850fbe3a2a323c86707f918e621084768c5708cc312c1ed196d179e2f38bf2885713ac215460b9d8e2cc22b5c47107f90b5e238856b07f906b616e82d7035a1ff209dc6e70e1a04ea304c4670ff6024c241856b02fa2be476b45f18be22f92303c3af14b61816008839900291806139864502b6195a2fac55d04da169a2f8ced31859179e06987a518e516fe2108ff10a01169e322804f20120f3c20b84e71a9639322cec3b708ba3ab4864458d8c8a201a2c4c16901a6397423e455589763fe425b455182b62bfa1a9c0db1e1103661a98572803f007c06c454f803e3792234c01f08d10b0600f82c08a93007c3fc410f803e043a08bc01f022d0e7e00f839e8a7f007c3d74107803e041a06ec01f01b914f600f86fc87bb007c1ee4531803e449228ac01f1bf912ce00f85a6894f007c4f444a3803e1f9a250c01f0c55120e00f8ede88fb007c72a4477803e38ea228c01f197d113e00f859c8407007c10143fd803e0ff206dc01f01b500d600f8034887f054c5f0443d84f6194c2c6442b88320f121fac2651b0d0fce1838b40863318dc18c401380263c421e9c01f07a602541e783cd09f6222c55043e98d9638721e0ce5f00e10efe0ae8d528423084410781f10c0217821decd970aa507160c8840702a6388a0e1c5651bee10ea0e0c1c3038a07040de88a68777025c23b8874875b17f469743a5a1be3df42a98fc70a9233e4891439d82fa3b54049846d0225082e0a6820a840b438462e4113803e034c0258e59028239740da8ad70212044c705820501ed0dfe52e8a5b088a29621bbc065080636840018e2486b310b486f4343803e05b423680d31cba395219ecffd21750cde00f838f224a0c4a115c01f044e08ac01a42bd803e27748b482bc86570edc22e8d5c85f3052c6e48d7c85db0bb40a587cc85db1d045f0422d80da08b2175c4b313b9087e1f0914307bd07861198c2c8207025414d40e784e60052019c1590a7900c61648cf0804f0b5c1d8401f809a040c00f80270d4e0d640f04027804e21ba00fc85710de21e400f802790e610ac43783bd089621a4803843e803f1a540088033003e009c01886ad10ee087c19e83370fda210407387db01e61134434421f8d2a00443568877043e1f1439d87c30ef21884019801f004e00c4650886905d60e740e581cd0fda03a43ed42eb85d6)) (q (ReplayFast.packedGroup 6 0xe445e683910fb203145978bc50c2245745e74611807a415483c43918fb2031430883908cfb061c7ab4611818a1f640c0834322ba060476a82630ca600543088b31212a2fca308c1b9030e18445a68839007a3d5a308c4090c21194e204801518aa2fa4308c55b026d07f65a2867d169907de0fb8bcd17761f640628b2f178a047c1198ed504c6021c36186ff03f907de30880c503ee0e46204858f1696314c3e786d883ef18440fb8391081206e402686530086224c11988071b4606140c3887d08ce41cc6d748938486102400a8ed50686098c4498b308ca710240498b43023e00ec35187bf18a2061c241865317d10e462048b3f0e22309a0fbc1f707660924204889b20aa0e443888b4c91372d0c62a823309da27120fbcc31167e07dc6134611818a06e42c78611113630bc5a58c5f023e00ec7518d6d162e31c244dc89b02fa10940a289e1168a20f462e489b82fa10944f0889998523a44616439180860e4244ac1870f7d224e2af81368db3016436c83ea912310243884047808e2e1a388c0590e21223644b9157002e0f3206ec28f19822542023c25d0372037402380ca8fcf2e4c1848b6288b3134c22c410f812e11b408791191cb51f1e6a18055043e0f3427d840d0f1f10dc372c2d90a6a2a42023cb5f008e16e400884d30b1e0a6c50d46078372181a023c04716bd0d4e4198412808f011c2c786e521be3df42898353005a0f721a9ca9f00de3df486f858f086200b41a946e58dca2e1226fc02d0827144c01a83dd08260d4e23385130ba60ff488e84df058e0b4c11283530c65037612e81b901ba032a388ccbd07d504de0a6813683ef433c66b40858076021206ec25d16be03742da81f68d7f3a445c241f781ba163c5c68b7703ee3df42f685b91706004427884d30a8e0a6c1478a2483ef2ddc5c68b850fb22e0c66786bf0e7e42845c440dd96be163c37280dd008a013455c802d170a437c7be802507ba119c24186a5032a394206ec7d90dca163c5c28f7d00de009428d8b8b008a0ecc5c6802d16ee2e0c1a4855b00861e3c0fb822f01ba0242372c145171507de6ac8a4103ee1e3a1c7c7471992254212ec083181e031c5c3808381060e3c5b58bb3018a09722a4c9e10a92220212eced504c61f6459b8c0b00b200f42da8c15201e30140c080150686097235dcc0d0dea304212ec25d17c117b62a985471ef90e3e0638b5f01060e3c5c4858f0b721ad400844b98bda12e21c7d0d9082e384c0648b2b00b210245c1803d071e0f1a35ac6730c9b131c436863114fd18ae3f38b8484bb156c204828f04da0c2412e80b28107020c6078083018e2e1a041c08318261aec5b58ed502fa1f645d98263166e302c01e90790dca13bc315461181261c54027821f079a17f43088025083a045c21b84830afa2e0426d804d0b7606046bd86330cf219340b8880f0e222c1430e86b48f0f223460646bb818a2daa1c7c7c70e7d020e0638b8b019222443ec817716be2ae45958b8308121aec5c6808302562d8455c85b70022184c015838f0f0d020e595803d00b21fbc5bb8da3010613bc0c286c3208e095c0c883cb21ce2e223c3cb89098e1e1a448cb5f028a2e1235dc4eb0d751a7e263869e911f332c70186c28d770ed42ad86bb19ad0f164f08881082e18ec7a583c48d771d1c39f87990e4a42a422d90aa871f119c0ca8880862f0e3c18b880e8bdb17b425b40858c2602122a2cfc70aa63eec53a4085846613b404286bb0a8922366098c150cfa2eca445c1b9179600541ce817d175a06bc79048899faa31b2443cc8715792216012872c91072fcc0b485e68ffb025c3fe481f802a207c008487b88da21ea43fc189132d21f61ce8bee885710ac5c5406180c2005242cc41908a91d960b587648287445c0b981a510b2050a43dc171093121e616b8d7e90ef024c4274873830e4222384cf990e121e8a437c2670f991c260028dc283e309e481c817b057607c4384820e82670c24099486b88e60ff2434c02300ae38c43d2413b82962cc209bc309030e04ec36d8ec30016002409b825e80c3157403048618466416242ec0510e39216e6eb8c26909b21346154859860e216a1b9c18706e5215e82680b290a70c6482f8f26909f0b5c426c1190f9114ee0a681871d8614ec36d4847830e38b47384845829a38ba421c14b1acd0ca67e6842f065121060cd9084907b00ec715483b882e3712030c14f08c609b403047c9929235ec21487c91afd20e608f8c14906f056c0aa8be0905b171c68546b39bae30b211ecd450dce08f4766401380262f82120c55f048100362ad828f04d207b46c5800d1b3d0c3631a830c8b33141c416419d862a18d435940f981f2440c8b5819c838715ac2cc81c31afd20c621084368233108408c482d9c0a1c6a02ec05d00b60dd4486482b84de3ce22c6cd8908b629dc8958e40877f09dc1df44f3845e4192030c0610b190d0638a84f32012024c6cd89c705ae0d022c4c4730b11198622e915e80c30c24030401384da004a31bc03f1bfe37a2186c63707f9048e15d827b202a05ac3b2812308763784186866106d91d9615d8764891719142788e9909161d1c1f790348917122c74c453f9efa01bc29f482788e640a2410c55f06551fc613787f107de0efa40fc63f0c8231aa40ec40d0929206e3398a60902b00d42ed81f2825b) (ReplayFast.packedGroup 6 0x2b40dc8019028a0364327805909e6195e89d8c6a89e70104233817721b2423420b86c30366020437482631f52046c279464f815a06e400c81450192190e89d8b4c828b03240dc80ad0006051400c410189da0402091c3ad02450036204800c87a301541e84635876e1fe2089c1690225122e0908f6083bf101c0ef427384e6122a2f3c3ff1d4114860a885208777175c1dd45cb99be19f2129c5cb04a5158612183428937128c3d7410582b60412211ca9f0ac10e666a2839887a7108c56e4113812e044a108d04b04210eee2e683ba852301541e941fd828a07d420481fd169631a45838b0308ce3bda0fec14700822d1c7638b31051e096400a8fbd169a09bc83c4145828a2d0c01c8ec70bce2fa20a2c4090b1e2d0c62784671d8e05dc5f48499053617ac3dd86db000e31542db8fbd0ca2005418b830902a2253200cc0030192011c2048b8316560ed4758873f0abe1c942319070800703642c780190a0a000c3e381fd0646373c148814518d2317c6f98c70828b00e4204814515ee0eb4147855f0f261e8a148ca9508122d145a48821168d07f62c785050f8e07d406481fd0072126c63c8b0716060a4224dc039028a126a001cddb000512260a28c5a80073b1c70980c90a0a01542c78489079a2a7c6a184fb009a16ec6bf867908e212ec0c28409000600e448386db1a8a356c5f98fc118d5000e5a68b4700062cc2244cec71c26032428281fd0072126c0a28c6909122fc224dc409093631822cac145168907f60fe8b4a8b27128433342538b8617242e2825287533f4466d894480f7041c03d432b899a0c820eec28f081d07662ad827713ad006606c8ddb0a0a011c2c7832b00321f1c5c24019971a011c195850500aa163c0ec82bb02ea2e1454f83cd0232350c21484fb009a16ec32785e107520da423886790c6a12ec79381dd0031076676380470656141402a858f170a2a7c1e681191a8610a427d804d0b7617842388679050e12ec0ec8aef12d2252a195cb8d0a0a0cac7638b8d1716190c7d8432b8ab60194204832b1711110602983cf0b7e0f32120c3b50812156c3ce420980de22120afc5bf0029036606c80730c6e301206ccb6b00e701cc10480d902be14e420482411032032422082451bae2d0a220cc27167e2b945708fe11d6109060238b891706032430a8b2a82bf032412086b30882165432b845d0b2610641da840902bd195e6388de7169116566178147167d11062ca8c2a848309240238b890fde2e2c5bb8b830832130427789d121da273a06cc0d9041201cc20480c90cae1acc454824108811ace42d8b428caf10240238b8316560ed4758873f1d8e2d8423187250ab616d45c64595989e31a46f38b468883343c0a986568413082403988ab088201340648595114e16e489c8dd7117116566158c2d167e2b9c22e84c100b200e40e28be500a60f3c1e68fcb0b7e30c41df80148b03156c13a87d688ff045c418420980e622ac220858f103203241048025043e11fc31b85808b27375c5a54581967e016401c81c500a62f941e68097081a184223fc6b31691082623f858108ba130410485931bae2d122c9c4c1081210bc2c98f891f9a2d2a2c9c45d0ea21dfc25486730b2316dc0084209881230bc59f8c29112616447c48593041116065a48c5d185a0fb4638447f952a11fc22e85810b2a31842cb8c5e8b2b1024692832b0eaa156c3658c790e6e2d322c0cc2f18623ec4614447f969230b42c08c70888322c489c80471712130422e88b101922cac2048b8d0ab611fc5c285b9002229cc339888d0a3616543cf87a10ede1dfc3b58441098522c602380c904921fbc5c484c1138522ae039840901b222ac4588241116d22e601f8b4d1e86004245bc0c90b6a2cfc01c85b9186200442ad863d06661fca458c5b90b6a22ac0088a7310db13344368a7d0942345c33385f9121522ae02388199856032445340d9819222ac06c863701922cfc01c8ec717ca179e6e98fc08b0300fc20482330b2e16046d1814902a606142f340d98192092406c87ef0b6e12d64e184cd002103660648b77115a016412484090fde2e2c5c6855b09da270c40c8ccb0d8612d406c48ad81922caa455c073008e22a661588a79bae2d1a44fc7e90a85226e28384291215057e277855f02bd16462048f89085e443a244c3b70812118c0a98fc109121b3465487250b221eea44ac05901b9224e20483b71d263e2206ec40901b91e764328e9884c300e44a94083830a0982039c0730f3a11ec0418893048a3012449c7d918151e762da847b01061e743ec8dd7112520266d88a3d120e31cc0c286f51011224e613913b18611e760648b3f0fb203241228b4280e711ec041879d0fb201cc6178245183d01ce3ec8c0500e6302a43ecc13180a20e61f68c0c8f3b11ec04187d90f3a375c41c47cf98e2317c38887cf1a4920e66178147184d1f3e236908d0e991e763ec879d01922d2c0398b428f3b032459f471198e2317c37a8bf08db300e43df467d9a123f4407d4391968a2d2437a8b3086e709dc051417184ba011c0dc87d906e605c42368ed5073a396472e888106a21e721b9c0c508120e441b9803b023e2254204871117d10dce06283730721184608b843686e73b54131837316610e4659f811f184e2f9401e867c84c310242af828f03da098405a41f783ee))))) (q (q (q (ReplayFast.packedGroup 6 0x35cc1358be9024600521aac40906462aac1d683550abe0a3c38443f587ea18dc61343f5805a01341fa8fc7082e452c29f833f0c6e2b9a29fc63718591226016804d09120cfc56c8a9f06ee2bda244cfc7082e452c5f783a506ee31721fac0130c6e2cfa019c0ad0066011c300800106731f646354033899e00b402680130812163c0568033171a2ae45c18b2b0ab6154c7e385fd082e108400c8b61067211cc1fe829b051e136c2f083f50d6e128400a8287140219144f343f5971a2ddc370853f17090ce60098b2b0812163c5c483a50b3a2e12019c02d009a004c2c7803307ea0ce41298001169a2c345f985531f8e0ddc6b984fb084231842ac85e1074a11c479343f58066180402680130b1e02b40008b4d161a154c27d86b705360a1c7d48f78806700cc19c8053079a0ccc20b872108c600045f9433998aa2fa42ad8d7280670564267847b005a004c2c7803300a60f3c1e68333082e3e6439086d308b633441fe848d09b643f42b685b91fe2207a019cb4318aa00cc032853f189900ce613803f02b210240198e2303fb31440c28473218a07763f88014816703ac00a40138166004c05686b301321bdc12e40b39122004e00180b318161acc0598003002607746ed8c0483bb013c7e58c1315be01342c7883901bb013c7e580930e2a0f3410f80250842045c03f84368027000c0598c15112a301435980ad03ba097420480dd1016004c00a40dd8a0a163c056867d0f0d02ce35980b303ba02b406e8c4f02e205f470881811daa098c1a1865281bb1acc059811f00b2102469580dd17d21d040fe827d184d0a9e05680ca83fb10242c780ad0e82098c2f58e8081bb02cc62a80dd023e1024267814717d205bc00a815b1c5e07f48b18c5081bb02cc02c80dd184d02ce0598ddb009a02cc24491590126077403e84090c9e0a9c6348c2b15f61b7c1f6803b1b460ce462d818718ce070c2398bec854f047c2048d2b099e456402c8243002a056c71781fd030a17c41fa82a6891302cc0ee90d30076376c5bb40b38d6602cc3ec86d918d6156c28287d918d210242c7880b002a122413681370f8e0e7c5f646d9823e102469584cf101600540ad8e2f03fa0614441863f901618562fa8014828305a406981410eb23eca153cbf11da631c2059c6b303ba193c30a80b300b218fa059c04f023e016403e8003081202b469582a7002a05ec5758263016630c44478c788167102402c828f01661b6c3e28714854f133c08f840902b638bc0fe81850be20a9c441461580b218fc08f84091a56013c1e683cf009a01f400180ad0c2a2f9457382828c2b047c2048d2b009e0f341e780030c291ace03e869f815a000c065467d873e1f1a33cc14717e1193e056847b02e118fe63580dd18551856026805900fa02b430a828301ba2fca141c04f02d216fc1418aea8c2b037458641dd800607746058099015a03646ed80030c17000460a460180023152207c431071d077608f840903b909de0508ca31f6d00160ab82770c7e1f92000c409051e254c13780050002215a200d0cd0d4a1d4a1fac3f50ec2332a153c64502b6133c01d8e1b0d861dbc30082a709190e3e6bd8d4280f7025c03d871c83fb38b44834147829e211a0a2ce4d04da44543ba408396821e94183808281030e3c74c407385c201fa00cc14f030e36f46964003815a06e40a2814703fa0264039840f0082106400180591d620d843a4815d0d9600543748081045e046c1734003828e103c20c81fd008206e4056809900e6000c23d805100321fd406483990292057438b913501a6025c5a28aab0802005200cc01901922d22207c1b9015a07f404c80730006051c23d80190812163c2f5840f00721eec36d86dd1a8a1d3c04e8fc102920574028913518a23f3462684ff80a22bcc5f48015012e034c0908fef2019103e06481b9015a182c0fe43999b7236620fec147037202b40fe80c700060e6430a8b828733031c00c8b8883fb031c4564147828a06e420480ad04ba026403981fd0732193c1478147225a103c6348015023613fa327c39901922d1a1ccc145015a06e412e81fd0c9e1e2c89686db002a19941cc464f828a16d40568019037209740fe80c90b1e05140bb8b49053616dc147912d218600442e5801504c6131c3328f5d0ef507f60dc80ad04ba026400180c903fa313c2c780ad0372026400185eb0c9e37bc36e874f1f9a163c05681450372000c03985eb15e631342db812b00221a7c5f4464f815a06e4305c09900062d0a0fec1b9015a097404c8003003231420a2c0c70c1600640a281fd019231cc30a8b4c8c1705140dc80ad00e607f4064825d08120064639832798d62c345a68177064e2fcc236812b211a424c630432780b201040c880a51c461b646d1826302a2046c1179065188d07f60a2913b03f9098609080d31fde0c9a0fec145019207f42ad83b500322e247dc873f1d622caa0fec145015a06e489d825c828b031c0dc80ad000631540dc80ad000603245c1826116850066063814503fa10640dc80ad0032010406c8d3f0e921b2c33c814503fa06e405680191e7e032430541fd8c9e06e405680d90032000c06485b503f9193e05681b9003205143278419019234fc39f8ca90f160ed42048b4d0ab61c94231860a8cf3016468781b301021ba40a4815d04c6046c11786fc8c9f) (q (ReplayFast.packedGroup 6 0x133c8a583fd17de116c2388f391af609d45f240eb827203ac79c40b58116000462b80b51f8e105c00087d917ea052c63684cf08c620aa05ac7d900022fd45a780b518d904de0a580fd8072435a075c0cd082e060a06ec0011f862cd205ac11f099e004a059c173002902c6000845716b5022e04b80d9016603740458af3016a022c5798045009a034c267815901d6005413783bf1f320f9c22d845d0daa1b343698c510e6232a44148105002219ec6d384bb022a06140d381d1016208ec08d8057012103ae23d8099202a1d9430d841708b61c82045c04d0aa63f1c3ec80810a0a094c210808b15f6316c23b8e9118cd022e27d84e7009a034c04b84cf02b203ac00a903302d61adc28c860f1612231c045820281bb02cc06c809701fa454c6138ec10daa332406e8c4f1cb611b41fe83070ab23e4206ecc27099e056406e83b318a613b4075801502d625ba06ec4cf1d821b343ae8ca91dca313406e81fd1d2903f6022804d01a6025c2a98fc70fb210a421080fd18562bec760847710ce1b3463383fd195237847138057055d03f67e38429082e154c273804501a6025c267815901d6452c00a816b056a16c41de9147048e187426c886b118e31c2059c0d9000203f40598c568253100c00081590b3a348c6478185074502ce02685530fb2139c27d8b1118da1adc2678159016503f606c800118ae013404b80010aa63f1c3ec84e7082e2c4463684cf02b203ac8a5801518ea16fc87e886a816b02d462740d981320a9a05ac46d06861a842b483fc8103094c7da83bb153e10843e44047812e011c22882d700f715a46bf40479216014c06984510ad214442ff80fd22d6197c03d403380a63ed454f83cf0852108423b91491119006654f84408027061c11e86f910e5003608f872a800720d46a38736800302b40018013001a000412e809901b200642c78b370536303c1478033181a011c7bf8c12808f16d400c403395be01447be806f21be16d41a940198006003405680010c160972000c00d0026000c59b80c5000600340098b37081202b406c8b6b0abe00645f08463000230541918c0b076a3fda00cc003001a2dac05680d900262cdc56f804d08f6006419181231026302a00cc003001a182c5b5400d8102004c023800d02be02640568032801b011c00980b5099e003420c80c50812006459840b58102011c00683c30006020e05687410ac2090c062810100d7034c0b4804b022604b478e90030281011e040800d000602b434f80450106011c05a813702e219940bf8881035e051413d82bb070604a46a687db06da0c3c0358d06828b0514256853e82e310245f6828f030e12947924137809a43cc57d8123048a30aa05ac0ad0106011c409800c8107003420c84cf01063f5420482408107020c23d869f009a020400683c3016a048c2e89014816b163c05680810536003420c802d0006102400a815b026e0a3c05a8b890ad616dc00883af0c0a190450b894f043a2862041c00d0832133c204808302e209065b080198abe00620b8c00d0832133c2ec8145848a2f92041c0d3028a05ac2c48b7701061a7c5c4855f06b10516040800d0832133c2c780ad002a05145bb828f05360a0413289e4816b062c7f18e750169051600a8eff0da633442a88590826f056c1b040818026020409b80c5169904de2ad80810132004c20480ad028a090423d81711daa06041318015073e031409b8b30848302040068013082602040628081028a012c006855b005a01341e18013000610242c78aab168e133c00c8b3102d23b4c069847301f20ff4670843b0ad9051604c8013000602b40a2824108f605c41ce880b002a05340628b30848305240068013018a2d245a3845d0832056c12080151f1e2cfa0a2c00d01320ed40098003081202b40a2847b02e20e744058015018a2d241f88b30828b00340098145082710640af4145881200342ad83b5002603145a48e79168d0206056808108f6011c00685eb08ce429401680810bd6119c1fe859508260114204814517e6061c71045eb8b2a02b4040847b008e104c006800318e612b45f9846d100a05b472e81b5022a437c7488c608b2b02b4040847b008e44ec00641458812163c72d816d01a63dac43480348103104c00683c3015a16540238b8d099e10642ad8359171205140408b76828b102405680470ab600645b084730eca0054726876d19520a3c6e5814486b300340568047076a10240c5859d1d520d645c24595801a195c2c4cfd50019104e00680130c862caa1aac5dd1b290ade5a48e9116890406121858881bb062c15b4033a2ba05c2006c0130066003408080c500963f2c02680130b1e2aac5a580dd0b2900360198013001a040400987d902bf03145a3400d8066004c0068101818a2d0a006c0c5001a133c009880b002a17d45a6400d818a004c5a68b3f02022cc40c38463001904062ad80131556133c0258003015a05a4575826302be04045a5415f809601341e790090b4e057a019c02d0026163c056803306aa17c45a18af3189e01142f585b518a63dfc6268f7d00de104c86f45f18be200b4026858f0fb22bec19f8c67074a3a4462d45f180260fd63ec8b4686ab00cc016804d0026163c1aa8ab917062cac19f8b89074a1afa1aac47b0066013400984090b1e02b41fa835516862bcc2f5855f0e12) (ReplayFast.packedGroup 6 0x45c78b8d009a02b45c484c9031603e45c1806b16c206bc2328781170a3b942d98b8b002213ac30989990e0e266a07cc001171e2ae4016804d0aa63f1c1e984fb02821afa06cce91173d03460bf8a1d0caa2202059c9c7121d01ee236816d01a6201472d8e5d08fa06d418882dd016501ae04b846d02da034c4028e5b01a2397423e81b506220b7457c404f812e043a024ca1d0ca9011e27682690c95004e00680010026011c6368b8f226e03145a7404780260034023804902be31ac02c83eb100e1b0c63386e70e1a095c6678c2b10160e7c00a820b17d901260068013008e03140099137001a011c5a6804b226e133c1e180ad02ce2cc40b480ab00922cfc13c839f00d5012602581690156098c66785e90e8e1cfc00a8cc90aba07b43308ef507e62d22023c3c3076a2e1c5c684cf226e1064595816716c216c4215873f0e8a3344726801502d6011c3b2845b08e6287c5c44047970e059c5b080d3226e2cac0228419099e0f0c5bb8047008611d4239812d1712147c86f862a808f2e345bb8ccf0bd21d1c00a8cc922160c1c19990b6802700340098b87018a00340098b87189e013c0008c6d009a2d1c08f804718ce3f6436e874f0ec63f3462d8341079a31a420b84590e65011e0098b47023e01640068b87189e31ac0008c6d15f601342d88c69008e21dc2d98c2b010a0042023c5b1168e01646358c5b0806011c1cf880b17da14ec00a404798b6100c5a38afb009a02b461586df008e00ec6d1818717d9004e02480c5002501863f48e868027012426780ad002631545a1811f0096018462884071c5e3f640a3814902b61b6c5f480ab002a1c340698263022605bc0968c271e3a07b480187e31de901865a18c55099e0184613807b18a60ecc124823309da2742030c39f101601845f4407b800216c462b4013899e00b40268001002631fc5a6811f00f631cc0c5840708ba3d640a38c6117e60d04040819280f72d3408f800118fe2c3402784cf005a013416b84bf17e6034c43581691da601ec07c4013899e0134000811901b22d3c63a811f0316101c717845d17a63d640a3815b085a318c5fa80130029036608c85b101b2202c00a84cf0be90366016804d032603640b84193809e1c5454f83cd0faa17f46ca887508f213640b484230a3e1b2206cc0590326036444c419398e230bc7518c5e8233013c2678001015a04645a7811f032631ec25f8bf5073e05a461980ab046613b4131862483272c44027804d0a0a16e41e78c3320120044273863d0aba09a4141857917ea1e5c66891068233133c31f8118828b047c25f4119809e00b416b85b1099e046408f8b4b0e2a0f342fe85b31fa2199c008863d0c262a7208cc02d0b62133c1008f1d023207f40a2411985ae013c0268715153e0f3408c85fd0b663f446ca88750cce00440c9852f07be12bc19041fd80b202b42d884cf03fa12fc06c804d17ca2b9c0234145955601340568047168a2cc40c3814f02890806267804f005a0b5c38a83cd0bfa16cc00886670c7a24520fecb09009a02b462f8047080619e20d3c4a107a105c65a4829916890126016804d001a00045c18b8f054e05c45c48299170a01240a04171809a2ae42a98fc70bfa108443383fd05ae16cc2378a73002232b43338487171505167168e94827318f43098a8b10e2128468b40eb80a60f3c12a83cc81b300ec665823309da1b0c37f90b4816b133c0008ba5165a062c2038e2f08ba2f4c08f814702b63d642168b69172e2e7c009c019043d003600680b518d603ac62a801318c23a4451e8c72802700340758c55016a31ac06c800118fe00b47be8013015a31cc06b84ad17e5043e16b80b281d7003419c80b5801a02d47ea8c54816b00340008c7f161a00b402680b50aa63f1c2fe8417229631cc16b80eb021e31841bb863917e5043e86f840f0ebd03ae0008c7f005a3f1c20b914b18e60b5c2a98b0d009a095205ac00d08ae2d32059c46d012e2be48a64033809a00ca006c001001a010406c802d016a02cc0a58f25095a389470c86d3105203ac6388c7b18be120c2cd8f7c81d700042dc85b10022318c2698f7d008a21cc292854d0f1102ce00680d9016a000405980eb021e385462f8e91147a31c2087c02d1efa043c70a8bf0821f11b42cd83fc81d7385463d40b38b6203ac00680b500022fd40598c631d2228f463a40b3801a036405a846d00022c44016804d00823df486f8f270b7214942ac8011021e10c431980050165043e00680b5015a043a075c00d000216c435c8c32816b02d47ea8e1518d102d62d880011111022e70a8b4a801f2fbc4038b30801b026405a8139001a05140078b91005a052c17c80a1189a1b347be837118a2004e2cd8482801f04e404580b5001a05140c3814b0132313c267837708c6004c626811b00de3b94022809118a608bc0078c270c3603aa007c4ed001d051609c808b17d1003609c808b001a04dc5a1400d801a2cca09cc0b50116036409c802d1f8e154c02687d9028a13ec024817115f6316c6bf8e9105ae319a0b8c02d082e01341bb914b18ba2bdc43c40499f8e10842a9804921be01bc54f884f0a3e0d341018090828b3f1c20b814102e2133c0a2417198561c8c62d414582960ddc231820118510506772875e82732b640168fc7082e154c2fe804d0fb210845f682ed10ce))) (q (q (ReplayFast.packedGroup 6 0x4de2d88c1281fb02d42a9804f001a16cc0998707182a04e400840b5801a302c2d78133016a031407e800d182a003459b8eb10e8e1e642ae8c0509e209a42ba40fd81fa003460a40fd826602d4062800d026e2cdc75887490aba0034405839f002a2f8441b80fc826f15741da800d166e3ac439f8a21182102d60068c0b0b5e02d4006804f181e1064020800d1a7e1d2436b8d5b182904ce027800d181d04a631e857281fb09b42318132809f00040068c17009e03f4091c17d0096182406288a481fb1f6407e410189ba184207ec10100fa013c00680ad02fa0e745f080fd01661aea07ec00d01fa304a080c0fd009e0034056817d073a03145f08b3b167a1bd40598b3881fb013c00680ad01fa0e742d780591816304460a828d03bd03f6027800d018a2cda027c001001a305c3ec804e81bb025c23683fc809f16bc2d8800d016a013c6058467001a010460a8c1309d61574137908a809f003460580b5009e0ed40068be1182a304c60884eb080e1194401824e816b00345b5404f815a00fe0278342801b000401f8171001a02d45fa8193099e0514032c001169d003606280b500ca00340b8803f000205bc2448c6c816b1f64032c171000202d40328b4f18ae44dc0c94065816a019401f800d015a119c06e804b02fa22940d68dae81bb00fc0328171016a0034794800101ba2ff45cc813716a90376000846701ba061c07e908d026e16f40a586f916a643ac5ae40fd830e00045968b97023e00f479787bf0612053436183e71a4d03760008b690ee2037205ac0c5001a16d401f8171000203f462b8001111202d207ec00102e2019462b817100022e3c07e8a3d18c503f6056803f02e2119c0d6804500de437c26f8f7c816b00045b48167174101960b880b5018a03640008065169d03660008c5680cb047c01e8064816b003401f81710002050405681af0b6e02d426989968107009404140b5828e2eaa010c02100521fb2058c1c1113a057c4964083a1be0f747be403f801a05c401f808306be040407e800118da31d414c8c628107020c01f406580021a8c63a403f801a05c406c803f0162019404b886b0ad61594094847301a644e409180b500a602b404b87f70aca15ac0008457155a35fc2be890a816b036404b803f001a05c403280b10ad621ac2b2812908e6034c89c80b5024504a67da8a9f009a35fa091c56b113600045628ac3165a2ea40e184151afe2e7c2168dc508063bcc5bf83e90ea902d60008b59192600e410b87a90d8102c60008171007e03640068065016a03f40588e91080e2d5c39d8c928163000405840fd80a644e47da8a9f043e0f3c21085df0b3102d60008ac3016a2e82032c68701b100fe00680d9012e00fc2a9857d10d500fe07e80d9001a05c400083230aa63f1c1d284f70a0e105c09180d30252100c0328e9116522c9c64b8c3b1afe056401f8ff1013a388c62186d5030a09c466490690e420c1c1f78f90825332548a58c92824700045d08ba505322e7a07ec00d01b2373c68140d982e2000406c818b01fa32345cc845716a903f60008123008204a479786ef0d8603f4131826704ae05243068fe90f6d04a67ea8b58824700045d0913716590416236809707fa1a9419e40d9831605c4006800101a603642398123025232345cc826b1f321b543698731105204142db8c90825304a47ea8171032700046364129800205c45c74123812e21ac2ac8473008a034c0008193024632346428b1d163605ac3b290c5056a397461b81a105be099c11581291efa322a091c09710d615647ea8b23164a32240918b4118720c1c13381ed19623c320c9c473008a034c04b8001158a2b0c5d08b99172e048c0b590c516fe0ad472e81850342010c16f822b1efa2e7c75a8d8281b3062c0b8800101b205bc62b8157000201046368419073231d20b7c001171d03660c58171001a000406c81b5191a321458d819302dd06d60b88001036a056463641b5801a05c40208001015a06d40b58eb3032631b420c8e65073232520c9c045012e0f5486f8f7d0eb6064a0dac0411912310c20c839881b3011404b8001158a2b0c06c8b9721be3df40c9c1230f85062e00690f30685020e041800c82e316bc006416f8002323c14c8c8a816302c464b40d9800203645d2416988ce12e40098dfb06b901ee23388810cba12e47be807b0a4a16ea0afc11b039a03e20a3cc03193612b46484141830e062c5ff412d812605f42a44119809605a4452808082273ed438a89c706aa024c3ec83410325043e21a90f921dd01ee4408431009a1952027c46d224e01ec3fd804e81f322d44c981c7126101ae04b8a348027119c21c880e801f052c70c400d8002004c006800f018a2d3c0be806b0fb2315a035c001100e00f47978c750d860bc44f0400f80260034007804d0c11003e0068013015a0e74007806b01f200543ec8b4318a221145f440f983021f645a18c51107a309a007c00d00d6004c05680f902fa0e740d7800f030e043c05982b7023e201c01e8204821f043c4058015029a24ba087c3c307662bd44cc40f9969a201c639406b818a003605680cb001a2ae40008b8f005a0134009806b01f22e0c65d8fc681f300045c785b11716119c01684830ad20b5c55c8b8d009a0f0c275804f15f22d8472882a3066233ec00a8287140227da035c013001a) (ReplayFast.packedGroup 6 0x1fec20b841f0ca21b0c0d98a9304c608bc1258f6704210296032800d0b6a05dc00180ad05360ed402c8001162231d463d85b70256172c0088bf5098e184c0c88ee11452094405240d98006003400080c7171d019609080650002000c63f4065809e03f406c8053079e139c2ae8738809f013c00180648267014c7da821f004a11fa07ec0fd0243031c00640fd81b203f405a8001000631fc31d804102250466001800118c6349463a41018002000c63a80030002318c37a8bf481fb000c00080d918ae000c0008c7f01fa00040018fdf18d903f6000800318fe00347ee908281b3000c0b740b581b2000e2d78002811743e46f54003801a031c0014033a0be0c641fe402b88c6055483d4003811600ac00685b100063b1c2d98b8d006600e405a8c01193a046464c815308c613346bb8fc0816b022c015800d0b62000c2d98cad0b66004430980b514f613346354033801a03242d880031699001e2238f38800700ac045800d1d8e0464001813901fa16cc00880070c7a21b2003cbed18b6100c1db805904de1ffc2ae80070d9a2d443a6906080070464006808b00563b1c2d98cad009a04e407e87330072000c5f8803318d1000e54f80030c2629ec43884cd05ae213207ec1390056003404585b3195a046476380c900222d2c5988b470c26054c31e84cd12e62a740ba866c816b013423387fb0c2602d44388a7b089a32ec53740b5809a119c3fd8613120621c40f18cbb13c102062e490ac8067054c31e84cd05c500ae0158c730b6202d4015808b001a00cc04080fd19de31e401c800d18c23f3411c874d0eaa046c6a2876f0d961b8c39b8def0e2601346358c310516061426090330b1a1ffc49d809c81fb318437a8bf2810300ac5c64033811602d40158b8d0fb200e402c8c6b006607145f940338066013404040b5805600340648b4c805716c40158145011602d40068c5d18e20edc20180c9169200e43ec8c6701fa2fbc23186c51f8103f662e87d918ce2bf4069800d02c600e420183b7000215741378d5b1ad61b5436686c30e9a1e646728ebb1aa23c04274845f08c102d60158145011600340808059007202d422e84c1038a0efc00a813318be2c245f88fcd024203f43a64121809a025c0b280d3024240cc35b90151fde358434c84a709f6088c24540b5801a01340998b0918d202d438841338b660044656813282030034026840701920e445a28aab016a0edc2178e8f168d00ae045814101160514080800d019201345808b4918e2000c61685b300aa0ea46a184fb00220f34309802b07a63e046334101828e130422e808b0b6632b454f8145009a00440af8059007207143c1801502662fc404b8ff100a63ed4210842900f20f3c080842282bf16cc008800d009a051c04580c9028a3ed420b84c30eda1ddc86d86d716623b040408b3e828f022c2d98cad002204cc3ec8c68828b16c409c41418a52223209cc139011600342d980c908f62e2c0088a730c26050412487ef139638d44e441418752350c0158a8b0a1a164a09ccb8702331f6404541138aba09bc3f940fd9a8a20d461740b5812e3b6406e856907a5022e0458c55011603f402780b50b6604e40068b4302321b543cc8113189d04e65a181190da6334400680110996180a08ccb910ffd044e0bb8112816b16c40458c55023203f4045804f18a2314c05a8b4300b200e40018c27189e313422e84c1038a08e41df8be902361aba05acc5118a616cc00680b5026f0044099c4c71aa9046607e808b023216c46298c55009e2d0c00680590072000c0268c51189e0714613845d09822fa41df816309fd04660458c550b6203f404585b3001a03245a18af318a2314c00880030232131c3098c2704c610f453d4119801a2d0c6288c5300b21ffc00186cd184e32a40958dd917d103f65c1808b81fa022c08c800d02663b1c5f981371e7e31aa09bc05909e60512099c00d026e16c409c805909e503f60458119026600f403e800d0282318407e8c73080611ec4048327186105060a090990e921d547588c5b1f9a319a0a0d0990e92335c2d887ce8267022c08c8133028205166188de70b6231e20a0c1330b6204e657a83330f6904ce006804d00fa04cc5868c73080e0c9c687815302ba2fcc1308c46826700340998137a1321d2466b8eb10b6231a2099c5b102661b3c36d4133a1321d2466b8c7116123c540958bf0823316c408c808b007a23fc1e487490d9601645bb8ccb171504665c685b1011604645c58b870266098c2d98011087a13346aa4133971600f42d98a730af504660068b8b19ae13ac3a3879902322e242ae8cd5140205e41e2411999ae1cfc65487131e2a1aaa05ac1770b95022e0278b4d009e022c05a411399fa2202045c5b1011503f66308c6b0fea31ca05acb2b009f0324006c00d0002013c60b40799afe3ed2027c5af001a04dc0068c1501fa003403c8c0d009e30140f682691d49013e006804f0272303c05a8539012616cc1d480110c2618f440581a7151503f600680fd166d01e603c800d026d01e605a8a9f00f2013c29c813901261c5480485fd02321f543388d95022617742b484d90b6621d41ef8cdb0cce12bc2d580ad052e0e14099832b0021046605a813901262a7c07e800d015a01344058119109e2f8442981af1822263400a4139854e03f62d7800d01fa)) (q (ReplayFast.packedGroup 6 0x19d438f880e8363209400982d50d050676177881c830317bc333417b8022078c33981c280f344e42d78c87012a05ec6fb85650ace44bc2e9807882f716bc897815b07ee37b464384f709fa327c37285350ba61ee4169871b036105ce04a81950929056e061823c82ab099c59f414f81862cda098c03b019504b646a88d3088a2362073c173033900260048d8481af3e646698fd6814f0e2c18d838d0179024e05f803b8b5e078c049820b0076376c0e6403b814e0904049820b018e080c70881490076031411e87411d3e08e2055c011075e18142688a5a814f16d402540938486005401d80930e8208e2049c0c7040600ec11d804d01260534884870f1daa1964668824120ba118c0e1856b01b2347c0e6404b88f602640aa403b818a16d411d804d047a00ec053858f012608741f681af0156012c0e640ab83da098c098404b8e2a087c1e684f703a6035c6e0403b84fa082a000c181025a00042ad803b039a133c025801501ce169a025c03b039a031411e818102f63fcc131804b043a13b47db87050c95012e01d81cd009608ec026812d00020f3c07585b92012139c7f88011082e053c11c403b80960604062823d007604b400084f102b605ec05582632075056e23d801502b60954139419782b6133c4f141818302202c10541818416005409680010ab609b44b187eb0f22070c0cb839f047104b606382028003026412e824103ee09e410581810ade16e4096800084f309e412087d9039909e612083b50ab6333c39f90550b0618ec43d82391cda218c0e14271807a133c033414f829e0512132c5f90b2501a67e88e351ca1019e7588419023e1d243b386cb085a0fac02b83e0801310bc1ff84190982117439f87450e961d743b48cd11c020f5c2f384a908a62164242800900ce01a41c086210bca0bcc7e783b90e52135c2e0407780ee4092030c061215d051e13d814708022874284851484c3025424140018002222a12ac0010ced094e000829284a30004563424b80022b22123c00117ad09160008bce848300045e4423d80022cba11dc00115a108e60008bac845b00045d7422380022ec210ec001179908460008bd8841700045dd420580022b32101c001176508060008bb483fb00045af41e380022f420efc001177107360008bc4838b00045ed41c380022f2a0dac00117b906be0008bc6835b00045ea41a780022eda0d0c00117bd064e0008bc0832300045de418d80022efa0c5c00115a9061e0008ad282f30004565417184b2392c29041698a1a191a088c111102a2092044cecf0da620a404440f78046005c07b4165834a0e8a08bc6eb0cb2332436982ab1de9035e54886e5022e1414270407b82c60304002c00115a201342c780d701922ecc016816502e22f3403d8005178901ee2f685531f8e107409e8500800b00040648bb3018a2d7c0b88bcd0b6a2f3c016846700220ff42ac8041000a00540008ad1054605fc20f888100f605a20b8c0010022119c0648bb3005a2b4429c85bb032a39447e884e482cb00040648bb3018a2d7c2db85b9179e2f340b2816f8cba30620b2c0010b2e2eec00a826f02ae09dc39384e71a862f1206bc00102ca00440b880d70b722f3206bc0011f2e00540628b5f01922ecc0ab80d7000214e45e5858f178e10bc28e8545178a16dc0b74171819200045e58bad176606bc264887e82df2f3c0b3c26f0e4d05960008bcb0ce61a242c784c702ca437c064824d01ae00045d98bcb035e2eb40c489a682cb00045e586730d12163c5e38165100a2eb40b380c91765059e0008bcb085e06244ca824d133905960008bcb178e10bc33986890b1e27ac7378a7882c700045a380c1179105060a083fc825713ac76c8fff082e18ec1e587950255057e34d8a7e82ab07dc12e41478bb6171c27c89d8828b227c7434141861604e425b413d8bae11c409c833b096d04e6238862f07f904ce2ed856d05c104ae27590a881b3014c06c848e824313240c48ef10d9a1b4c3ae8829095639841b0411b84de09da08cc15d0b0d040e1b98cd30d0904061da88651d610226267808881fb002c1d040d988420f3205ac55d1b1d02962d78c5480e734dc1f7812880cb18f4268895c80b3056421f404f8bee1cba006cb8d19ae2e2a003c52b0459000e2d88af48003001c0008003009e0194052913900e6036401c800d18f630cc39b86c30d8235143a581191c263b1c6368fc117e9001e05a800d01fa3b1c05280651b8a105c001804f000201cc06c803900b22c446318bf5075a0edc201815308c604f400a86c30e9a09ac6b6800707b103f603280a50006013c06c8039000202d46e28417162231d41d686f1073102d603280a50006373c0c9407380ca029489c8053000600041ea8fb5043e1d6c1e785b7084213dc3728437009a15f40398103227232b441988710bc60632056d13900a63ed46ed83cf0842092473d88170ad604ca052c0b500020034001806501b2013c0528d0f02ba00e475887490d9635b408d8a93045e02b436b8de3186502b61738014814b013c06c80a5016a01942da8003000230cc6f38c7a814b000c0008c57009e0364001800118da0194001800d02ee029405690d90b7a220420f8168815b003403280ad014a0402056c17708da034c8798e0e814b00340bb8051007201f403285b5014a119c86c8881211a) (ReplayFast.packedGroup 6 0xb411c822b029603345d38f3b09ce13bc0e1820b13c20384109415b818a07f20aac08d1f8e0732087c5ef0c390236064822500da089c0228091094e00b41014007800e00860648202800f01b4003807d018a07f4010816305b214b41ae81b90a4e089c16982c7059e0b6c2dc854b07620dfc224860501d2129c20f83f915d10086112822700da0564022809101d200842534007800e3f1c06281fd0a5a05540e64007844a06e4036852d0a4e089c1148007059e0b6c03e816302b602342dc854b03f200b406d86f313c2043c24e80d506fe1954302415b844a0b4c16382cf05b601147844155899e089c0368e65065e1cb41164097836a2a640d04037807240846d58216803300dc00c80970385053e139801082033cc41cd40b582b2022200cc1e3080a117424f80a10ab600dc0fe80130072013408084c10c6a04640d78015016a141410582751f6a006409dc417033208e205ac21d0f8e165c10540a18026078c050845d080a02d42af81018202073205ac01303c6028405a821d027609142db801303c6028405a821d093e087c6ed824d0492053c0c984c10466270a0a7c673041608cc4e6413b88ba37d40d740b58b6a0912057cf4d002502860e18079812e00de01d81e300020912009c23d02aa02bc00980c3166e3ed401b8b42802702d43ec8b4300f202840bf8013018602cc12e855d166e055405781dd1692056c5989037202a18ec2c18b3e816b09742ae80af03ba2d2c3ec8b4303a61e6c66a40a1829e055485d80af03ba04ec59880a10d9a329c0098b4920ba005203cc079169a2d3c0aa8fb50aba2d0c1da8243015e07740aa80131692101405a857508ca1e445988cd90686396c80a8307200a2cfa121cb43076a02bc0e9855d02aa004c2788b49167e01441218b311cda3c12121c34f0685056e264877d168904fe7ca813e82ab105c057815b02aa109459b81dd048500de0ee8037168d055605781dd082e0552121c01316921f345a341dd80f209bc5a640af84862caa030c5c521e1004e1218b2b04ba09bc009403782b22032009c0130b72004c0318b370b6209740088b4f0ab602bc0b181590c7a01843f28417006e0f340e940af80260974057809f1d82074c2828b3e815f09742ad86d50f3215dc890863b18320052009c1dd0b66018c59b80131f321b4c66880af04ba2d2c3c28b4300c62cdc267860700a63db413c401380262d1a13ccb311d920f32057c063015d004e03182430196077413581dd04c215a404a85b308ce01e4026844f096e004c0ca817f033907765a58b4f04ba02dc5a187d900c62cdc12e8163099e07745a7825d1696018c59b8163099e02dc5a1823d1eda2cc423187cb1f6909ae04a8f5b225e3c8c776859b0f7212c41fe425d80f22d3212ac30d063507de0d281fb0f66209a0b2c2610b0a22020aac1b3168504862508ccc815f090c0654079847a090c59580c3166e01e45a18165166204ec79286d319a2055403c8b43047a030c59b8243165605945988f250d9a025409083fd0ab214f45a78d75169201345558f290d4a005401989e11d7e0c240088605015e07da090c079168608f40618b3704862cac0b28b311e4a1b4c668813b02422d2423381559d2e2d1a090c079168608f40618b3704862cac0b28b311e4a1b34653813b20ba005412a8b4708d60e0c0aa8b3f024213542028b4b0b622d3a12ac079168608f40618b3704862cac0b28b311e4a1b4c668813b1d2d059603c8b43047a030c59b8243165609545a381591dfe1b4c668816508b6347a0b2c23d01862cdc1218b2b00f22d0c12a8b470a7a2d3c39a8165169101e611e809500f215ac0268aab01b101e61fa823d00f22d141db85af169e2d240618b3704862cac0ac8e6b0d9a1db40508dbb1076055212ac04d15560412121c0bf047907de2698a4683cf025443585a5222d066e6058d0f16d505d61198c0482cf08cc61441038206059c03181cd047a080c026823b005a0cfa0b3c03b03fa018c095cfd50405040e03e803b012f032c031c0c302060734031803b03fa025c79f8ec70471018e081809708f6030c12281cd1d8e08e412a81e702a609bc03141038186079c064810302b6030c2da8097043a376c10582490b6e08cc25a4103812e030c763810302a608e2081c1671d8e066c2d880c9012e030c11e82390b6600e410e8011099a184c0818015195a04aa0b3c0c3048a030c0f181671d8e156c01c8097018608e47e086d50f32014c72383ce82cf03240ad412b82ea25ca04bc0c303ce07dc04b80c304f2090c554825d039a04ac13581e28257010400a812b02ce054411c42438186090c1224279812e030c139c5b9043909ae2d9809684bb384c0fb424383ee19ac04b41f78186090204bc0c30482030c04b81e7818e07f204bc0c3012e09bc70990d9082e06cc0e641d3808200e45a141b188ce050409e81330361066e0618244832b119c3fd8194812f030c04b8244832b27842068632812f030c0ca80970a62078a0cacfbd0b1e025c2b581d3032a0cdc18b819b101d074e7de8014832b0044135884108ce025c1fe81d3061205440ca81e7093216144a3419588ce1fec0fb89f513de1a6c0ca89fa83ef119c1fe858510bd074e0618238812f3ef40618097002200540e9823904d60c2430f8823109607dc0f3884883ef1a6c671885083a7)))) (q (q (ReplayFast.packedGroup 6 0x1c00980391d9a1b4c668815908f601dc2468d2918e6207c7b68bf281330004023803b1bda13f42738b8d0a861e5c668910716c23ed420b8145098605244008b88808f00040618001000e004c0238001013237b427380c301d6304c07e8c170152305404d8055015a01d401287d90e3a0bb403d8276815b305c606805f04de063a054cadf009a01f46f6850b015202b408140fd8002030c07e85af182903f600080c301d62b7c02680391bda139c08b8c110136015427d8291079a303c20b845d09820efc07e80150d6e0bb204dcc050152026a08bc001000a030c0758c131bda16cc66d80110c2629ec2668127181d03ae0008adf009a37b428284fd180a305476086cd0e96045c60b8f6f181a3f34608801f01d5045e6f684fd182a14146028ec10daa1e6413a84e71f6d00de7a6803718d9040e43e8c1681fb303c1cc8c1081f3001413240e78e3231e2070c9b1136a1a5c4d940db8642036c34b86910d3a29b206dc0db0d2a1a6c55340db94d21a3453540719d0a01c206ac001017608a409f40cb800a051a064c4d303ad031e00284670281031606a84f481833a0c7368b9e817f0b247224077807201da038c00105920b540cf8070816f351c84b40b38a1613f412440a982ea304a050c00100ea079c89740978336303a04acfa915de2e3203cc001017e01e403181f701233db40004083982a01ee1378b6a80f300140008473015206944078483222619fc25985691ea2039c0ca406fa0220002036c00508ce1fec32e865508620502027c33119d6394201fc03f00c600ec025841716d63f6c60a404b85460052022c0050bae04ca01fc00500c62f8418e8033007d006600c8000807f018c01f826d182900fe184831d000227c405f828680130004004803f00c60114023c0bf16d50116002800100c62f842338045000e004c3fd801f00820264298804d182a3ea41438015105e054412c83090daa1b4414581171c7233243a1852103da335c57c8185180a304c72888110cfe01c411f8668808b00142988063182a09bc0d98417054500fe0108c10807702fc000400980123084010c0c30001006606080128013018c607400781820002002c095000300042da8001008a00142d78018800b000401d81fd000a0f5401f81b9000e0114036901900c600841e1812504ce0022022c021048100fe0108007000200ec0fe812b0481008600080210b5e11ec03d4021800216dc2d7800507aa01e40f1803f008a0fe41ca86310042025a022c0010b5e01e401d81fd03c600fc0bb800507aa001c00985b7107e12648468fbb0f4e1d348108096800f08740e680010b6e32b402985af000a0f541e78533000216bc0f18005000216dc28e85e3150d001600280010b6a0872002c007000900fe0988000800f16bc000400583c614e4000803b03fa15bc2c78005008e001c01f80a102063f1c19183a5082e06440d3886f038900fe2c780010316061c108816301b2087c03e85d70baa01e43c74007800a001c0b1807d007d00a6430840a800f012c02380050b1e14e4000856f0142040c022808321be01bc7be82090052001c0228001007614d42ed843b0a3e10dc04881832091012e0238005000200ec0fe8211034e06b40ac81030832010474481c4808f0014064803f8b1e00641204005800a00860bb80630002070c2db8539001f172c09b4005800200ec8a780050025000602382410fb2003c01081cd007e07f4063817d018a087412282030026000401e81e3024602cc0e18d91035d00fe0078047007e08742d8807a807f0264007821d0196018c0e185b10b72053c0bd864c805b036c25384968043011c120400f801e00840e6800f0406091406381fd2136004a007c1b9008e073401681fd048209140078239007e09bc05b81e2805b073401681b90a72011c120824503860e7406282390026047c66b87450e9220a43658d1b010e05341178233002a07c4105402d837214e4023802d009e07f40258240809f091400a826f02ae0d12025c04b0246078a016c1b9008e00b40fe80c50482048c03c402d808e0104120802d048a119c0bf83fd09d6220407085592139011e08c81cd048a03e407e8013009e07f4063820319ae1d1c3818197002a202c023820a8233013c0fe80c5009e07f4063820301f2004c122804f03fa047c08c880b0416011c119866e8233133c122804f0c2a07f207ec04f02b503e602781fd043a16c40628018801306440c6820502f20022027c0fd009e03e413781192032080208cc04f01f209bc0648013068e073207cc04f048e106407081b2809f09141378053079a05540098019025200e403181c30982117408c801501f2014c20b819904720f3c10e847b0b660044656804f0c2d03e611d804d00a614147da83cf0b7e03e409d415581fa0082094c099019503f60708fd5048a073402980fd09ce0f3a07ec55d1f321b543cc8fb702521ccc0f140f984ea082a058c0b1038203e40e481cb116503861378244819b10742bf87d480f701f403d81e2813709d401c8ec10e0203f4368408d892e198c24e406d8082106403683990136071403181a680db01640a980630446094412580090459001e03682270e5a05540ad80c9000e02340ef80591a1d02360aa815b000e3f541204007819205540ad8041008a01b4113872d011a001c1128203043a) (q (ReplayFast.packedGroup 6 0x2e0c0e980130042302c0128c4d042e1b0c6a2861b0ffd002e0058c51004a313401d8021000e2e0c605837d0025002e005801500c6302c0128c4d0076001c5c18f530025002e00580211815002e0498b830016313c0298f2918a1014e0128c4d06fa0062012c00b189e2bcc026802518a2001c01d8013170600e40108c0b00a6041402a40538042302c01d8b83000e004c01c802518a2014c02acd4117d1014e62a800b189e00ec5c18007002600e403a8e5b01ba034c183861b1ab61b546648ef503d607b41fd8051184d009603a800b189e119c0038013004a04cc407803b051604ac09881390d062e0c01c800b189e05bc00a806f17d209645c1402580c6302c0058c4f000e004c08f818501fa2fa40128ca719b200ec5c1803902960274369882903a2134c008816f0a420052012c0070026009401d8b82804b1b3407e8be900c6210c605400b80aa00ec01080071706302c0098ecf0daa1b4c3cc8cd1004a002c2ad805318a6165c0ec8c27002a016c62890251aea105c80a8be880b7002c003801300a6314c01d8b830042302c76786d50f3200940ec86d310521b4409a803902b22bc45768d4f016a347402d83751a7208d4344810080a700ec5c180211816001c0098053004a002c2ad858f00762e0c0108c0b000e004c76786d319a201543ae815b027e01dc62884c51eaa10146ba801503262fa41a6816b01a901de2dc805b8042302c01d8b8302b2001c0098ecf0da620a46a7802519a2004430284cb01222fa2005cc570016016c0948c4c80b700ec5c180211816001c057400b98a600942b7803b17060084605800700263b3c36988290da204d401c815900aa33645788aed1a9e02d468e83751a7208c411a800b00b6094c30d825a804b00940528c56804b31542da858f0042302c01d8b83000e004c05a81851e9a31340998c551d9e1b4409a8c531a3a16dc012815b015608cc64f8ab5184d015601d8b830d9a00846058ecf0031014e7a68c4c808f098c196836d002900de1b5836905760a12016c1450979007e01d801f005a00dc04c8047000e004c5c58b851712047c2648329082e014c5c78d710afe2dda029c037003e2e240168b85008e001c009805f01322e2c70087510efe0ac45b087550d96132408f8329082e2ae40268ded1c3a2ddc7208901011605a200fc007002600dc016803b170a02645c5801f171e2ae402680471bda047c6b88b770a16014a00fc03b008e001c0098037023e37b40268ab902f62e340168b8500be02645c5801f0b6600440428b7700aa38f2016c09900ee06a409f802d022a37047da402d827e056c09980990b4a040c208851f007600dc0238b89005a2e1c26280070026047c480402d9bda056c0168ded00ee026409f81150b5e033421b40779bda056c04c80470372001c26c853522d600dc01d8013023e24043ec84cf170d014e09e80451af500de01b8099008e001c0098ded009a3ed420b8421084a014c03a8a9f1d6e022405086df1b2a01dc03f81e081133ed42128099011231a2050c007008e3ed42128ded0a1606b4368876300a604fc2168417002602640dc84e7016631ac08f84590fa6004463385b3014231b4176811a8167001c0238fb5084a37b428581ad0da21d8c029813f085a105c009811f099e1152029cfb5084a37b401b8047000e004c01c809900a63ed42128421082e013401b8099008e001c0098c5f15ee316c0b3838f027a02b2029c0530a1638dc0d6405380263d3436f4037808e001c00980390e7a001c6f681af01661f6405b8053009a011c0098afb023e00dc62d83cd01b204fc46084210346147a01bcafb009a00dc1be817b18cd06be3ec8047000e004c7c681ad802600e47668d5b18d502de0238007002602640d78c79016e3472044c099008e001c0098ded02b23d340448c5f030a06b20d7c0991bda139c28587c1185d06b60ad802d8b4204ca002c005005906ae002830c82cb001412a400182ca00020d4c26b0001029e0538000834f07dc00041a584c20002090c0050241068e002856a82e705cc00041a1800a06c209ec005027904e6002813882d300140b44111800a04420b8c1710001067e002859280670014019419b800a15220a1c143000106664438000832f001431841938fbe00020c8c0050f79063e14a8000831b001424d418b800a0af20c3c3c10001060e0fd8000803f007c000417d800a153a0bdc005064905e60028af882ef00142344175800a0b0203fc00500fd041e002810682c714f4000415ba25e00020aacf930001053e8868000828f3e2c00041459cbe00020a0c00520fd04fe791800082771ec4000413786060002099c7b9000104c680580008257001425941299ede0002093c005094d049600284a28247001425041199002000208bc1a3000102f605e8000820700141fe4035800a00d207ec1a5000103ae0d58000818706a400040b98172000205dc0bb000101d603a8000815b01dc7a68c5c81330264054c5b900210266000803b1bda13f40238007002602643ec80a9171a31ac63f80391d9a3dbc3688ecb18c102a63ec8099007637b4282804709ce16c4032cc33171e31b413a815900c9026601d8ded09fa141427380990fb2026e5c38c6b0b0230aa04cc6891bda011c003801309ce134404c80391d9a1b543cc85430c9200046f684fd008e) (ReplayFast.packedGroup 6 0x203a03dc46705d20bd415c807a80fb0bfc354807b8432203a03bc06300de06941d7837b0d4e0034031806f006201c403981a5003e0ebc03b80511836136c2dc804e80ef018c1d7868913da0a2410384930fce00fc08f88d91192033c46d407380c60ebc358888080e30bf413f406f80c600945b540018002066a035c07d0491013e00f804e80d3056406b406780c6069a032c1290351017e03a8a96808703f47744013953e2c7a003cd9d04d213c40f68cc3008615742b7828b000e004c01d8ccf0e921b5c04f8ab703fe0b9415087471992097c1bc821b001e1d1441480090266061418382ad053e00542c1863b03ea0a141b6814906ce0e5c0e7811d196a058202ec81108ce058c42a4025800e004c01d8b87099e009202dc075112e14943d5849309220ba42a68547041e038c07884e1006900de007800d0076002c2da80299faa2e2a012c00f0012002c01e8066801f008401d800b07862dac0078015004a11ec0ae8096804b0024010800d1826056c28d80750f56305c607802900de16d401240298042003460980090b72004403a87ab182e1ad4608400f8042003460985b5001200840068c1302b6146c03a87ab182e002c01d8b6b0786003c5f0802508f6054c04b402597c230542ad800b076a303c2dc8011004a304423284050ce61f82012c03f0015003e010800900ea003460987ab182e30542ad813f00762dac54f800b007a013404180711ab61b543688cc90e86003c607806b02863b12007ceb100150036010803b00160034014800f181e406404180290042003402e800f0016303c0128c111d621cfc1da8e6b0b5e305a007c029001a01740a485390042016c5f08151002a00dc60a8f290b6e003c6084037801a00a4010800b007600da02dc029001a002c010803b00122a7c0268105182a00de03d8784805300dc02e800d02ae005408f85390052105c7858064805300dc02e800d02ae005400580290296047c0a48009153e01340d98d3f04c61d143a487690d96116468e8011045e3e5c7858be50d7a064201bc05d001a055c00a800b0052056429c80210076002403a85a9004a30ac80a885d2066105c67c81b307ca09bc28985af18d500360058021007600245b58089004200ec5b5811f00ba002c29c807d006e1be437d8257026a003404387ef0076002454f804d020a032c02d8014806f008401d8b6b023e14e4032802100762dac02f8b890992047c02e814900122a7c03a804d00d23e5c785865d16c206440c485d503aa0e5c05385b7006d01a601d80150686016a02fc02100762dac02e81491102017c32e801500de016a02fc02100762dac29c806880bb002c29c803b00be01dc042800d0e8a20a402e8b8700fe2e24039806980d213940084073807601dc02e8b8700be002c0428b8d0a7200343a288290e8e1e64039808b0b662e3a045caef210d01fe01d8d1b0d563452039c03b1f2e05bc03f405d80be047c005803b00ee14e4042800d0e921b2c043823507d61d1466888290e8e1e645c684eb15662adc26789e300e6353c02e81d0811309c45c3408580be047c29c85b700cb0044309806480ff2e2468d8b6080ef017c08f800b0a7238647788ba70da204d468e854100ca01dc2db80e680ef14e4005805f023e2e9c77886d1026a34742a080650d9a329c36a8cc906c2105c70c8fd5001201d401e804d00ee31ac09d8f0b00a62fca03bc5390016017c08f8ba71de21b4409a8d1d0a8216dc032c01109a629ec66f890080bf008401d8009153e01d4005803d078601345b580971c323bc47f58c150daa1b346028cc9194e0414065805317c1016e0a6815716c1016602887fc8007002403a87ab0016000c1a48c3080ab002c60b8c7f186613c4032404b89b6143a012c14902320bb2004c009004200ec005803d004a2e1c5c2841b16d50096012849f00160024010803b00963f5408f8c5b1e1e1b0c6a28f251de22fb404881368097002c1e18c0f012e052408c8058804b0024010800b004a012c6078dc71821012e005803d1faa36446334025801200840058c5b181a106405640098076002c004802515ee2e1408f804b18c21ae4614805100aa3174264862317d6201472d80b9022e06ac3fe831480ab009401d8b850016002401e846700de42345f586c302963c941f583610daa1b3402b84171992329c151805382e20052025c11f00162bdc02681050b6e2fac008814b1e4a134c1b086d30c46105c4148c5d0192012a012c0090016017c69d82571a8a002c004803d004a014c7928ef11e1a34fc127814902ae098c20b84e7002a1d4c7f48bf30d722f92029c009004a095c02f800b007600f40268ab916c2014c5c481a51a72047c363882900aa3ca43528ebf002a00440a680c880ab002c02f803d001200ec69c86c71052047c00683c7082e0a8c4f080150292032405440539632002a012c00b007600f403780251b222e22012c2571a8a00ec0058ef11e1a34fc127815704c6105c27380150ea640541994009804200ec0268c0d16d62b7c02f8009182200945f081050fba3052012c02100be002460883ff08ca427c005803b00422dac1da8d4504ae1d5c7788f0d1a7e093c0a88263082e139c2b880150ea63052004c03b00422dac23d800b093e119c037908d001200fc3a68c170b6e352421680c68017007c003800b0076))) (q (q (ReplayFast.packedGroup 6 0x297c00d8a60807f00fc53e8695151d00fe347815e807b062c09c868280671c2c3bc4031899a000426984c71841009e00085c30b9a199a00ec2cb004d006e3468a5a800f280c50486910d2a1a3450289fd042a281a000c00102fe0064003800b006a00040a48021075e00563028015007600440068009023e032437c8d451de200745c58b890252065c40d8b8e800f0064005803d0002052401d8009001a01d42dc8b8b1de21b543668cc9194e05b40bf805317e10016292815a8003000401f80130032003c08f83431cb6404c1a8834b00ba453440280b901ba11b402680210032012400284e30321000601d8019007e000414282870576014400d800f001600f40188057000e0114019804b16ca36445b34031807600642e781990062364455f4007803200ec00d800b007a0ed4007811f007e00041428051050e0aec02b80450066012c003804f0aba1cfc3a480c10d963c3c5cd400780760064007803f000e36445ce40578032003401d801b1715013e00c803d00a20aec01083c70792105c2738e1f214e013c1ed401b807e00ec0008287050a004c00d800a80930b74165827e8037014415d802103663c3420b86d11c3e429c07f8743009e093c273801a806700cc3ed813e808b148c0268049009a064424e4031809a119c3fd80d08003018400c80010011001e026803f15822e8c23382a3009604f40bc4001806a00ec00c800d00022fc40a58b8a800300040198007006100ce0ad85250252013403688808063056c29285b9025201d40228a9f000201340108057028e0d9407a808c800f01d40228a9f0002013401082bb143a01441b2836d0caa1f6c32e805f00ad000600c800100c2003c019803f0026008400c805b0062019c00383ab01d601ba02dc0210032071c0e581bd11aa016c4c04031806600fc00980210032019c003803112be01ba033c9ff037e07244bf805b1199018601f80131295000601f80130076018400089e1082e06cc0054061858e008405f806100ce0ebc17a80f7017a16cc836406f80de232c45782b311a901be0dd81c91301019e0308021017e02c401a4061858a00cc0f482f7063e005202dc10904fd00fe01f804d00c204fc0ad85b5153e16bc02d8133041a3d1c0b9405b9dd63a146f84059886e04fa02bc1b70d02257c05e404f820e023a023c03d099a1dca020c2c3059a0ec2009c03b008e09bc023801f0c36004c63580191faa003a009c019003e186c0238041012a0ccc1318021010605fc7f487490dae1b2c79283eb042e015c009805917e5011e0278025008e013e0108082808f0254199804d1572011c5c48019001a00245c5815b0a4a0342023c0950666098c264805b002219747cb82bb02fe011c027836e80b7127c3448019001a00245c58129171e065c3398a7e809f0e9c0b2404b82de0682022c1ab014d00fe0048018806b003c00c402f82b60022015c1db1f350076000814f0002019c00080fd0f66203a000c0190002009400f806316e22db45f08b6f0056190419a8b750b6e2dca003c03100e100060038467003206943fd8001001e047c00e80e920be01343528095050e232a00ec019001e001c017804d003900be0038019001e047c0318095050e00cc46589f513e601f413f844b060a27e200ec4670ff6069403186a700660ebc3028a4709a60042000c46700321fec0d2801f00c62784000811f15622dbc352803e800327840d28007003a000480380df01da01d401a815509c60652000c1a520be001c03989e1003e119c03188f3114623bc00081cb200200fc5b7401d93c2107c44084670ff6069476d804b0c5a013405c863309c6025414381271195001e03784670ff6001c01782c905a20b5416c81870aaa04ac742400780de119c3fd81a5003e01dc76d84b70c5e00740228e51110217cc07980e301e2107c02783070fce0a1c0858abb188e178400380b902822de2027c6a515760c24557404588ce12dc0258236803b01bc00e80450031012e0d28467096e18bc0b1865b06150116221801f009601143f3404b834a119c3fd804d0d49011604a8287007e047c096402f803a01bc23381a5003e006403b8307005e1f9c022804f1ca22204174835d00ea03c4213812500c20254143803f00b6042c08f804b188e2e5446b404f80de006400f87e7003a01dc183804f0926000432d8095050e00fc08f805d91aa23340e588a08003119c3fd81a50336000435282a5063e2aea027c04f009a0182027c095050e081a022c045009e394435683e2809f16e43764045821e4504728402f803a01bc00f80190fce00bc04a8287007e047c467402f85860184037401d80de119c3fd81a50032018c03d813d00fa09fc04782c3058e0b1417b801d06ba3c7c72885c90bb600bc05c880f00ba0a74353856c805f01f41ae89e101ca394478f81a508ce0014088802f008a16cc0ce402f82fa1614107401d88ce1fec0d28edb0172001427181f3003a058c353830a803b0694233800509c6007401787fb008a306c0bc804f0a06063203ec0c3021a3b6a03dc06f0032018c233843304fe023c16382f708ce01d400282a900c20694271801d03e6011460d8129009d018623387fb034a1a940b94045834a138c15484670ff60184022856d02ee18a40748e5080ef0064031806f00e6013403e807b00ee0bec1d582190712) (ReplayFast.packedGroup 5 0x1e0008005000e006c3448123030203ba00ec001000a01340018013041e1a2400d8027003a03e47d58a0f03de0c04016810d011d00760008005009a000c0098ee7007a1a2400d80270102189c15f81310d063b9c098820f003a007c1808a0e803f168c0c3401d841e08847d54017831e3b8a009c001000a006c34485f7033d001e0008005007a1a2400d80270102000c1ab835b009a008400381211dce083c24080bc800f0004010804d00360d6c1ab8005007a1a2401380810006344c17d8121041d00162da802b0031000e00280070032002400181290055000e000803b0032006c31d8009001a008c0018129185e31e46348b8b04ea2572003c03f000e004c00080050076001c005801b0c7600640b1845b008e2c4a003c005000e000400d86890b5e067a003c01d0292001400d86890b8a17e42fd8365002e001c03c8312800f16c400340178292005c053401d8292006c1ab801f003a17e407d82fd002e00ba00fc5af000900760008689033e006a002c019006600043448005007a006c040801d00121e3c09f400580020014014801d00821a2400f801b0a2e067c2f78557008a00f434480210a6e07e40184045804201d4017803180621a4a017c021005d01060008689003e006c28b819f0bde155c01e808105920b1c02c8536803b00cc01480630306003c000803b001601542d480251a1e007201fc03b050a162c00d402f8d1200ba01ec00100361a2441640338b6a00aa017cd13162a02f2015c001001a00dc634402980361a243d380330539001600c806b001200142a6815a803b0004014800a80370084344801b003a0bec6898019090200ba00dc01b003100760108019003a006e00d80db0d1200ac0cb803d00670e4c075802f82660022015c0db0b3e00ba00ec033003a0064344801b001201940998385007a00ac3c64033803a00cc2d7803f0032000401d8009001a003c0948c79171631a463880130c7a01a201fc01d0067006434480090d0204ca014cc2b18d613c404d401d8032006c014801c805700ac3468697151900ae5458691151d00a63448d1305ea0bf40068029023e003a014c0bb0052245446f88e71226079434588d5025e245a014c38701761a2401489230d22249c175817480531a3434b88e1124a23b409781e511b1007601d8689070e006c01982eb1a260bf417a8041003a007c081803d0ad2158c00980e100560a140c5813901f624ac3d680c519d5008e00080190012003c09484d118d1006e000801b007600640058009001a003c094802918d1005e011801701fd006e00d80190d1200bc16282d30a96186429a401b80421a243e8803d007e)) (q (ReplayFast.packedGroup 3 0x16e4000800d18d1000e0088689000600143028034800b000400d8689000619b400c8037000200140018689003619b401083af003200240158c6700ea16b4009881b18d900160008689000600841d78019002e127c0078137002a002a001c0210002001400e8c6b003a000c0038263000a006400b803901461b4c668803500360d441b1863b09a201a48138bf3008631ca00ec019002e00e400d863b0225005e01a80010049000e0008005000600ec01a801b0d12005c33385f9202a16a200bc1230035001e000800500361a2400385fb033d004e00d86890f4e04c414e40078006004c773801b0d12007400380170f4d) (ReplayFast.packedGroup 0 0x2002c01a80031faa0092001c0030032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26066 : (runProg 6 (evenMask 217) (s26066,get4 s26066 0) p26066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h85 h88 h102 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s26066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4214 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z910,Z5462,Z910,Z910⟩,⟨(R u37 Z1970 37),Z7392,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z4638,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z5774 u36 36) u100 100),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2341,(R (R Z7686 u24 24) u88 88),Z2341,Z2341⟩,Z3258⟩,⟨⟨(R u74 Z511 74),(R (R (R Z5014 u36 36) u100 100) u112 112),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1428 91),(R (R Z6476 u24 24) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2581,Z3491⟩,⟨⟨Z717,(R Z5215 u112 112),Z717,Z717⟩,⟨(R u27 Z1572 27),(R (R Z6971 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2784,Z3756⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4308,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),(R (R Z5548 u36 36) u100 100),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u74 Z2152 74),Z7474,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4906,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5852 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2388,Z3291⟩,⟨⟨(R u74 Z592 74),Z5049,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1502,Z6596,Z1502,Z1502⟩,Z2618,Z3572⟩,⟨⟨Z763,(R Z5293 u112 112),Z763,Z763⟩,⟨(R Z1631 u24 24),Z7025,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u120 Z2839 120),Z3822⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4432 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R (R Z5611 u36 36) u100 100),Z1031,Z1031⟩,⟨(R u44 Z2226 44),(R (R Z7637 u24 24) u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3174⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4942 u36 36) u100 100),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1377 27),Z6092,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u44 Z2436 44),Z3351⟩,⟨⟨Z666,Z5085,Z666,Z666⟩,⟨Z1518,(R (R Z6818 u24 24) u88 88),Z1518,Z1518⟩,Z2662,Z3633⟩,⟨⟨Z783,Z5360,Z783,Z783⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7094,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2929 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4544,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5716 u36 36) u100 100),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2284 37),(R (R Z7657 u24 24) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3202⟩,⟨⟨(R u74 Z491 74),Z4976,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1394,(R (R Z6353 u24 24) u88 88),Z1394,Z1394⟩,(R u121 Z2529 121),Z3388⟩,⟨⟨(R Z697 u10 10),(R Z5141 u112 112),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1545,(R (R Z6920 u24 24) u88 88),Z1545,Z1545⟩,(R u37 (R u21 Z2719 21) 37),Z3670⟩,⟨⟨(R u72 Z811 72),Z5417,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7295 u24 24) u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u121 Z2945 121),(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4228 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R (R Z5472 u36 36) u100 100),Z924,Z924⟩,⟨(R u37 Z1974 37),(R (R Z7423 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R Z4664 u112 112),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1147 u88 88),(R (R Z5782 u36 36) u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2353 u38 38),Z7721,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3264⟩,⟨⟨(R u91 Z544 91),(R Z5022 u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1455 21),(R (R Z6480 u24 24) u88 88),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2585,Z3512⟩,⟨⟨Z728,Z5244,Z728,Z728⟩,⟨(R u91 Z1586 91),(R (R Z6977 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u120 Z2792 120),Z3786⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4358,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),(R Z5569 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u74 Z2163 74),(R (R Z7503 u24 24) u88 88),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u72 Z287 72),Z4915,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5982 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2403,Z3297⟩,⟨⟨(R u74 Z605 74),Z5060,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1506,Z6684,Z1506,Z1506⟩,Z2626,Z3579⟩,⟨⟨Z768,Z5300,Z768,Z768⟩,⟨Z1648,Z7032,Z1648,Z1648⟩,Z2850,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4470,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z5661,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 Z2233 44),(R (R Z7641 u24 24) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3182⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4953,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u91 Z1381 91),Z6107,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 Z2442 44),Z3357⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨Z1527,(R (R Z6824 u24 24) u88 88),Z1527,Z1527⟩,Z2677,Z3641⟩,⟨⟨Z790,(R (R Z5379 u36 36) u100 100),Z790,Z790⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7112 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2933 121),Z3903⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4556 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1102 21),Z5750,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2307 101),(R (R Z7674 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3206⟩,⟨⟨(R u74 Z498 74),Z4985,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1398 27),(R (R Z6450 u24 24) u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2552,Z3446⟩,⟨⟨(R u74 Z702 74),(R (R Z5155 u36 36) u100 100),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1549,Z6930,Z1549,Z1549⟩,(R u101 Z2738 101),Z3727⟩,⟨⟨(R u72 Z820 72),Z5431,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u37 Z1880 37),(R (R Z7333 u24 24) u88 88),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2952 57),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4250,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z5516,Z932,Z932⟩,⟨(R u121 Z2102 121),(R (R Z7429 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z191 u100 100),(R Z4672 u112 112),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1167,(R Z5789 u112 112),Z1167,Z1167⟩,⟨Z2362,Z7768,Z2362,Z2362⟩,Z3270⟩,⟨⟨(R u91 Z554 91),(R Z5036 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1483,(R (R Z6488 u24 24) u88 88),Z1483,Z1483⟩,Z2589,Z3524⟩,⟨⟨Z739,Z5255,Z739,Z739⟩,⟨(R u91 Z1596 91),(R (R Z6981 u24 24) u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2819,Z3810⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5578,Z999,Z999⟩,⟨Z2207,(R (R Z7509 u24 24) u88 88),Z2207,Z2207⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4924,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1330 u10 10),Z6042,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2421,(R u120 Z3305 120)⟩,⟨⟨Z622,(R Z5066 u112 112),Z622,Z622⟩,⟨Z1510,(R (R Z6767 u24 24) u88 88),Z1510,Z1510⟩,Z2639,Z3603⟩,⟨⟨Z773,(R Z5320 u112 112),Z773,Z773⟩,⟨(R Z1657 u88 88),Z7063,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u120 (R u104 Z2891 104) 120),Z3859⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4506,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1046 21),(R Z5687 u112 112),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u44 Z2242 44),(R (R Z7647 u24 24) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3192⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4957,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1385 91),(R (R Z6124 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2451,Z3375⟩,⟨⟨Z679,Z5115,Z679,Z679⟩,⟨Z1535,(R (R Z6828 u24 24) u88 88),Z1535,Z1535⟩,(R u120 Z2686 120),Z3647⟩,⟨⟨(R Z799 u8 8),(R Z5397 u112 112),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1762 u100 100),(R (R Z7116 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2937 121),Z4062⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4578 u36 36) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1112,(R (R Z5760 u36 36) u100 100),Z1112,Z1112⟩,⟨(R u101 Z2316 101),(R (R Z7678 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3210⟩,⟨⟨(R u74 Z503 74),Z4994,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u27 Z1402 27),(R (R Z6455 u24 24) u88 88),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2560,Z3456⟩,⟨⟨Z706,(R Z5173 u112 112),Z706,Z706⟩,⟨Z1553,Z6940,Z1553,Z1553⟩,Z2760,Z3745⟩,⟨⟨(R u65 Z866 65),(R (R Z5444 u36 36) u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7339 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2974 121),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4275 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5540,Z936,Z936⟩,⟨(R u44 Z2128 44),(R (R Z7433 u24 24) u88 88),(R u44 Z2128 44),(R u44 Z2128 44)⟩,Z3100⟩,⟨⟨Z247,Z4728,Z247,Z247⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5822 u112 112),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2379 u102 102) u112 112),Z7837,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,Z3277⟩,⟨⟨Z560,Z5042,Z560,Z560⟩,⟨(R Z1498 u85 85),(R (R Z6492 u24 24) u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2593,Z3564⟩,⟨⟨Z753,(R (R Z5271 u36 36) u100 100),Z753,Z753⟩,⟨Z1622,Z6999,Z1622,Z1622⟩,(R Z2830 u56 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4396 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1013,(R Z5591 u112 112),Z1013,Z1013⟩,⟨(R Z2220 u108 108),Z7555,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3155⟩,⟨⟨(R u72 Z331 72),Z4932,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1348,(R (R Z6056 u24 24) u88 88),Z1348,Z1348⟩,(R (R Z2430 u103 103) u112 112),Z3322⟩,⟨⟨(R Z640 u5 5),Z5075,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1514,Z6784,Z1514,Z1514⟩,Z2647,Z3616⟩,⟨⟨Z777,Z5337,Z777,Z777⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7076,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u120 (R u104 Z2902 104) 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4522,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z5709 u36 36) u100 100),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7651 u24 24) u88 88),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3197⟩,⟨⟨(R u65 Z450 65),Z4963,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R (R Z6248 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2516 121),Z3382⟩,⟨⟨Z686,Z5122,Z686,Z686⟩,⟨Z1540,Z6872,Z1540,Z1540⟩,Z2700,Z3663⟩,⟨⟨(R u72 Z805 72),(R Z5402 u112 112),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R Z1787 u36 36),Z7139,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2941 121),(R (R Z4082 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4588 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R (R Z5767 u36 36) u100 100),Z1138,Z1138⟩,⟨Z2325,(R (R Z7682 u24 24) u88 88),Z2325,Z2325⟩,Z3240⟩,⟨⟨(R u74 Z507 74),Z4999,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1424 91),(R (R Z6470 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2574,Z3470⟩,⟨⟨Z713,Z5185,Z713,Z713⟩,⟨(R u27 Z1564 27),Z6948,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2778 u38 38),Z3750⟩,⟨⟨Z896,Z5451,Z896,Z896⟩,⟨(R u101 Z1902 101),Z7347,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2978 121),Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4216 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,(R (R (R Z5466 u36 36) u100 100) u112 112),Z913,Z913⟩,⟨(R u37 Z1971 37),Z7397,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2998⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z4648,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z5776 u36 36) u100 100),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2345,(R (R Z7687 u24 24) u88 88),Z2345,Z2345⟩,Z3259⟩,⟨⟨(R u27 Z518 27),(R (R Z5018 u36 36) u100 100),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),(R (R Z6477 u24 24) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2582,Z3495⟩,⟨⟨Z721,Z5235,Z721,Z721⟩,⟨(R u91 Z1580 91),(R (R Z6972 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2786,Z3757⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),(R (R Z5550 u36 36) u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2160,Z7477,Z2160,Z2160⟩,(R u57 Z3110 57)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4909,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5854,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2389,(R u120 Z3292 120)⟩,⟨⟨(R u74 Z593 74),Z5054,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1503,Z6666,Z1503,Z1503⟩,Z2621,Z3575⟩,⟨⟨Z764,(R Z5295 u112 112),Z764,Z764⟩,⟨(R Z1632 u24 24),Z7028,(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R u120 Z2841 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4444 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R (R Z5616 u36 36) u100 100),Z1035,Z1035⟩,⟨(R u44 Z2227 44),(R (R Z7638 u24 24) u88 88),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3175⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4947,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u91 Z1378 91),Z6094,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2438,Z3352⟩,⟨⟨Z668,Z5086,Z668,Z668⟩,⟨Z1519,(R (R Z6819 u24 24) u88 88),Z1519,Z1519⟩,(R (R Z2670 u36 36) u56 56),Z3635⟩,⟨⟨Z784,(R (R (R Z5375 u36 36) u100 100) u112 112),Z784,Z784⟩,⟨Z1712,(R (R Z7107 u24 24) u88 88),Z1712,Z1712⟩,(R u121 Z2930 121),Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4546,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z5735 u112 112),Z1095,Z1095⟩,⟨(R u37 Z2285 37),(R (R Z7658 u24 24) u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3203⟩,⟨⟨(R u74 Z492 74),Z4979,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1395 27),(R (R Z6354 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2532 121),Z3390⟩,⟨⟨(R u74 Z698 74),Z5146,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1546,Z6922,Z1546,Z1546⟩,(R u101 Z2729 101),Z3697⟩,⟨⟨(R u72 Z814 72),(R (R Z5421 u36 36) u100 100),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7296,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z2946,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4242,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,(R Z5474 u112 112),Z925,Z925⟩,⟨Z2086,(R (R Z7424 u24 24) u88 88),Z2086,Z2086⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z175,(R Z4666 u112 112),Z175,Z175⟩,⟨Z1148,(R (R Z5786 u36 36) u100 100),Z1148,Z1148⟩,⟨(R Z2354 u38 38),Z7739,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3265⟩,⟨⟨(R u91 Z546 91),Z5026,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1470,(R (R Z6482 u24 24) u88 88),Z1470,Z1470⟩,Z2586,Z3517⟩,⟨⟨Z733,Z5245,Z733,Z733⟩,⟨(R u91 Z1590 91),(R (R Z6978 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 Z2794 120),Z3789⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4360,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R Z5570 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2164 u108 108),(R (R Z7506 u24 24) u88 88),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z298 u102 102),Z4916,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5984 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2404,(R u120 Z3299 120)⟩,⟨⟨(R Z616 u108 108),Z5061,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,(R (R Z6719 u24 24) u88 88),Z1507,Z1507⟩,Z2627,Z3589⟩,⟨⟨Z770,Z5304,Z770,Z770⟩,⟨(R Z1653 u88 88),Z7036,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R Z2858 u103 103),Z3837⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4486 u112 112),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1040 u88 88),(R (R (R Z5665 u36 36) u100 100) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z2235 44),(R (R Z7642 u24 24) u88 88),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3184⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4954,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u91 Z1382 91),Z6113,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2445,Z3359⟩,⟨⟨Z673,(R (R Z5092 u36 36) u100 100),Z673,Z673⟩,⟨Z1530,(R (R Z6825 u24 24) u88 88),Z1530,Z1530⟩,(R u120 Z2678 120),Z3642⟩,⟨⟨Z793,(R (R Z5380 u36 36) u100 100),Z793,Z793⟩,⟨(R Z1737 u38 38),(R (R Z7113 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2934 121),Z3927⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4560 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1103 21),Z5751,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z2310 101),(R (R Z7675 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3207⟩,⟨⟨(R u74 Z499 74),Z4986,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1399 27),(R (R Z6452 u24 24) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2553,Z3447⟩,⟨⟨(R u74 Z703 74),(R (R Z5156 u36 36) u100 100),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1550,(R (R Z6934 u24 24) u88 88),Z1550,Z1550⟩,(R u101 Z2740 101),Z3729⟩,⟨⟨Z830,Z5432,Z830,Z830⟩,⟨(R u37 Z1882 37),(R (R Z7334 u24 24) u88 88),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2953 57),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4252,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,(R Z5525 u112 112),Z933,Z933⟩,⟨(R u121 Z2106 121),(R (R Z7430 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4700,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1173 u24 24),Z5793,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2374,Z7785,Z2374,Z2374⟩,Z3271⟩,⟨⟨(R u91 Z555 91),(R Z5039 u112 112),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1494 u85 85),(R (R Z6489 u24 24) u88 88),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2590,Z3525⟩,⟨⟨Z747,(R Z5261 u112 112),Z747,Z747⟩,⟨(R u91 Z1597 91),Z6982,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2821,Z3811⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4382 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1005,Z5579,Z1005,Z1005⟩,⟨Z2214,(R (R Z7510 u24 24) u88 88),Z2214,Z2214⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4926,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1331 u10 10),(R (R Z6053 u24 24) u88 88),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2424,(R u120 Z3308 120)⟩,⟨⟨Z628,Z5067,Z628,Z628⟩,⟨Z1511,Z6769,Z1511,Z1511⟩,Z2641,Z3613⟩,⟨⟨Z774,Z5324,Z774,Z774⟩,⟨(R Z1658 u88 88),(R (R Z7070 u24 24) u88 88),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u120 (R u104 Z2893 104) 120),Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4512,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1049 21),(R Z5688 u112 112),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7648 u24 24) u88 88),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3193⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4958,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1387 91),Z6146,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 Z2454 44),Z3376⟩,⟨⟨Z680,Z5116,Z680,Z680⟩,⟨Z1537,Z6837,Z1537,Z1537⟩,Z2688,Z3649⟩,⟨⟨(R Z801 u8 8),(R Z5398 u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1763 u102 102),(R (R Z7117 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2938 121),Z4066⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4580 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R (R (R Z5761 u36 36) u100 100) u112 112),Z1113,Z1113⟩,⟨(R u101 Z2317 101),(R (R Z7679 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩,⟨⟨(R u74 Z504 74),(R Z4995 u112 112),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1404 27),(R (R Z6456 u24 24) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2570,Z3463⟩,⟨⟨Z707,(R Z5175 u112 112),Z707,Z707⟩,⟨(R u27 Z1558 27),Z6943,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R Z2774 u38 38) u56 56),Z3746⟩,⟨⟨(R Z878 u85 85),Z5445,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1898 101),(R (R Z7340 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2975 121),(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4276 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),(R (R (R Z5544 u36 36) u100 100) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2142 u10 10),Z7438,(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z4732,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5844 u112 112),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R Z2380 u102 102),Z7848,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3280⟩,⟨⟨Z565,Z5044,Z565,Z565⟩,⟨(R Z1499 u85 85),Z6562,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2594,Z3568⟩,⟨⟨Z754,(R (R Z5274 u36 36) u100 100),Z754,Z754⟩,⟨(R Z1628 u24 24),Z7004,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u120 Z2833 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4412,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z5595,Z1018,Z1018⟩,⟨(R Z2221 u108 108),Z7559,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3158⟩,⟨⟨(R u72 Z334 72),Z4935,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u74 Z1350 74),Z6058,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R (R Z2432 u103 103) u112 112),Z3326⟩,⟨⟨(R Z642 u5 5),(R (R Z5078 u36 36) u100 100),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1515,Z6788,Z1515,Z1515⟩,Z2649,Z3619⟩,⟨⟨Z778,Z5347,Z778,Z778⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7083 u24 24) u88 88),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u120 (R Z2907 u88 88) 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4526 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z5710 u36 36) u100 100) u112 112),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2276,(R (R Z7654 u24 24) u88 88),Z2276,Z2276⟩,Z3198⟩,⟨⟨(R u74 Z486 74),Z4964,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1391 91),Z6251,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2519 121),Z3384⟩,⟨⟨Z687,Z5125,Z687,Z687⟩,⟨Z1541,Z6876,Z1541,Z1541⟩,(R u37 Z2703 37),Z3665⟩,⟨⟨Z806,Z5409,Z806,Z806⟩,⟨(R Z1788 u36 36),Z7140,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2942 121),(R (R Z4084 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z4592,Z139,Z139⟩,⟨Z1139,(R (R (R Z5771 u36 36) u100 100) u112 112),Z1139,Z1139⟩,⟨Z2329,(R (R Z7683 u24 24) u88 88),Z2329,Z2329⟩,Z3245⟩,⟨⟨(R u74 Z508 74),Z5000,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1425 91),(R (R Z6472 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2577,Z3471⟩,⟨⟨(R u74 Z714 74),(R Z5201 u112 112),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1565 27),Z6955,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2779 u38 38) u56 56),Z3752⟩,⟨⟨Z898,Z5452,Z898,Z898⟩,⟨(R u101 Z1903 101),Z7349,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2979 121),Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4222,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z914,(R (R Z5470 u36 36) u100 100),Z914,Z914⟩,⟨(R u37 Z1972 37),(R (R Z7399 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z165 u36 36),(R Z4656 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z5778 u36 36) u100 100),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2350 u38 38),Z7695,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3260⟩,⟨⟨(R u27 Z531 27),(R (R Z5020 u36 36) u100 100),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1430 91),(R (R Z6478 u24 24) u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2583,Z3496⟩,⟨⟨Z724,(R Z5240 u112 112),Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R Z6973 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2788,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4342 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R Z5566 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u74 Z2161 74),(R (R Z7501 u24 24) u88 88),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z284 72),Z4910,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5866,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2390,Z3294⟩,⟨⟨(R u74 Z602 74),Z5055,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1504,Z6668,Z1504,Z1504⟩,Z2623,Z3577⟩,⟨⟨Z765,(R Z5296 u112 112),Z765,Z765⟩,⟨Z1635,Z7029,Z1635,Z1635⟩,Z2845,Z3824⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4460,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1036 u88 88),Z5644,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z2229 44),(R (R Z7639 u24 24) u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3178⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4949,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u91 Z1379 91),Z6096,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2439,Z3353⟩,⟨⟨Z669,Z5089,Z669,Z669⟩,⟨Z1520,(R (R Z6820 u24 24) u88 88),Z1520,Z1520⟩,(R (R Z2673 u36 36) u56 56),Z3637⟩,⟨⟨Z787,(R (R Z5376 u36 36) u100 100),Z787,Z787⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7108 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2931 121),Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4550,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1100 21),(R Z5736 u112 112),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z2291 37),(R (R Z7659 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3204⟩,⟨⟨(R u74 Z496 74),Z4983,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u27 Z1396 27),(R (R Z6355 u24 24) u88 88),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2537,Z3441⟩,⟨⟨Z700,(R (R Z5152 u36 36) u100 100),Z700,Z700⟩,⟨Z1547,Z6923,Z1547,Z1547⟩,(R u101 Z2732 101),Z3713⟩,⟨⟨Z815,(R Z5424 u112 112),Z815,Z815⟩,⟨(R Z1815 u100 100),(R (R Z7308 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2947 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4244,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z5478,Z930,Z930⟩,⟨(R u121 Z2093 121),(R (R Z7425 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u72 Z178 72),(R Z4668 u112 112),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u21 Z1160 21),(R (R Z5787 u36 36) u100 100),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2355 u38 38),Z7757,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3267⟩,⟨⟨(R u91 Z548 91),(R Z5029 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,(R (R Z6484 u24 24) u88 88),Z1476,Z1476⟩,Z2587,Z3519⟩,⟨⟨Z735,(R (R Z5248 u36 36) u100 100),Z735,Z735⟩,⟨(R u91 Z1591 91),(R (R Z6979 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2804 u102 102),Z3792⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4368,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R Z5571 u112 112),Z985,Z985⟩,⟨Z2170,(R (R Z7507 u24 24) u88 88),Z2170,Z2170⟩,(R u121 Z3138 121)⟩,⟨⟨Z300,Z4921,Z300,Z300⟩,⟨Z1307,Z6024,Z1307,Z1307⟩,Z2406,(R u120 Z3301 120)⟩,⟨⟨Z619,Z5062,Z619,Z619⟩,⟨Z1508,Z6729,Z1508,Z1508⟩,Z2630,Z3593⟩,⟨⟨Z771,Z5305,Z771,Z771⟩,⟨(R Z1654 u88 88),(R (R Z7056 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u120 Z2886 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4488 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R (R Z5669 u36 36) u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z2236 44),(R (R Z7643 u24 24) u88 88),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3187⟩,⟨⟨Z406,Z4955,Z406,Z406⟩,⟨(R u91 Z1383 91),Z6115,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u44 Z2447 44),Z3372⟩,⟨⟨Z674,Z5103,Z674,Z674⟩,⟨Z1531,(R (R Z6826 u24 24) u88 88),Z1531,Z1531⟩,(R u120 Z2680 120),Z3644⟩,⟨⟨Z796,(R (R Z5381 u36 36) u100 100),Z796,Z796⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7114 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u121 Z2935 121),Z4050⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4562 u36 36) u100 100) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1104 21),Z5752,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z2311 101),(R (R Z7676 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3208⟩,⟨⟨(R u74 Z500 74),Z4988,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1400 27),(R (R Z6453 u24 24) u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2554,Z3449⟩,⟨⟨(R u74 Z704 74),Z5166,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1551,Z6935,Z1551,Z1551⟩,(R Z2748 u85 85),Z3742⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5441,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1883 37),(R (R Z7337 u24 24) u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 Z2955 57),(R (R Z4150 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4258,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z5529,Z934,Z934⟩,⟨Z2112,(R (R Z7431 u24 24) u88 88),Z2112,Z2112⟩,Z3074⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4724,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,(R Z5799 u112 112),Z1194,Z1194⟩,⟨(R (R Z2376 u102 102) u112 112),Z7789,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),(R Z5040 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1495 u85 85),(R (R Z6490 u24 24) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2591,Z3539⟩,⟨⟨Z750,(R (R Z5269 u36 36) u100 100),Z750,Z750⟩,⟨(R u91 Z1598 91),Z6988,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2827 u56 56),Z3813⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4384 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,Z5587,Z1009,Z1009⟩,⟨(R Z2217 u108 108),(R (R Z7511 u24 24) u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4930 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u74 Z1345 74),(R (R Z6054 u24 24) u88 88),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2427,(R Z3313 u112 112)⟩,⟨⟨Z634,Z5070,Z634,Z634⟩,⟨Z1512,Z6777,Z1512,Z1512⟩,Z2642,Z3614⟩,⟨⟨Z775,Z5325,Z775,Z775⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7072,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u120 (R u104 Z2897 104) 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4514 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1051 21),Z5695,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7649 u24 24) u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3194⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4959 u112 112),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1388 91),Z6148,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2490 57),Z3378⟩,⟨⟨Z681,Z5119,Z681,Z681⟩,⟨Z1538,Z6846,Z1538,Z1538⟩,(R u120 Z2691 120),Z3651⟩,⟨⟨(R Z802 u8 8),(R Z5400 u112 112),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1765,Z7128,Z1765,Z1765⟩,(R u121 Z2939 121),Z4076⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4582 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z5763 u36 36) u100 100),Z1114,Z1114⟩,⟨(R u101 Z2320 101),(R (R Z7680 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3232⟩,⟨⟨(R u74 Z505 74),Z4996,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u91 Z1421 91),(R (R Z6458 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2571,Z3465⟩,⟨⟨(R u74 Z709 74),Z5178,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1559 27),Z6945,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2776 u38 38) u56 56),Z3747⟩,⟨⟨Z883,(R Z5447 u112 112),Z883,Z883⟩,⟨(R u101 Z1899 101),(R (R Z7341 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2976 121),(R Z4164 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4288 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),(R (R Z5545 u36 36) u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2148,Z7442,Z2148,Z2148⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4904,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5850 u112 112),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R Z2381 u102 102) u112 112),Z7850,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,Z3283⟩,⟨⟨Z570,Z5045,Z570,Z570⟩,⟨Z1500,Z6564,Z1500,Z1500⟩,Z2600,Z3569⟩,⟨⟨Z760,(R (R Z5276 u36 36) u100 100),Z760,Z760⟩,⟨Z1629,Z7006,Z1629,Z1629⟩,(R u120 Z2834 120),Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4414,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5596,Z1029,Z1029⟩,⟨Z2222,(R (R Z7633 u24 24) u88 88),Z2222,Z2222⟩,Z3172⟩,⟨⟨(R Z352 u103 103),Z4939,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1355,Z6068,Z1355,Z1355⟩,(R (R Z2433 u103 103) u112 112),Z3339⟩,⟨⟨(R Z643 u5 5),(R Z5081 u112 112),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1516,Z6789,Z1516,Z1516⟩,Z2651,Z3620⟩,⟨⟨Z780,Z5349,Z780,Z780⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7086,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2915 57),Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4528 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5714 u36 36) u100 100),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2278 37),(R (R Z7655 u24 24) u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3200⟩,⟨⟨(R u74 Z488 74),Z4967,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1392 91),(R (R Z6302 u24 24) u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2523 121),Z3385⟩,⟨⟨Z691,Z5127,Z691,Z691⟩,⟨Z1542,Z6883,Z1542,Z1542⟩,(R u37 (R u21 Z2710 21) 37),Z3666⟩,⟨⟨(R u72 Z808 72),Z5415,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1811,Z7163,Z1811,Z1811⟩,(R u121 Z2943 121),Z4088⟩⟩,⟨⟨⟨Z141,(R Z4596 u112 112),Z141,Z141⟩,⟨Z1140,(R (R (R Z5772 u36 36) u100 100) u112 112),Z1140,Z1140⟩,⟨Z2332,(R (R Z7684 u24 24) u88 88),Z2332,Z2332⟩,Z3247⟩,⟨⟨(R u74 Z509 74),(R Z5005 u112 112),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1426 91),(R (R Z6473 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2579,Z3472⟩,⟨⟨(R u74 Z715 74),Z5205,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1566 27),Z6956,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u120 Z2780 120),Z3753⟩,⟨⟨Z906,(R (R Z5454 u36 36) u100 100),Z906,Z906⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z7360,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z2980 121),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4226 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,(R (R Z5471 u36 36) u100 100),Z921,Z921⟩,⟨(R u37 Z1973 37),Z7409,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R Z4662 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z5780 u36 36) u100 100),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2351 u38 38),Z7718,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3262⟩,⟨⟨(R u91 Z541 91),Z5021,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1447,(R (R Z6479 u24 24) u88 88),Z1447,Z1447⟩,Z2584,Z3508⟩,⟨⟨Z726,Z5241,Z726,Z726⟩,⟨(R u91 Z1585 91),(R (R Z6976 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u120 Z2790 120),Z3784⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4344 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R Z5567 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u74 Z2162 74),(R (R Z7502 u24 24) u88 88),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u72 Z285 72),(R Z4914 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5872,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2392,(R u120 Z3295 120)⟩,⟨⟨(R u74 Z603 74),Z5056,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1505,Z6682,Z1505,Z1505⟩,Z2624,Z3578⟩,⟨⟨Z766,(R Z5297 u112 112),Z766,Z766⟩,⟨Z1636,Z7031,Z1636,Z1636⟩,Z2847,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4468,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R Z5656 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z2230 44),(R (R Z7640 u24 24) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3181⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4952,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u91 Z1380 91),Z6105,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u44 Z2441 44),Z3355⟩,⟨⟨Z670,Z5090,Z670,Z670⟩,⟨Z1524,(R (R Z6823 u24 24) u88 88),Z1524,Z1524⟩,(R u120 Z2674 120),Z3639⟩,⟨⟨Z789,(R (R Z5377 u36 36) u100 100),Z789,Z789⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7109 u24 24) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2932 121),Z3890⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4554 u36 36) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1101 21),(R Z5737 u112 112),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2304 101),(R (R Z7673 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3205⟩,⟨⟨(R u74 Z497 74),(R Z4984 u112 112),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1397 27),(R (R Z6356 u24 24) u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2541,Z3443⟩,⟨⟨Z701,(R (R Z5154 u36 36) u100 100),Z701,Z701⟩,⟨Z1548,Z6927,Z1548,Z1548⟩,(R u101 Z2734 101),Z3726⟩,⟨⟨(R u72 Z817 72),Z5429,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u37 Z1879 37),(R (R Z7332 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2950 57),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,(R Z5491 u112 112),Z931,Z931⟩,⟨(R u121 Z2096 121),(R (R Z7428 u24 24) u88 88),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u72 Z184 72),(R Z4670 u112 112),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 Z1164 21),(R (R Z5788 u36 36) u100 100),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2361,Z7761,Z2361,Z2361⟩,Z3268⟩,⟨⟨(R u91 Z550 91),Z5033,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1477,(R (R Z6486 u24 24) u88 88),Z1477,Z1477⟩,Z2588,Z3522⟩,⟨⟨Z738,Z5252,Z738,Z738⟩,⟨(R u91 Z1592 91),(R (R Z6980 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2806,Z3799⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4374,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5572,Z989,Z989⟩,⟨(R u44 Z2175 44),(R (R Z7508 u24 24) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z320,Z4922,Z320,Z320⟩,⟨Z1329,Z6038,Z1329,Z1329⟩,Z2420,Z3303⟩,⟨⟨Z621,(R (R Z5063 u36 36) u100 100),Z621,Z621⟩,⟨Z1509,(R (R Z6736 u24 24) u88 88),Z1509,Z1509⟩,Z2632,Z3595⟩,⟨⟨Z772,Z5310,Z772,Z772⟩,⟨(R Z1656 u88 88),Z7059,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u120 (R u104 Z2888 104) 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4504,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1044 21),(R (R Z5671 u36 36) u100 100),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2239 44),(R (R Z7646 u24 24) u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3188⟩,⟨⟨(R u1 Z424 1),(R (R Z4956 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1384 91),(R (R Z6122 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u44 Z2448 44),Z3373⟩,⟨⟨Z675,Z5104,Z675,Z675⟩,⟨Z1533,(R (R Z6827 u24 24) u88 88),Z1533,Z1533⟩,(R u120 Z2684 120),Z3645⟩,⟨⟨(R Z798 u8 8),(R Z5383 u112 112),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7115 u24 24) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z2936 121),Z4054⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4564 u36 36) u100 100) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1105 21),(R (R Z5758 u36 36) u100 100),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2313 101),(R (R Z7677 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3209⟩,⟨⟨(R u74 Z501 74),Z4991,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1401 27),(R (R Z6454 u24 24) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2557,Z3451⟩,⟨⟨Z705,(R Z5172 u112 112),Z705,Z705⟩,⟨Z1552,Z6936,Z1552,Z1552⟩,Z2753,Z3743⟩,⟨⟨(R u65 Z859 65),Z5443,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),(R (R Z7338 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2973 121),(R (R Z4152 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4274 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5533,Z935,Z935⟩,⟨Z2117,(R (R Z7432 u24 24) u88 88),Z2117,Z2117⟩,(R Z3099 u108 108)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4726,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5820 u112 112),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2377 u102 102) u112 112),Z7835,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,Z3276⟩,⟨⟨(R u91 Z558 91),(R Z5041 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1496,(R (R Z6491 u24 24) u88 88),Z1496,Z1496⟩,Z2592,Z3563⟩,⟨⟨Z751,(R (R (R Z5270 u36 36) u100 100) u112 112),Z751,Z751⟩,⟨Z1606,Z6990,Z1606,Z1606⟩,(R Z2829 u56 56),Z3814⟩⟩,⟨⟨⟨Z35,(R Z4394 u112 112),Z35,Z35⟩,⟨(R Z1011 u24 24),(R (R Z5588 u36 36) u100 100),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z2219 u108 108),Z7529,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z326 u5 5),Z4931,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u74 Z1347 74),(R (R Z6055 u24 24) u88 88),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R (R Z2429 u103 103) u112 112),Z3317⟩,⟨⟨(R Z639 u5 5),Z5071,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1513,(R (R Z6781 u24 24) u88 88),Z1513,Z1513⟩,Z2646,Z3615⟩,⟨⟨Z776,Z5327,Z776,Z776⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7073,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u120 (R u104 Z2899 104) 120),Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4516 u36 36) u100 100),Z88,Z88⟩,⟨(R u21 Z1057 21),Z5699,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u44 Z2246 44),(R (R Z7650 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3196⟩,⟨⟨(R u65 Z443 65),Z4960,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),(R (R Z6246 u24 24) u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u57 Z2499 57),Z3380⟩,⟨⟨Z685,(R Z5120 u112 112),Z685,Z685⟩,⟨Z1539,Z6854,Z1539,Z1539⟩,(R Z2697 u100 100),Z3661⟩,⟨⟨(R Z803 u8 8),(R Z5401 u112 112),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1786 u36 36),Z7134,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2940 121),Z4078⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4584 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1115,(R (R Z5765 u36 36) u100 100),Z1115,Z1115⟩,⟨(R u101 Z2322 101),(R (R Z7681 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3234⟩,⟨⟨(R u74 Z506 74),Z4997,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1423 91),(R (R Z6460 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2573,Z3469⟩,⟨⟨(R u74 Z710 74),Z5184,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1560 27),(R (R Z6947 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2777 u38 38) u56 56),Z3749⟩,⟨⟨Z894,Z5448,Z894,Z894⟩,⟨(R u101 Z1901 101),(R (R Z7342 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2977 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),(R (R Z5546 u36 36) u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u74 Z2150 74),Z7449,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4905,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1199 u88 88),(R Z5851 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2382,(R Z3285 u56 56)⟩,⟨⟨(R u44 Z583 44),Z5048,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1501,Z6592,Z1501,Z1501⟩,Z2616,Z3570⟩,⟨⟨Z761,(R Z5292 u112 112),Z761,Z761⟩,⟨(R Z1630 u24 24),Z7007,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u120 Z2837 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4418,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5606,Z1030,Z1030⟩,⟨(R u44 Z2224 44),(R (R Z7634 u24 24) u88 88),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3173⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4940,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1363 27),Z6084,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2434 u103 103),Z3341⟩,⟨⟨Z665,Z5082,Z665,Z665⟩,⟨Z1517,(R (R Z6794 u24 24) u88 88),Z1517,Z1517⟩,Z2656,Z3632⟩,⟨⟨Z781,(R Z5356 u112 112),Z781,Z781⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7090,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2924 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4542,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z5715 u36 36) u100 100),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2281 37),(R (R Z7656 u24 24) u88 88),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3201⟩,⟨⟨(R u74 Z489 74),(R Z4972 u112 112),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1393 91),(R (R Z6304 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2525 121),Z3386⟩,⟨⟨(R Z694 u10 10),Z5136,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1544,(R (R Z6889 u24 24) u88 88),Z1544,Z1544⟩,(R u37 (R u21 Z2716 21) 37),Z3668⟩,⟨⟨Z809,Z5416,Z809,Z809⟩,⟨(R (R Z1812 u100 100) u103 103),Z7169,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u121 Z2944 121),(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4612,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,(R (R (R Z5773 u36 36) u100 100) u112 112),Z1141,Z1141⟩,⟨Z2339,(R (R Z7685 u24 24) u88 88),Z2339,Z2339⟩,Z3257⟩,⟨⟨(R u74 Z510 74),(R (R Z5013 u36 36) u100 100),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1427 91),(R (R Z6474 u24 24) u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2580,Z3489⟩,⟨⟨(R u74 Z716 74),Z5211,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1570 27),Z6957,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u120 Z2781 120),Z3754⟩,⟨⟨Z908,(R Z5457 u112 112),Z908,Z908⟩,⟨(R u37 Z1969 37),Z7390,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2981 121),Z4210⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26066 ok26066)
