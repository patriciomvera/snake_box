import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s11143 : Store4 := (node (node (node (node (node (lf 57349) (lf 16846151899) (lf 16576151566) (lf 57349)) (node (lf 14429642887) (lf 2023669) (lf 107760730013704) (lf 14429642887)) (node (lf 57727112224777) (lf 3326221) (lf 120953661784076) (lf 57727112224777)) (node (lf 35738356260897) (lf 3309933) (lf 103361072824352) (lf 35738356260897))) (node (node (lf 872488965) (lf 139652943790294) (lf 107764152909892) (lf 872488965)) (node (lf 33537051025421) (lf 2089207) (lf 120952453185548) (lf 33537051025421)) (node (lf 59927477723149) (lf 3162411) (lf 120952453333006) (lf 59927477723149)) (node (lf 116561454579844) (lf 1597504) (lf 990882084955062308) (lf 116561454579844))) (node (node (lf 13356032135) (lf 59930430971973) (lf 7247855624) (lf 13356032135)) (node (lf 18144022421519) (lf 68727732019293) (lf 107756703186956) (lf 18144022421519)) (node (lf 1515687) (lf 3195205) (lf 107759119400974) (lf 1515687)) (node (lf 5302181903) (lf 136347495268392) (lf 8590835820) (lf 5302181903))) (node (node (lf 9961593105864873598982) (lf 66527500754985) (lf 107756703186952) (lf 9961593105864873598982)) (node (lf 1351717) (lf 70926889394241) (lf 103361341259788) (lf 1351717)) (node (lf 1531963) (lf 3342681) (lf 84669374922778) (lf 1531963)) (node (lf 1108007568553951382) (lf 12012584968) (lf 1108007568553951382) (lf 1108007568553951382)))) (node (node (node (lf 286727) (lf 1810525) (lf 108856349188110) (lf 286727)) (node (lf 12349284502) (lf 2023603) (lf 120953527566344) (lf 12349284502)) (node (lf 1342104577880981538) (lf 3260687) (lf 122054381387788) (lf 1342104577880981538)) (node (lf 565315) (lf 3309935) (lf 107759119400992) (lf 565315))) (node (node (lf 4630618117) (lf 8657838175) (lf 16576790636) (lf 4630618117)) (node (lf 51129505521677) (lf 16712122612) (lf 8590049292) (lf 51129505521677)) (node (lf 1482931) (lf 3391797) (lf 8590196750) (lf 1482931)) (node (lf 12027736546106338197510) (lf 15436636262) (lf 90167336304676) (lf 12027736546106338197510))) (node (node (lf 1188972292462395396) (lf 64328745918501) (lf 107756703039496) (lf 1188972292462395396)) (node (lf 122608365592731) (lf 68726792364093) (lf 6979584012) (lf 122608365592731)) (node (lf 1466519) (lf 3342661) (lf 120953259130894) (lf 1466519)) (node (lf 14430150867) (lf 786478) (lf 14430150867) (lf 14430150867))) (node (node (lf 810733705035399300) (lf 1925227) (lf 7382237192) (lf 810733705035399300)) (node (lf 88253503491431971867082756) (lf 3318163) (lf 107759119400972) (lf 88253503491431971867082756)) (node (lf 855787295844221082) (lf 3277149) (lf 738675008666370074) (lf 855787295844221082)) (node (lf 8120967193) (lf 16576741384) (lf 8120967193) (lf 8120967193)))) (node (node (node (lf 1106053) (lf 12839492374438441811996) (lf 7248175118) (lf 1106053)) (node (lf 10404369013426366930962) (lf 9224480056518695862450) (lf 7382827016) (lf 10404369013426366930962)) (node (lf 1342130966965370914) (lf 3195163) (lf 7382859788) (lf 1342130966965370914)) (node (lf 1630403) (lf 3449251) (lf 108858899480608) (lf 1630403))) (node (node (lf 13221798021) (lf 70925010313249) (lf 2147581960) (lf 13221798021)) (node (lf 14832345243) (lf 17114833147) (lf 882790193923571724) (lf 14832345243)) (node (lf 11363716799950966136882) (lf 3359035) (lf 90166933094414) (lf 11363716799950966136882)) (node (lf 745551) (lf 17047249022) (lf 891820486949388356) (lf 745551))) (node (node (lf 1269899) (lf 134155788370116) (lf 7382089736) (lf 1269899)) (node (lf 10625612834976808796184) (lf 70927023726687) (lf 882795691481792524) (lf 10625612834976808796184)) (node (lf 2023575) (lf 3260743) (lf 122053039210510) (lf 2023575)) (node (lf 6241820741) (lf 16643981408) (lf 6241820741) (lf 6241820741))) (node (node (lf 2080563219) (lf 16779141346) (lf 90167201529864) (lf 2080563219)) (node (lf 125356406513826) (lf 3227913) (lf 990900775847247884) (lf 125356406513826)) (node (lf 95509714830349899919622172) (lf 3277151) (lf 990876587799576602) (lf 95509714830349899919622172)) (node (lf 6376104027) (lf 107764152565772) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 1335431) (lf 1135028616763703452) (lf 90167940284452) (lf 1335431)) (node (lf 8043618172539877081226) (lf 16712114357) (lf 2147598348) (lf 8043618172539877081226)) (node (lf 7315365933) (lf 3195173) (lf 84669643309070) (lf 7315365933)) (node (lf 1459221260487139394) (lf 3383707) (lf 7248609312) (lf 1459221260487139394))) (node (node (lf 4764803079) (lf 15504007331) (lf 108856348868616) (lf 4764803079)) (node (lf 1302559) (lf 17114816699) (lf 84669643309068) (lf 1302559)) (node (lf 516135) (lf 3375425) (lf 103361072824334) (lf 516135)) (node (lf 1486246157188972610) (lf 10201333784) (lf 108860241969222) (lf 1486246157188972610))) (node (node (lf 1206988891270258692) (lf 135255434215622) (lf 84669374873608) (lf 1206988891270258692)) (node (lf 303139) (lf 70927023808609) (lf 90166933094412) (lf 303139)) (node (lf 4362543145) (lf 3195211) (lf 8590819342) (lf 4362543145)) (node (lf 16443416773) (lf 138555109113976) (lf 16443416773) (lf 16443416773))) (node (node (lf 14429659287) (lf 13429788191944845590572) (lf 103361341259784) (lf 14429659287)) (node (lf 3154452519) (lf 3195149) (lf 108859033698316) (lf 3154452519)) (node (lf 4228341807) (lf 3309929) (lf 990882084149297184) (lf 4228341807)) (node (lf 6376087579) (lf 16576774156) (lf 6376087579) (lf 6376087579))))) (node (node (node (node (lf 155653) (lf 14967070875) (lf 107756703342606) (lf 155653)) (node (lf 1253401) (lf 2056437) (lf 108858899480584) (lf 1253401)) (node (lf 57728185999369) (lf 3162383) (lf 122052770775052) (lf 57728185999369)) (node (lf 35738222010401) (lf 3342701) (lf 103361341259808) (lf 35738222010401))) (node (node (lf 2483101701) (lf 139652943790238) (lf 12013371496) (lf 2483101701)) (node (lf 51129237069837) (lf 2023655) (lf 6979436556) (lf 51129237069837)) (node (lf 7449468943) (lf 3195179) (lf 6979584014) (lf 7449468943)) (node (lf 125357547602052) (lf 14228676692) (lf 990882085223497764) (lf 125357547602052))) (node (node (lf 108862792450183) (lf 59930430971941) (lf 7382073352) (lf 108862792450183)) (node (lf 52229017165839) (lf 70926889492573) (lf 108856349032460) (lf 52229017165839)) (node (lf 2023609) (lf 3227973) (lf 107759387836430) (lf 2023609)) (node (lf 7449862223) (lf 15301640232) (lf 7449862223) (lf 7449862223))) (node (node (lf 1204243) (lf 66527500738601) (lf 120952453333000) (lf 1204243)) (node (lf 55528088969251) (lf 70926620958785) (lf 103361475477516) (lf 55528088969251)) (node (lf 4094124059) (lf 3178845) (lf 84669643358234) (lf 4094124059)) (node (lf 1108003719927611542) (lf 16575987720) (lf 1108003719927611542) (lf 1108003719927611542)))) (node (node (node (lf 286739) (lf 12839492374438441861204) (lf 135802974158862) (lf 286739)) (node (lf 10404224882845128286226) (lf 2056419) (lf 120953661784072) (lf 10404224882845128286226)) (node (lf 1342130966160048162) (lf 3293455) (lf 7248609292) (lf 1342130966160048162)) (node (lf 581699) (lf 3391859) (lf 107759387836448) (lf 581699))) (node (node (lf 4630814725) (lf 6510338081) (lf 12013535342) (lf 4630814725)) (node (lf 51131384602653) (lf 136905708437688) (lf 84664543035404) (lf 51131384602653)) (node (lf 1532083) (lf 3359031) (lf 882795691481792526) (lf 1532083)) (node (lf 126458200121538) (lf 16644137080) (lf 882808888305942588) (lf 126458200121538))) (node (node (lf 9740061028098481635332) (lf 59930162274341) (lf 120952453185544) (lf 9740061028098481635332)) (node (lf 122056462254230) (lf 139105000128732) (lf 7248019468) (lf 122056462254230)) (node (lf 1564839) (lf 3162439) (lf 120953527566350) (lf 1564839)) (node (lf 8043744303020015894674) (lf 136347495694400) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 954848893111255172) (lf 7449976939) (lf 882795691481792520) (lf 954848893111255172)) (node (lf 88255274378863047984037892) (lf 3383707) (lf 107759387836428) (lf 88255274378863047984037892)) (node (lf 1126004373065261234) (lf 3293533) (lf 846761399589240858) (lf 1126004373065261234)) (node (lf 1549291054145634328) (lf 12013387784) (lf 1549291054145634328) (lf 1549291054145634328)))) (node (node (node (lf 1335429) (lf 138553297944788) (lf 7986839566) (lf 1335429)) (node (lf 6862900449933387776138) (lf 16980582645) (lf 7382859784) (lf 6862900449933387776138)) (node (lf 3020201997) (lf 3277083) (lf 882790193923571726) (lf 3020201997)) (node (lf 1728707) (lf 3187075) (lf 120953259130912) (lf 1728707))) (node (node (lf 1006706695) (lf 8657838113) (lf 90162369495048) (lf 1006706695)) (node (lf 121508719730843) (lf 16980599019) (lf 891797393312530444) (lf 121508719730843)) (node (lf 11363716797751741530148) (lf 3277117) (lf 90167201529870) (lf 11363716797751741530148)) (node (lf 876623) (lf 125357412614240) (lf 107759522381892) (lf 876623))) (node (node (lf 147336437276676) (lf 134155788370084) (lf 8590049288) (lf 147336437276676)) (node (lf 10625756950164884652056) (lf 140204511772862) (lf 891802890870751244) (lf 10625756950164884652056)) (node (lf 9076653869361316282518) (lf 3293511) (lf 7248609294) (lf 9076653869361316282518)) (node (lf 7852499029) (lf 126459138850916) (lf 7852499029) (lf 7852499029))) (node (node (lf 10268893331) (lf 1639378441399517284) (lf 90167335747592) (lf 10268893331)) (node (lf 1026919682161262724) (lf 3293449) (lf 999907975236206604) (lf 1026919682161262724)) (node (lf 95509714816837451367415836) (lf 3318163) (lf 84669778165786) (lf 95509714816837451367415836)) (node (lf 6241869907) (lf 135804584968204) (lf 6241869907) (lf 6241869907)))) (node (node (node (lf 1335443) (lf 105784551419033653416149022) (lf 98417297424420) (lf 1335443)) (node (lf 1286173) (lf 16443547861) (lf 90162369511436) (lf 1286173)) (node (lf 7315234829) (lf 3309861) (lf 90162369658894) (lf 7315234829)) (node (lf 1459212463387459588) (lf 13087473688) (lf 7382859808) (lf 1459212463387459588))) (node (node (lf 1543626759) (lf 15772442787) (lf 120952453169160) (lf 1543626759)) (node (lf 18144022454295) (lf 16846250171) (lf 84669777526796) (lf 18144022454295)) (node (lf 93696104730989123072213014) (lf 3408193) (lf 103361341259790) (lf 93696104730989123072213014)) (node (lf 128657491771530) (lf 711654509474201628) (lf 120953661882460) (lf 128657491771530))) (node (node (lf 1216014782356905990) (lf 135255434215590) (lf 84669643309064) (lf 1216014782356905990)) (node (lf 6644080675) (lf 70927023808577) (lf 90167201529868) (lf 6644080675)) (node (lf 4362543129) (lf 3244363) (lf 8590835726) (lf 4362543129)) (node (lf 1761367) (lf 1135043453861691488) (lf 1761367) (lf 1761367))) (node (node (lf 10671546515) (lf 13503516619794991923246) (lf 103361475477512) (lf 10671546515)) (node (lf 15503515811) (lf 3244301) (lf 108860241657868) (lf 15503515811)) (node (lf 4228243487) (lf 3178861) (lf 999889283538255904) (lf 4228243487)) (node (lf 14967087323) (lf 12013387788) (lf 14967087323) (lf 14967087323))))) (node (node (node (node (lf 286725) (lf 14698569883) (lf 107764152565774) (lf 286725)) (node (lf 18143619768329) (lf 2007251) (lf 108859033698312) (lf 18143619768329)) (node (lf 10920940896786378440740) (lf 3211535) (lf 122053039210508) (lf 10920940896786378440740)) (node (lf 11806492703664705601592) (lf 3211631) (lf 990899676335603744) (lf 11806492703664705601592))) (node (node (lf 4630585349) (lf 1144036915530088606) (lf 12013387880) (lf 4630585349)) (node (lf 51131384569883) (lf 2023639) (lf 7247872012) (lf 51131384569883)) (node (lf 434227) (lf 3309867) (lf 7248019470) (lf 434227)) (node (lf 1026937276495052932) (lf 14362894422) (lf 990882085357715492) (lf 1026937276495052932))) (node (node (lf 9740061028098481635332) (lf 64328477483077) (lf 8590032904) (lf 9740061028098481635332)) (node (lf 34636696870927) (lf 70926889492541) (lf 120952453333004) (lf 34636696870927)) (node (lf 1564851) (lf 3260741) (lf 107759522054158) (lf 1564851)) (node (lf 6375989263) (lf 15435874344) (lf 6375989263) (lf 6375989263))) (node (node (lf 1269907) (lf 1621353597059760168) (lf 6979584008) (lf 1269907)) (node (lf 55528357437477) (lf 3162371) (lf 990899676335603724) (lf 55528357437477)) (node (lf 94905178124558541550665754) (lf 3195229) (lf 84669777575962) (lf 94905178124558541550665754)) (node (lf 8120967255) (lf 107764152565768) (lf 8120967255) (lf 8120967255)))) (node (node (node (lf 548883) (lf 12839366271999406669852) (lf 6979739662) (lf 548883)) (node (lf 10404368998033204142098) (lf 1859795) (lf 122053173428232) (lf 10404368998033204142098)) (node (lf 1342130966965370924) (lf 3326223) (lf 7382827020) (lf 1342130966965370924)) (node (lf 811075) (lf 3424627) (lf 107759522054176) (lf 811075))) (node (node (lf 1351813) (lf 8657838173) (lf 939622408) (lf 1351813)) (node (lf 51131384569869) (lf 136905708437688) (lf 738675003700232204) (lf 51131384569869)) (node (lf 1466531) (lf 3408183) (lf 891802890870751246) (lf 1466531)) (node (lf 117661100425350) (lf 16644595832) (lf 990895279363031100) (lf 117661100425350))) (node (node (lf 1188972293469052934) (lf 125909316706469) (lf 6979436552) (lf 1188972293469052934)) (node (lf 122058542669978) (lf 1139548161054572732) (lf 7382237196) (lf 122058542669978)) (node (lf 1564823) (lf 3211591) (lf 120953661784078) (lf 1564823)) (node (lf 1744981) (lf 138546787385408) (lf 1744981) (lf 1744981))) (node (node (lf 954862087250788484) (lf 893035) (lf 891802890870751240) (lf 954862087250788484)) (node (lf 88255274414894044026257412) (lf 3178761) (lf 107759522054156) (lf 88255274414894044026257412)) (node (lf 68723570860061) (lf 3342685) (lf 8191237158922709663770) (lf 68723570860061)) (node (lf 1549304248285167640) (lf 16576151564) (lf 1549304248285167640) (lf 1549304248285167640)))) (node (node (node (lf 1597573) (lf 121510666338460) (lf 8590352398) (lf 1597573)) (node (lf 8043492070650799079562) (lf 16712114405) (lf 8590819336) (lf 8043492070650799079562)) (node (lf 7315234853) (lf 3211553) (lf 891797393312530446) (lf 7315234853)) (node (lf 1859779) (lf 3219847) (lf 120953527566368) (lf 1859779))) (node (node (lf 1543577607) (lf 15504023779) (lf 103358119641096) (lf 1543577607)) (node (lf 14832607389) (lf 16980599003) (lf 999883785980035084) (lf 14832607389)) (node (lf 12685058213) (lf 3309885) (lf 882808885621522446) (lf 12685058213)) (node (lf 745539) (lf 126456924258400) (lf 107760730341444) (lf 745539))) (node (node (lf 147337511018500) (lf 1099004218327990436) (lf 84664543035400) (lf 147337511018500)) (node (lf 10625756967207516209176) (lf 70927023841401) (lf 990882084149297164) (lf 10625756967207516209176)) (node (lf 4362543157) (lf 3342663) (lf 8590786574) (lf 4362543157)) (node (lf 14295916741) (lf 136354743648356) (lf 14295916741) (lf 14295916741))) (node (node (lf 10671562903) (lf 1639370194860933164) (lf 90168543707144) (lf 10671562903)) (node (lf 1026919682161262724) (lf 3326217) (lf 108858631045132) (lf 1026919682161262724)) (node (lf 139100906021045) (lf 3342687) (lf 882795691481792544) (lf 139100906021045)) (node (lf 8255152219) (lf 12013338636) (lf 8255152219) (lf 8255152219)))) (node (node (node (lf 1597603) (lf 105785658228184424664121374) (lf 98417297440804) (lf 1597603)) (node (lf 18143888236557) (lf 974935) (lf 103358119657484) (lf 18143888236557)) (node (lf 59927477723173) (lf 3375401) (lf 103358119804942) (lf 59927477723173)) (node (lf 1459221259480481796) (lf 13087014952) (lf 882795693897973796) (lf 1459221259480481796))) (node (node (lf 4764852231) (lf 1876069) (lf 122052099014664) (lf 4764852231)) (node (lf 18144022454287) (lf 16846119099) (lf 90162369658892) (lf 18144022454287)) (node (lf 1515699) (lf 3440961) (lf 990899676335603726) (lf 1515699)) (node (lf 6375989319) (lf 4295327784) (lf 120953661915228) (lf 6375989319))) (node (node (lf 1216014783430647814) (lf 66527500755045) (lf 84669777526792) (lf 1216014783430647814)) (node (lf 319523) (lf 70927023611969) (lf 90167335747596) (lf 319523)) (node (lf 3825541145) (lf 3211609) (lf 738675003700281370) (lf 3825541145)) (node (lf 6376054855) (lf 1144050653250650208) (lf 6376054855) (lf 6376054855))) (node (node (lf 14429642899) (lf 13503584176538449985582) (lf 107759387836424) (lf 14429642899)) (node (lf 22542605918217) (lf 3260685) (lf 120953259130892) (lf 22542605918217)) (node (lf 12819325087) (lf 3195245) (lf 90166933094432) (lf 12819325087)) (node (lf 14832853147) (lf 16576790540) (lf 14832853147) (lf 14832853147))))) (node (node (node (node (lf 155655) (lf 16846119067) (lf 107760126033934) (lf 155655)) (node (lf 2214797321) (lf 2007219) (lf 120953259130888) (lf 2214797321)) (node (lf 10920940896786378440712) (lf 3244303) (lf 122053173428236) (lf 10920940896786378440712)) (node (lf 11806492703664705568800) (lf 3285391) (lf 999906875724562464) (lf 11806492703664705568800))) (node (node (lf 2483134469) (lf 53332690051105) (lf 12013387884) (lf 2483134469)) (node (lf 33537319477261) (lf 8658034793) (lf 7382089740) (lf 33537319477261)) (node (lf 483379) (lf 3375413) (lf 7382237198) (lf 483379)) (node (lf 12027664488512300269574) (lf 1597536) (lf 90167202086948) (lf 12027664488512300269574))) (node (node (lf 1188963496369373188) (lf 57731139018789) (lf 2147598344) (lf 1188963496369373188)) (node (lf 52228882915343) (lf 68727329366109) (lf 122052099178508) (lf 52228882915343)) (node (lf 1466535) (lf 3293509) (lf 108858899480590) (lf 1466535)) (node (lf 7449731087) (lf 16643981352) (lf 7449731087) (lf 7449731087))) (node (node (lf 1728659) (lf 1621361843598295080) (lf 7248019464) (lf 1728659)) (node (lf 55528894308389) (lf 3252619) (lf 999906875724562444) (lf 55528894308389)) (node (lf 138001394393243) (lf 3244381) (lf 738675008532152346) (lf 138001394393243)) (node (lf 8120967253) (lf 12013338632) (lf 8120967253) (lf 8120967253)))) (node (node (node (lf 9518817198302440767492) (lf 12839492374438441861148) (lf 7986806798) (lf 9518817198302440767492)) (node (lf 10404369013426501156891) (lf 1859763) (lf 7248609288) (lf 10404369013426501156891)) (node (lf 1342130966965354530) (lf 3162395) (lf 8590786572) (lf 1342130966965354530)) (node (lf 1614019) (lf 3252619) (lf 107760730013728) (lf 1614019))) (node (node (lf 1613957) (lf 6510321697) (lf 84664140267528) (lf 1613957)) (node (lf 12684861595) (lf 8389615675) (lf 846761396367736844) (lf 12684861595)) (node (lf 1482805) (lf 3424567) (lf 990882084149297166) (lf 1482805)) (node (lf 126457193447558) (lf 16913031292) (lf 891820485741428804) (lf 126457193447558))) (node (node (lf 1188972293469052932) (lf 134705543946405) (lf 7247872008) (lf 1188972293469052932)) (node (lf 122058542669974) (lf 2089087) (lf 8590196748) (lf 122058542669974)) (node (lf 1368215) (lf 3227975) (lf 120954869743630) (lf 1368215)) (node (lf 6241820755) (lf 139646433230912) (lf 6241820755) (lf 6241820755))) (node (node (lf 954862087519223940) (lf 909419) (lf 90166933094408) (lf 954862087519223940)) (node (lf 98967120789636) (lf 3211529) (lf 107760730013708) (lf 98967120789636)) (node (lf 95507501207548606221221916) (lf 3211615) (lf 882790196742488090) (lf 95507501207548606221221916)) (node (lf 1549304248956272664) (lf 98417296834572) (lf 1549304248956272664) (lf 1549304248956272664)))) (node (node (node (lf 1138823) (lf 138553297944732) (lf 90166933217316) (lf 1138823)) (node (lf 8043618171440365453450) (lf 16712114389) (lf 84664140283916) (lf 8043618171440365453450)) (node (lf 4094009357) (lf 3277089) (lf 84669374873614) (lf 4094009357)) (node (lf 1613893) (lf 3416479) (lf 122053039210528) (lf 1613893))) (node (node (lf 2617319431) (lf 15772459235) (lf 107756703023112) (lf 2617319431)) (node (lf 120958896808090) (lf 16980598971) (lf 84669374873612) (lf 120958896808090)) (node (lf 466983) (lf 3350935) (lf 891816085010481166) (lf 466983)) (node (lf 876635) (lf 1134990677302935576) (lf 990900777055387718) (lf 876635))) (node (node (lf 147337511141389) (lf 61029942616135) (lf 738675003700232200) (lf 147337511141389)) (node (lf 2617548835) (lf 70927023841345) (lf 999889283538255884) (lf 2617548835)) (node (lf 3825639465) (lf 3162443) (lf 7382859790) (lf 3825639465)) (node (lf 14832804037) (lf 136354877866086) (lf 14832804037) (lf 14832804037))) (node (node (lf 10268893319) (lf 1639378441399517228) (lf 103361072824328) (lf 10268893319)) (node (lf 125356406513796) (lf 3178765) (lf 108858899480588) (lf 125356406513796)) (node (lf 4362592287) (lf 3211625) (lf 891802890870751264) (lf 4362592287)) (node (lf 6241869851) (lf 12013371404) (lf 6241869851) (lf 6241869851)))) (node (node (node (lf 7158066364012550996100) (lf 140202699612375) (lf 107764152860740) (lf 7158066364012550996100)) (node (lf 51129505521691) (lf 2040055) (lf 107756703039500) (lf 51129505521691)) (node (lf 59926403915789) (lf 3424553) (lf 107756703186958) (lf 59926403915789)) (node (lf 11953940565910645915652) (lf 107214464090164) (lf 882795694300626980) (lf 11953940565910645915652))) (node (node (lf 13355901063) (lf 59930162520101) (lf 6979420168) (lf 13355901063)) (node (lf 52229017165851) (lf 2072701) (lf 103358119804940) (lf 52229017165851)) (node (lf 1564857) (lf 3178821) (lf 999906875724562446) (lf 1564857)) (node (lf 7449731143) (lf 6442811432) (lf 8590819432) (lf 7449731143))) (node (node (lf 1216014783430770703) (lf 57731273498665) (lf 90162369658888) (lf 1216014783430770703)) (node (lf 15235063971) (lf 70926889590849) (lf 882808885621522444) (lf 15235063971)) (node (lf 16711622837) (lf 3227993) (lf 882790193923620890) (lf 16711622837)) (node (lf 122609976631495) (lf 1144052852273938528) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 10671546503) (lf 111830139851395718072385586) (lf 107759522054152) (lf 10671546503)) (node (lf 31338833158153) (lf 3293453) (lf 120953527566348) (lf 31338833158153)) (node (lf 17114325179) (lf 3244397) (lf 90167201529888) (lf 17114325179)) (node (lf 14967070931) (lf 7986216974) (lf 14967070931) (lf 14967070931))))))
set_option maxRecDepth 524288 in
private def p11143 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x91c12585528bbb150c121854088730cb403bc031034901ce03b8073003d0df6019837d00b90f5e125824309d10dce18785c7038a0dca1eac033007a10e21ccc029073101f603e801e87a700a42f543c78066012201fc03f035d01a60168068824b05cc0b8815502490b462ee820c843b0b4410e43c58bee0162087c26d021d0c7e0148052856b057c0774187863e061a159c2b3056a06ea07ac011003203d21e1c0270486195a131c1890c4d097613183c7078a09741e1426387aa098c13083d287ab0f5c12f83d48cb7009c08f80548c8b0154004864486a7062c32d426584ca0ba41a946558caa172a30ac1d90c29197e010865d8152014a32dc5ff04d606e2075c0d901d51966010865784ea170c02a4631804a18c22ebc5d701d5193601e81c100b506e61a781b88c1700940cd8047039a182a325c30d0c950b4e043864c821709b40854231858608c410842b982460e1a0bfc2b902fe0b4a32ac17d012d08e611c81848c73048c31c465387120c2a328c0bd07211936019864c872f02c40328096842706ec04b82bb02d5077e0fd821283970bbc17c839680cf019c0ef81ca8c9f09bc08545ff837e17fa30fc0330c3d0c4e0fb80bd06260232312c62501e11936061822b0c960c2606983170611192e0e280c300b5172602d85c900a50cde0be83368c93021c2f243998732014a173c11b05cd0e661cc819c8c8f07740d3463382260dbe13780d90c650cbe197836e8c8b18942fe462f82260152148c02102020d4431785fc840b081414846438c4a0152320c1130c7f180417b85c7071d085e17f82f7064a171c10b463d85ee016231dc23504b50e3e0e3838e8b9b17340854363801a0d8a1b8c30100a50d46123819c85db086c1b8835080ff0d2c176407b80f601fc00f431386260c2402d463980c21714085463781b2042a31ac29b04a50d9e0f5835706cd18ce091810a8c6307440cd461583aa0a42304c1b7041d0cb6126824f0521003618781f7001a0232048c30f03ee0244006c00d065917fe12b81328bdf0e241a945e58066011a2e5c06501290e5e0108052872b00a40cd439383ba0d7a1c8c03300b50e3e019838d824601721c5c03300b9088e11182b902fe05aa1b9c0c70bde001e003805a86bf00f40d3435b80660bdc2e3805c842f0174004810a82bb00840ae412b8256085a173c1890c2906a60c482e6833706240cd419f8312067a0ccc189033106760c4819c8267062c0d44125824a04ca0d3c18b034d0cde095860884ff0e4413f413b872204ea186c33706190cbe1ca832e86330e5418c4359872e0e2a19ac37306690d5e1c7835e869f0e3c1a7432d87260cb2007c393001d09fe1c6827e83730d6c0dc432f86b206e2196c357037104ee197813a85cb0cb409d400f85ca003a1c3c1c10b950a7e14f85e481270144049409780a2025a04cc051013106ae0c881aa85a70a84169409580a202520e5c19303950aa614f82a884b30a8c12c425b8546096a0d6c191035906960c781a48347063c0d141e1854a0782144c2890bfd08560e6821486e30e1c1b8462f86820bba1c4c373071118b6168827c85cf00a408f824b05cd18ae08d805482bb17f4023815d026117d62f3827485eb063c2fa40f7866e0bd2078c0390c39004e07b801301e118a600580908c4f00a41734311872a0c420d0c18f0341189617782f9872a0be2311c18f0062068a310c61f00a5180e02886028c1b0b2413b43218c1a0c8210bc609042d187e17c839505de187604380468c370014085461983920a421c5c38b04fd185e048800b021d1856014824105cd184e043804c809f021c069404d809e000402645cf83a2173a307c18f0c1d184617e831701a9183e01781a48c1b0e4c19f416b825605aa2f6c2a50bd9082e116820a8c17020c0354609856e05aa303c19505210cce1c3833286030cdc1804317870e0c5a1b2c39506c9078e15281e28c0b07ec11145e980a201942f4460380ca080c04a4601804201522ffc147051e096a2fec02100910c4e1c383128bf717dc02a45f987020daa2fbc5c304ed17d601781d7034117ce2e1827487030dcc1c045f180b60df6023830386060e4c17643298066015417c839505de011a156c29f05590bc61c782f082cb0e541be40cd86520332093c12702c917be0fc80c701190d061ca83408b9f062401485cf00a517b60e481e28bd7062402a85cf83360e66180833706910cc61a7838f060d0cae0e0803d00ae172402d42ab87320cc2098c1050276173c18e40cd824a04c2065c0cb029a033214cc0d305f20e5418a415f853e0a640af82aa86530cec1cb832885d70bac195813a863f0cf41c8831e8bd307f404a428b8516094a0b4c12b02d108e609d85cf067103ee15180fb0472096a1bcc29b04a10ba617483788bbf177c2f085e786fe0d0e1c78342835f06440d7437784ce0df41ca83768bcb0a5415445e387260c822f0c189048200940ce42e780aa0bec17383430339177e12082748bbb0bf41b4c38706d1176e0c4824b005606722ecc02302020122192c2e9064903b60158189033a03b42ebc34706370dcc18d4323872a0c8a2eac05d0b8b171419145d3859209e22e8c03900910d2e1c9834a8b9f0e6419545cd86420e4c17b45cb807a01722e4c2f70b8f0e4c181430f87260c3a2e2c3950609170e1c0837305fd) (ReplayFast.packedGroup 6 0x1a023c02d0052015417d8343033a08f417882f707a6073400580330652011c06e812f024a05d405280870ac502960e68373010e165c05282bf03bd0496334856b014e158a083c02900aa0bec1a1835105e2002c083408f8016006c1e9812b0092002c082853b0a4a029c1cc8245032e1774123823d003600a402a82fb05e20bdc18782ff066a0f4c0e6844f011e01a428c408f814e1044209808f02c615440ef82bf014a04940b8812f064e060c0c082eb008d041600d81050052015417d83430c4e0672082c01b0092002c014810500aa0bec178834306a2041e23881570afd041600d8049001600a40cb844f0a6617740808645044d022e0e385f08037041404581070036002c0ae802900a60bec178800b022e05d6019861d0b05041e04581050036002c083817382e6029c056859482e7160c05485ac82df119c0538478820f002c334809b022e041c2b5401b82de006c31383988037002c04d801b08ce02a4244416f832e05b605a80d082af00a432441058016022c089802908e215fc0198621015202742d181570acd022e005816d0a9614940548399047a04141ca808a82db002c045800b032e02d4068810482bb045c23c408b822e14ea003c163017a0574003808a82bb06c40d986168093012400580290aa6123c19480870b3104ae0e8854a824f187c0294049822e0124093800b0a7611e401480330c42026c04e80a90ad616b4083c3970bd207f40be812a81cb07142f840498016123c2a9800b020e01241cc80e5047a0e542d341078016026c00d810682af07f401980290c3a0854177412780161662046c0bd0119043e0ba806e8217044c2bf4109869203dc30e41078226169a082c1130a6503b60e381f9018e0872062c0af0b950286094812d01dd002e173800a806f07340ef400b806e046c22683d300160744243400b805200dc232805505ee0c3c17f832507a60734131823d0142031423b80a7001601a422c40c5805a04d405a85f6801702f400540bb825e05ca050c2e7006e00a408d80a104da02ec12585db01b218dc2f383470692198c0768325060203e40ab810f00b2041c0bc816d055e0274093831c817700dc23740a18ce200de173803680d317a41cb8337043100de08d8069014200a402a82fb05e20f4c131823d072a0bf418b82f7061e0bfc19281a9010e074430e83290012103420785490a7200dc05c810b0bd202ec28b40a18052015417d82f107a60734131823d072a00b41a181a90b02148c01985fd008e04bc050856101ba164a050c05505ee0c3c17f8335064a02842ff810902c6029406280f902de0b1408240dd80ca175a034c029023601540d48531035215f417d82f10cad006e0148395026a0c7c11e801b033a01a41a4808301ee179205dc5ff02c605ec05d810f001203740ae40d1805a04d41ca831f0036037c1bc806e806f029c04383710c26034401a803702b2060409846718352117a2ffc0a10017058c087800b011517ce13582410be90c8619085fe87d3180413583e884ef0b0c13b43e9849617ca1f3c3e907ce054a337c26b04e517c601985f08cdb046c300463d8246085e10b8054840b081404c42ed815a0bb2084c1630142042431e421585f20d0410a464b826a192a10cc0b1043119ae04e80d28cd3028404e8582878b0b0c1e24667832a037c00f4627847a0e522f3c19d0bce09e2023c0470106189a047c163011d09de13582768bef17dc037466583a21222331c24b044d0c8e191810a8cc3000c046464f8bd212e204bc0af012d18de2ed8347064a09b408a86368b2707442c9420d83ee027c106421983fa0862325c065015e01a2316c2030c95182e0b1810e872f07f41cb420f83ee028c10745ff81b2193a01cc0390bfd023e0fc80bf011d0d4e03280af005a04d40374205840e08120e1c1c30c59089e0158226866706fc1a940a5822e0cca048c0a501210bb609082ec8627027c18941a7837a069a0eec1c103b90f0e08f83c286e3009430e435180560d4211dc23b06e117d62fa819c80f301e42f64395826a004a03ac075019d0dc615d8270863f00b41b84215872a085418f45e9816217a2303c1fd016608622ebc0b10c150aa605485ce8327064c3034297852e0aa2155c0390555089e2eb819c8437030c0e2822703e2086a325c0650131191e010864886a700f41a9462984d609d21c9c02f0341024e0328092855706f432341278556049a0e5c1150995061e14982a88213178c187810d021206dc31440fb838e03ea024c0210066072c024410582b2061c08243338142058c02c817306660bf2198c03d066217fa10dc39304350dd618683748bd702a402b42eb806a0baa2e8c1c50bd503ee07d805c818300f42ff409182c609bc048403b8076030402d45b589d6045c2d542b986aa0c3415c45438b16150c2da85b302460f222dac2330b6903ee185838904f9006600c80fb035d04ce0df813287270dd4186805a871b171c1c6407f8072174403f85fe86e304d407742ed859209ac1e241dd872600f43258354834f00e40ee82ed034d02360fb809f01190a460198290826700e40994215813608521b6c20f06e20db2168c0a905a2015a175c03705d5195e0128648827f053409f80888c4f00b403685f7803603ca1afc1db03820d7a2f5c0c7072117762ee852b0a62090429945dd8bba)) (q (ReplayFast.packedGroup 6 0x3b2058c5e3022501ee0fe80b100f5044e1bd811283af046424e415982b201720e9c0bd061219420e7c2f90622198432e40b7816e11020e2c0870995052e0b582bb0295019e0ea8066837f0d9c06e4197804e065c3174015802a17a2059c1fd016617a40ff80750c9500560fe8051005a02c40ff8014835b0dac1c080b683530a140d441698ba20dd4076414b835a05a4028812e80f30a9403c4055805a01520a4c26d029104a60e38214817f052c021401d803a14fc2c380bd0ad9007600e851f017e144a087c129021e0f6c16b83ca837700cc0e283c7060601720d6c2bd02d504d601985d88267074c099401d81860072029c0530cba020200fc05100ca007a07ac05100ca004c0188135012e199c12680f480d3075c0344097812e18541a941ab83ba140a0cac0b9017a193a07cc1d701f201a2067c1d3039e0d6200ac015019d064e08d85ea81e30904078415d83ba135a08ec11d059202ac0ae4191839a037203dc06503fe057a00ac01500f501ae00a806a80e70054039418f802a0aca0afc015037d04be00a81ba803f005400f40a381460202078c1d10331031e06381c50146172203cc29b0c3100460d680110355005600980f100f204bc00a407980f20e9a078c3a1074e03c41d84079875a07a41d3819103ce0e8c03c81e481e30b74078412f8526064a079c4df05921392073c4c5059212fa00ac015074100760638080802b0ebc09780f105c200540c783b2802b08f41ce801d002a057c0ca80f3073e039c1da412f825e03c20cac195032209620cec5b5023609120c9c2a10562064a0c7c195031e007400a82b5052a0952097c3ad05be0eba078c19101e2097c0ca82590b82095c2df40f181e2097c0c7819d0b1e04bc240419d801603c60c784ef01e2090428740f1831e13bc2228025033a0d2407b818f09de097c222802501e2133a12fc18f032213ec2d8800b0b7107960f283a483d30e6c0f483ac84bb00841be4253804617c20a3c26b028e17d2128c1e102ea078a125c0490a81081e153823307a1072e15b82cc8293046c30d862a828f0904103412d854a0a8c0d5412987ba0f7c16f83ce81f300bc0eb80f8822709b408a8274812b080c04a410b84d60f0a077c38f06160e241378123038e051c13d40e18216072a05bc26d02321832040c4ab0ac6159413580810aba0f0c2b040818aca158c13584ab08aa002c2af8623047a01f608d865880db0b241b6406b810201f202ac06b00da04d405b404784d6041a00dc1230226006a009c0550026011c08a83f6808f015400980e1008d004e0778013083503be0a48013851e0a1c096812901de004c01882508293015408d83ee828f00941c78305060e0d041788263033904f601085fa81cf097c07340a186b6180202ac13d00aa00c4050414584d6196202ac0550a86001c1fb405580aa107c00583f480ab015413581450bbe0fc431f8404828b0f9400383e0827b04f41448287055a0a3c1298055049609740a38145027a0524211841f07ce0fd41f4803a849700bc143828f04a6068a02ac3eb028a05240a3813d00aa109409681290496040420e83fb0016108401880ee849710ac09e8287055a0efc12583c084c7097c1e3425784ae0ea2125c2e30779049610181248217046c08541cb839612f20bdc1c704d605ea001c26f0005091608c84de844f04841648056801b0084006421d839a0e4a107c22d0586083a0ecc1d90871086e019821a81cb030c07242198cbe02a4308421584de18e2109c12302dd06f6141828a82bb0d940b2815c820f06f408340e781ce00ea0b1c33102c5084608a836e831b063406d800e828305040a78088840f092c01d410f85b6043a0ffc0650ca9019e0ff8066837f014410941b385d20bca0d8c1b10b56001c27041b18b06138429d847900420bd42d6800d8c3e197a001c0a3038e02f400682f70cba0004001831283530a34129419785fe060e192863282af047c135815683030a7c14b860e82fb008408d832882f7046c31e4179857203020b7c0c10bde095c13581bf04f5059e1eb84d0821f0b5416c83cc812f081c04b40f9821e181a01dc03b0a61035610180c4807705bc2d08167082e10642be846f09b202a432f822f010e00cc01082f705f60bf42e382f1062e0e2c01d804501f203520b7c4d90b4e002c0b74175840601440b9c191037504462e28110808317ac2e1827680230044020863b034505c63188109804a00cc084416f85ea16720b3c531038e16a20b1c0bd0c99015e02b82ff05fa0e041b4815d8c1209e2087c0b500ca043c1cb415986460c120abc2c30bf5014e051805282a70bac19c4133839e09fa098c2f10bb1011e08f8046812f01940b3809681bb02ac06e40d581aa034c0ac8177026104be01086250c5504ae00e823b037502660b0809880ff008c03f412580ca025a03fc10100fd041e0c581f103720aaa05dc02301750416161866e81d7095c080824304ca04ca06ec2c9042102ee078811f0c85029611b82710506094a047c11501d501be08a85f280ab109c2148152808f044c20d401b86420d42003c08f020a006c02483d30016001c332800b02e600a419480870b9e1652003c107005a00a402a82ff066a0f4c0e6800b008e11e4233816f000e116c0588065072e08640378161057e02ea003c05505ee0c3c2e382ff064a) (ReplayFast.packedGroup 6 0x8f4314837b0706178c1808148803f00b40e380250056007c0e284cb07f20fdc1178171013e13ac25c805101ea06c405582d3008e141405c82030116019c316812f05760cb4311401f805a00940218171003e071c043822f013e12c401580d102e2021c117809f0962137c05582d3008e139c05c807e808700b4012801f098218c41a38381098213241208105099d007e015801f00620184037403181ea192c0a881430111007e016802b0096071c0128087045e027c0098031003e068407d80110c4607341268079008601940ba8081057618b2021c4af035a037200fc02b005a012c02f8025045e021c009803100de022c1dc813f0282007c06f807502960194049820501360b4c1f9401f80a2010c00f408b80ca014401881c7040604bc040862d0476052c00f814d017d020610180b90192011c04d815e80ff080c111862c80df00b40e380250096021c117809f0161012e015802504d60fb4264804b01ea02040fb812b0986018600c831e809700ac0098031004a09ac104802d0066071c07384bf0222068407d80110c4608f412680790cde08041bd85c70bc60244091811900c2020408680b900ca0262023c309072100ae0e3802d004a006c043822f013e05c401584eb09b6142c03f805d09ed00ae0e3802d004a006c043822f013e00cc023804b00ba00ac08a405d810e00bc0d08011034607340ea81db0c6a07ac11a823706c200fc07b82510c92008c256404b838e009400d8087045e027c05b80e1015e0194092809502c202e402e806e808f0094016801b02e208240198047022a13a40b380f30261011e0e3802d004a006c043822f013e00bc02381a10022068c0e681d503b618d40f58235046e0d7401f836504a203742574047804a09ac0e3801b010e08bc04f8033016e022c023815d0096041a045c051005e080c097806f0046022c05c862d02fe08ec112806b0bda078c0d481a481c3011c0ae80e5028d027e04f81d2816f12b425b84b901d612ca016c025005a110421f824101e20d1c1c08105088902c601284b9096e03b4259402d886e02c41378025086208bc1f1802d038e11040d081cd021210bc07a843501c202da088c4cb0986084c26440b1886610fc22082430161042604f80bd06c60832076c33302de07dc0f240e18bf20372058c0b10421031e013815680bf0a1c02f40b7816e10d2039c18f0595017e14082850506076202dc297053e01da021c07300850126091825c8037012400d805b00be0424088405f8af200ec0b4857f0af609ac0f8812b0aee004422f8019006600840638081005e014402f81a080b7012425e84c7099210c40118101024606ea024c01b029e038402d8049004e05940c181d1048e03b40cf41838c8211820b2c5850522118a02dc1c70af215d401481d103360cfc1a485c70602117c01985cf00b6014c04d816482d3001c2ba40e1829e065c07041658172180a070c45f005e15fc13581a3047a038432c414f804a12f4264843109960404121814f099d017e0e4805e829f0a9c0a74047887e142c281804709e9053e1bb8104828f10f427980eb0a09041e27d81070a1104c6337813106fd04ae0e3818b03720302015c1c7005503be010817a803708240d982f5009208240d9801b05ea19040778574803708240d982f5009208240d9845f05ea006c2304129800e1182088c64108c904263208467023e090c314837b0bc618ca076c183068d0126024858881b3048402c405f80d6078202ec1c704de048c06c811100bd00de109846c804b009427f8037004a13f427f84a103661394084843a806f009427e826b006e12840e381b3006210ec019808701da00440d081db039a048c02e830b060e0e24178835704f6013413081ec81db00940ff84fc81cb008c072403d854e07ba01bc02509aa128427f81c7087600cc015c1230baa0842012c1b300560094252826b085a128c17a849f03ae177a012c037007a071c07d80ed010e005410a802509ce12c4115816909dd03b601e803701f6110421e84370312005421780ed0889005602881fd002a04ac1cb40fb8c4600c400881a1049a07240f0814f04b600fa01bc2f5038e051c019808701f600941b885f105de02e405e8195006e17a425b40fb8066071c275826b024603ec02e82cf060e181417880b90c3a00140ce8128828f0bd40e38441087e10dc1358123006e0c141c2805f04fa02e40a34037848205941a080370cdd00f601e819907aa06aa01ec1fb04de048c1e4803d046613ea0d5c179038506660d584f4807b00f40fc8386806f066415f80368387071c27b84f309f609ac09180c30386194c030402b805606ca10ac0e50be202f425a406f807605e4269402b8056126c252842d0046128c17a806f093d05760ae84d280570bd408a802b022a008c043864901160bbc05c80bd068206542ed85e9096100ae220802b086d045601d843309a2136c084c1090bc1012e011804a805700ac08a41f981f60c1c167834f06be08820d9c4c5093210c417a84c10066071c26484cb0bc20e3419f4147859e181208ac115028d03b60e3822901d9012e15381010486012c0d9826681a302bc06840ed83f203b20ffc4a10a02084c27841d782da075a0cec16d033907a605e866a819f033c17241e78bd6085c00285cc83cb048c24b4113840604ba076c26b065e))) (q (q (ReplayFast.packedGroup 6 0x440ed8033804608bc043821d03d500ae01180210cba0bf41b482fb05e202a40288097007601b400b80370c26187407a8177020601041078098803f01740138003023600c401382c304d6008c09e8002801f00c40138003018e009c0118003004200c4048865d05fe0e04019800f005608fc01980910042197417e836905f60bc4054822f002e184c30e8037003e03740bb80fd01fe00d40fa80ce801f008c0018091004e00c401b800304d6047c01080910cba0bfc1c0803d0636003c09c813701fa035c0c280cd01d1003e00180910152003c0bb8016807b0b1c1248278801f008432e82fd062e0bec17882ff063602a408f803d0096011407f8185067a0cec09d822f01a601c400782c103ea0db2007c65d05ee0634054811f001e04cc168400f823e06d40f9800f01b6038c1ac82c700ad012e004804101fe0554074404182a6061201ec15b010a08e2013c0230006008401880a30cba0bdc17d834b06ae009c00380390a86029400881db009e08b4043803c8063000c018806f000e0bd403240318046017c003806500ea008410e865d05fa0da4054823100ed008e01180ae8053001c0014023815a000c049811b0096008c020803080470bd4001800700c5003601480b6800b09b41e240038116008c05080790106003403e824101e207441a3834507020da40018004801b022c04182a70046028403c82c3001a016c311824f07b20eac03940238412008a012c297030e077a011c02501190036044805500f2022c1218101004602c4043800d009902de01080628003000412540b180021262057c001089d02b60008450815700042a540a58002151a051c0010a49028600084a0813f0004203409b8002144a04cc0010a29025e000840a812b000429540938002111a048c0010a51023e000851e811b0004253408b8002128a044c0010859020e00084a8810300042a4407f8002153a03ec001093d01e600084a480ef00042ad40758002149a037c0010a9901b6000853680d7000429a406980021472033c0010a410196000854480c700042244061800214fa02fc0010aad0176000855480b300042a040558002126a029c0010a350146000852c809f00042ac404b8002114a024c0010a79011e00083fe80870004200403f8002100a01dc001081100ce0008414802f197c17e8317002d00c6000844a805b000429783c3094100ae13581210ba5009e00085528033009c00c401f815a01b200cc11f048600b402c4017845e013a009c0a90145000e0db82c30415000600180010b361334003858d0002000c2668469005e068c11e826d00f9001616182728007001400180010026000428884430cae0bbc1a085e10a19004e17a84ec800b0014001801300021402009c1710002110a002c005000600042884005800a000c00084ec800b000c002400d85de0c640474005800214040008443010e0ff4117800d000a004c27c81c1013e12ec10180c501ea02e412984dc802700041178087005e0ff40d08011039a076c0f5835d06ca083425d80f500b9001601780010886021c019822f001a138c05582c90a1a001426e805f002613e40e0809f008e12ec05c8051022618b415d81cb02d6046409f83b6802708bc0d08011039a076c0df400d8002140411780010a0e110c06181f10436069c0ed801109f1001612185d9023a0bba001c007000a000c00082f50b6500160018001092600342de4003800e000c00080050ade000400b847e800b0bd40008013000a15c42458017813a00840934005832608bc17b82fb05fa0c3c1788369002e0014046820d0106018c0e68054802f0004323845c8027000400982fd06d20bec1788017045e006410e820c8033000422e8569026a15ca00bc0010b4a122c09a85ba8007005c0008019000611fa00cc00100620064001806909150066000822f0152003423d8121044e17ac11e82fd00ee0da40c840178002005c00c802b01f2007a015c001045e02a400684730922121408f824303ba0cac113848d0172035423d401f8916169405d85b68033167c23f80bb0b5d005e000800300a211fc008802f0726068c00c81d5014a01ac12840138cb611cc32f85a4800b02f40e7831503d1000e043817c800300ec001801f000e000423e400385ea00ec0028489000a00ec001801f00260aa423e40038076005c00f8013007e001401584890006116a015c031005605e4241402b838e03ec0ba8269091206c4091802a807f00ec00f8001091d00ee00f803b0025005e00f8013002e00ee04381c7009100de043822f043100b62e186288057045c0f3401b814e0a6406c4005803e00060e3812302f6046c002800102b1005e00b801f0076009c0bd848e802f007c003802d003e004c017801b05ea00440d081a3053607540de8635046a08dc0d7803f002e07840b9821f030200ac1658233021d006e00f80130036058c060834d06aa0be4186864d0172010c2f4803708e21224013865c806f007c08580368087115c085845a805b11ac085847c8057125408584748037120c085846c8027006c00f80210026001c0bd858a8037004c094801e8027007c0158021005a0bd400f801b0056008400981c7008604b4311824d01de16541c78123060a028417c811700a6025c0d8404381de05e42c8402d82f61662015c01f0036119c091811b0c46) (ReplayFast.packedGroup 3 0xc4055800704d600b4024862300fe0a7c10340098012028c0008009004a081c027400985ea0004018810b00460084005808f012a19b417f82fb064a0bc430e800902da01ac03d811b0c16026a000c001000a0bd404040018002000a002c0230006008400280470cba0bec1ab829d004e002c019809e800b003c0118003004e002c018802105da0044029804300d2023c07a80130122046c00240118062008c007801f0006008432e82fd06d20bec17880a9004e002c1768011012a00fc0358017006e184c30e817702060104068820f013500460188023001e007c00180210cba0bdc1a5803905f60d5c01382ed0056)) (q (ReplayFast.packedGroup 2 0x46c0028003015601bc000802f034608f40a240018006001c02c8029011e00a400080030a860184115800900d6029c005801d00460034043801a8017150c002804900ca006400a80948013018411580030a86001402480b50012026c00e80cb013a0eea004c0b300ca042c04a40018006001400480670002) (ReplayFast.packedGroup 0 0x105ea008c00280ab0006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11143 : (runProg 5 (evenMask 217) (s11143,get4 s11143 0) p11143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h85 h88 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u10 := (R u74 Z459 74)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2053 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s11143 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z2316 101),(R (R Z6112 u71 71) u80 80),(R u1 Z3 1)⟩,⟨(R u91 Z558 91),(R u121 Z2930 121),(R (R Z6847 u68 68) u128 128),(R u91 Z558 91)⟩,⟨Z1005,Z3380,(R (R Z7025 u70 70) u119 119),Z1005⟩,⟨Z1609,Z3816,(R (R Z7440 u80 80) u116 116),Z1609⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z2429 u103 103) u112 112),(R Z6562 u119 119),(R u1 Z36 1)⟩,⟨Z679,(R u121 (R u91 Z3038 91) 121),(R (R Z6895 u70 70) u71 71),Z679⟩,⟨Z1115,Z3517,(R (R Z7076 u71 71) u80 80),Z1115⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7553 u116 116),(R (R Z1760 u100 100) u102 102)⟩⟩,⟨⟨(R u65 Z130 65),Z2553,(R (R (R Z6728 u68 68) u70 70) u118 118),(R u65 Z130 65)⟩,⟨Z729,Z3166,(R (R Z6936 u70 70) u80 80),Z729⟩,⟨(R u91 Z1380 91),Z3633,(R (R Z7133 u71 71) u116 116),(R u91 Z1380 91)⟩,⟨(R u37 Z1971 37),(R (R Z5324 u84 84) u86 86),(R (R (R Z7852 u118 118) u119 119) u128 128),(R u37 Z1971 37)⟩⟩,⟨⟨(R Z326 u5 5),Z2656,(R (R Z6783 u68 68) u80 80),(R Z326 u5 5)⟩,⟨Z883,Z3280,(R (R Z6989 u70 70) u118 118),Z883⟩,⟨Z1447,Z3732,(R (R Z7303 u80 80) u116 116),Z1447⟩,⟨(R Z2219 u108 108),(R (R Z5954 u68 68) u70 70),(R Z2219 u108 108),(R Z2219 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z2329,(R Z6133 u71 71),(R u1 Z10 1)⟩,⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R u121 Z2938 121),(R (R Z6871 u68 68) u118 118),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z3386,(R (R Z7030 u70 70) u128 128),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3824,(R (R Z7449 u80 80) u116 116),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u1 Z42 1),(R u44 Z2441 44),(R (R Z6704 u118 118) u119 119),(R u1 Z42 1)⟩,⟨Z686,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z6900 u70 70) u71 71) u128 128),Z686⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3564,(R (R (R Z7081 u71 71) u80 80) u128 128),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z1788 u36 36),(R (R Z4572 u36 36) u100 100),(R (R Z7562 u116 116) u119 119),(R Z1788 u36 36)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z2559,(R (R Z6738 u68 68) u71 71),(R (R Z164 u8 8) u36 36)⟩,⟨Z766,Z3178,(R (R (R Z6942 u70 70) u80 80) u116 116),Z766⟩,⟨(R u91 Z1385 91),Z3641,(R (R Z7159 u71 71) u116 116),(R u91 Z1385 91)⟩,⟨(R u121 Z2093 121),(R (R (R (R Z5544 u36 36) u87 87) u100 100) u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u74 Z506 74),Z2700,(R (R (R Z6791 u68 68) u80 80) u119 119),(R u74 Z506 74)⟩,⟨Z904,Z3326,(R (R Z6997 u70 70) u116 116),Z904⟩,⟨(R Z1494 u85 85),Z3746,(R Z7318 u119 119),(R Z1494 u85 85)⟩,⟨(R u44 Z2242 44),(R (R Z6016 u68 68) u116 116),(R u44 Z2242 44),(R u44 Z2242 44)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z2355 u38 38),(R (R Z6157 u71 71) u118 118),(R u65 Z19 65)⟩,⟨(R Z643 u5 5),(R u121 Z2945 121),(R (R (R Z6879 u68 68) u116 116) u119 119),(R Z643 u5 5)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z3443,(R (R (R Z7034 u70 70) u118 118) u119 119),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3861,(R (R Z7458 u80 80) u118 118),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u65 Z71 65),Z2451,(R (R (R Z6716 u68 68) u70 70) u80 80),(R u65 Z71 65)⟩,⟨(R u74 Z704 74),(R u121 Z3132 121),(R Z6922 u70 70),(R u74 Z704 74)⟩,⟨(R Z1330 u10 10),Z3589,(R (R Z7091 u71 71) u116 116),(R Z1330 u10 10)⟩,⟨(R u37 Z1879 37),(R (R Z4588 u36 36) u100 100),(R Z7740 u128 128),(R u37 Z1879 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z2588 u116 116) u118 118),(R (R (R Z6746 u68 68) u71 71) u119 119),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z798 u8 8),Z3219,(R Z6949 u70 70),(R Z798 u8 8)⟩,⟨(R u91 Z1392 91),Z3647,(R (R Z7164 u71 71) u118 118),(R u91 Z1392 91)⟩,⟨(R u44 Z2128 44),(R (R (R Z5771 u36 36) u100 100) u112 112),(R u44 Z2128 44),(R u44 Z2128 44)⟩⟩,⟨⟨(R u27 Z524 27),(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R Z6803 u68 68) u118 118),(R u27 Z524 27)⟩,⟨(R (R Z931 u84 84) u86 86),Z3353,(R Z7003 u70 70),(R (R Z931 u84 84) u86 86)⟩,⟨Z1524,Z3754,(R Z7386 u119 119),Z1524⟩,⟨(R u37 Z2278 37),(R Z6062 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2380 u102 102),(R Z6387 u116 116),(R u65 Z26 65)⟩,⟨Z670,(R u121 Z2976 121),(R (R (R Z6886 u70 70) u71 71) u80 80),Z670⟩,⟨(R u21 Z1104 21),Z3489,(R (R Z7065 u71 71) u118 118),(R u21 Z1104 21)⟩,⟨(R (R Z1733 u36 36) u38 38),Z3881,(R (R (R Z7483 u80 80) u116 116) u118 118),(R (R Z1733 u36 36) u38 38)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z2529 121),(R (R Z6722 u68 68) u70 70),(R u1 Z92 1)⟩,⟨Z724,(R u121 Z3144 121),(R (R Z6929 u70 70) u118 118),Z724⟩,⟨(R u27 Z1371 27),Z3614,(R (R Z7124 u71 71) u116 116),(R u27 Z1371 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R Z5014 u36 36) u100 100) u112 112),(R (R Z7795 u118 118) u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z2641 u116 116) u119 119),(R (R Z6775 u68 68) u116 116),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 (R u1 Z836 1) 21),Z3270,(R (R Z6955 u70 70) u116 116),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1399 27),Z3663,(R (R (R Z7171 u71 71) u118 118) u128 128),(R u27 Z1399 27)⟩,⟨(R u74 Z2163 74),(R (R Z5786 u36 36) u100 100),(R u74 Z2163 74),(R u74 Z2163 74)⟩⟩,⟨⟨(R u91 Z548 91),(R Z2778 u38 38),(R (R Z6836 u68 68) u118 118),(R u91 Z548 91)⟩,⟨(R u27 Z941 27),Z3373,(R (R Z7007 u70 70) u119 119),(R u27 Z941 27)⟩,⟨(R u27 Z1564 27),Z3799,(R Z7405 u80 80),(R u27 Z1564 27)⟩,⟨(R u37 Z2291 37),(R (R Z6092 u70 70) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z2317 101),(R Z6129 u71 71),(R u1 Z5 1)⟩,⟨Z565,(R u121 Z2931 121),(R (R Z6853 u68 68) u118 118),Z565⟩,⟨Z1009,Z3382,(R (R Z7027 u70 70) u116 116),Z1009⟩,⟨Z1618,Z3817,(R (R Z7441 u80 80) u118 118),Z1618⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z2432 u103 103) u112 112),(R (R Z6690 u116 116) u118 118),(R u1 Z38 1)⟩,⟨Z680,(R u121 (R u91 Z3040 91) 121),(R (R (R Z6897 u70 70) u71 71) u116 116),Z680⟩,⟨(R u21 Z1164 21),Z3519,(R (R (R Z7078 u71 71) u80 80) u116 116),(R u21 Z1164 21)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z4556 u36 36) u100 100),(R Z7554 u118 118),(R (R Z1761 u100 100) u102 102)⟩⟩,⟨⟨(R (R Z139 u68 68) u71 71),Z2554,(R (R (R Z6729 u68 68) u70 70) u119 119),(R (R Z139 u68 68) u71 71)⟩,⟨Z733,Z3172,(R (R Z6937 u70 70) u80 80),Z733⟩,⟨(R u91 Z1382 91),Z3635,(R (R Z7134 u71 71) u118 118),(R u91 Z1382 91)⟩,⟨(R u37 Z1972 37),(R (R (R Z5376 u36 36) u84 84) u100 100),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z406,Z2662,(R (R Z6787 u68 68) u80 80),Z406⟩,⟨Z887,Z3283,(R (R Z6990 u70 70) u119 119),Z887⟩,⟨(R u21 Z1455 21),Z3742,(R (R Z7304 u80 80) u118 118),(R u21 Z1455 21)⟩,⟨(R Z2220 u108 108),(R (R Z5956 u68 68) u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z2350 u38 38),(R Z6136 u71 71),(R u1 Z15 1)⟩,⟨(R Z639 u5 5),(R u121 Z2939 121),(R (R Z6872 u68 68) u119 119),(R Z639 u5 5)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z3388,(R (R (R Z7031 u70 70) u116 116) u118 118),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3835,(R (R Z7450 u80 80) u118 118),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u1 Z45 1),(R u44 Z2442 44),(R (R Z6710 u119 119) u128 128),(R u1 Z45 1)⟩,⟨Z687,(R (R Z3100 u116 116) u128 128),(R (R Z6917 u70 70) u80 80),Z687⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3572,(R Z7085 u71 71),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z4578 u36 36) u100 100),(R Z7694 u118 118),(R (R Z1812 u100 100) u103 103)⟩⟩,⟨⟨(R Z165 u36 36),Z2560,(R (R Z6742 u68 68) u71 71),(R Z165 u36 36)⟩,⟨(R (R Z772 u71 71) u80 80),(R (R Z3205 u118 118) u128 128),(R (R (R Z6943 u70 70) u80 80) u118 118),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1387 91),Z3642,(R (R Z7160 u71 71) u118 118),(R u91 Z1387 91)⟩,⟨Z2112,(R (R Z5735 u96 96) u112 112),Z2112,Z2112⟩⟩,⟨⟨(R u74 Z507 74),(R u37 Z2703 37),(R Z6796 u68 68),(R u74 Z507 74)⟩,⟨Z906,Z3341,(R (R Z6998 u70 70) u118 118),Z906⟩,⟨(R Z1495 u85 85),Z3747,(R Z7350 u118 118),(R Z1495 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6022 u68 68) u119 119),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2376 u102 102) u112 112),(R (R Z6159 u71 71) u118 118),(R u65 Z22 65)⟩,⟨Z665,(R u121 Z2973 121),(R (R (R Z6881 u68 68) u118 118) u119 119),Z665⟩,⟨(R u21 Z1101 21),Z3446,(R Z7058 u71 71),(R u21 Z1101 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3866,(R (R Z7475 u80 80) u116 116),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u1 Z89 1),(R u44 Z2454 44),(R (R Z6717 u68 68) u70 70),(R u1 Z89 1)⟩,⟨Z707,(R u121 Z3136 121),(R Z6923 u70 70),Z707⟩,⟨(R Z1331 u10 10),Z3602,(R (R Z7092 u71 71) u118 118),(R Z1331 u10 10)⟩,⟨(R u37 Z1880 37),(R Z4652 u112 112),(R (R Z7766 u118 118) u119 119),(R u37 Z1880 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z2589 u116 116) u118 118),(R (R (R Z6747 u68 68) u71 71) u128 128),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z799 u8 8),(R (R Z3259 u119 119) u128 128),(R Z6950 u70 70),(R Z799 u8 8)⟩,⟨(R u91 Z1393 91),Z3649,(R (R (R Z7167 u71 71) u116 116) u118 118),(R u91 Z1393 91)⟩,⟨(R u44 Z2129 44),(R (R Z5774 u36 36) u100 100),(R u44 Z2129 44),(R u44 Z2129 44)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z2774 u38 38) u56 56),(R (R Z6804 u68 68) u119 119),(R u91 Z541 91)⟩,⟨(R Z933 u84 84),Z3357,(R Z7004 u70 70),(R Z933 u84 84)⟩,⟨Z1525,Z3756,(R (R Z7393 u116 116) u119 119),Z1525⟩,⟨(R u37 Z2281 37),(R Z6084 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2404,(R Z6390 u118 118),(R u65 Z31 65)⟩,⟨Z671,(R u121 Z2980 121),(R (R Z6887 u70 70) u71 71),Z671⟩,⟨(R u21 Z1105 21),Z3495,(R (R Z7068 u71 71) u80 80),(R u21 Z1105 21)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z4084 u36 36) u100 100),(R (R (R Z7486 u80 80) u118 118) u119 119),(R (R Z1734 u36 36) u38 38)⟩⟩,⟨⟨(R u1 Z99 1),(R u121 Z2532 121),(R (R Z6725 u68 68) u70 70),(R u1 Z99 1)⟩,⟨Z725,(R u121 Z3149 121),(R (R Z6930 u70 70) u119 119),Z725⟩,⟨(R u27 Z1377 27),Z3615,(R (R Z7125 u71 71) u118 118),(R u27 Z1377 27)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z5066 u112 112),(R (R Z7838 u116 116) u119 119),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z2642 u116 116) u119 119),(R (R Z6776 u68 68) u118 118),(R (R Z322 u5 5) u8 8)⟩,⟨(R u1 Z840 1),Z3271,(R (R Z6956 u70 70) u118 118),(R u1 Z840 1)⟩,⟨(R u27 Z1400 27),Z3665,(R (R (R Z7172 u71 71) u119 119) u128 128),(R u27 Z1400 27)⟩,⟨Z2170,(R Z5850 u112 112),Z2170,Z2170⟩⟩,⟨⟨(R u91 Z550 91),(R Z2829 u56 56),(R (R Z6837 u68 68) u119 119),(R u91 Z550 91)⟩,⟨(R u91 Z977 91),Z3375,(R (R Z7008 u70 70) u128 128),(R u91 Z977 91)⟩,⟨(R u27 Z1570 27),Z3810,(R Z7406 u80 80),(R u27 Z1570 27)⟩,⟨(R u101 Z2304 101),(R (R Z6094 u70 70) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u101 Z2320 101),(R Z6130 u71 71),(R u1 Z6 1)⟩,⟨Z570,(R u121 Z2933 121),(R (R Z6854 u68 68) u119 119),Z570⟩,⟨(R Z1011 u24 24),Z3384,(R (R Z7028 u70 70) u118 118),(R Z1011 u24 24)⟩,⟨(R Z1628 u24 24),Z3820,(R Z7447 u80 80),(R Z1628 u24 24)⟩⟩,⟨⟨(R u1 Z39 1),(R Z2434 u103 103),(R (R Z6694 u116 116) u119 119),(R u1 Z39 1)⟩,⟨Z681,(R u121 (R u91 Z3041 91) 121),(R (R (R Z6898 u70 70) u71 71) u118 118),Z681⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3524,(R (R (R Z7079 u71 71) u80 80) u118 118),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z1763 u102 102),(R (R Z4560 u36 36) u100 100),(R Z7555 u119 119),(R Z1763 u102 102)⟩⟩,⟨⟨(R Z162 u8 8),Z2555,(R (R (R Z6730 u68 68) u70 70) u128 128),(R Z162 u8 8)⟩,⟨Z738,Z3173,(R (R Z6940 u70 70) u80 80),Z738⟩,⟨(R u91 Z1383 91),Z3637,(R (R Z7135 u71 71) u119 119),(R u91 Z1383 91)⟩,⟨(R u37 Z1973 37),(R (R (R Z5377 u36 36) u84 84) u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z2670 u36 36) u56 56),(R (R (R Z6789 u68 68) u80 80) u116 116),(R u74 (R u65 Z437 65) 74)⟩,⟨Z896,Z3317,(R Z6995 u70 70),Z896⟩,⟨Z1470,Z3743,(R (R Z7305 u80 80) u119 119),Z1470⟩,⟨(R u44 Z2229 44),(R Z5990 u68 68),(R u44 Z2229 44),(R u44 Z2229 44)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z2351 u38 38),(R (R Z6153 u71 71) u116 116),(R u1 Z16 1)⟩,⟨(R Z640 u5 5),(R u121 Z2942 121),(R (R Z6876 u68 68) u119 119),(R Z640 u5 5)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z3390,(R (R (R Z7032 u70 70) u116 116) u119 119),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3837,(R (R Z7451 u80 80) u119 119),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u44 Z2447 44),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u74 (R u65 Z69 65) 74)⟩,⟨Z691,(R (R Z3101 u108 108) u128 128),(R Z6918 u70 70),Z691⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3574,(R Z7086 u71 71),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z4580 u36 36) u100 100),(R Z7720 u118 118),(R (R Z1813 u100 100) u103 103)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z2577,(R (R (R Z6744 u68 68) u71 71) u116 116),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z774 u71 71) u80 80),(R Z3209 u118 118),(R (R (R Z6944 u70 70) u80 80) u119 119),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1388 91),Z3644,(R (R Z7161 u71 71) u119 119),(R u91 Z1388 91)⟩,⟨Z2117,(R (R Z5736 u96 96) u112 112),Z2117,Z2117⟩⟩,⟨⟨(R u74 Z509 74),(R u37 (R u21 Z2710 21) 37),(R Z6797 u68 68),(R u74 Z509 74)⟩,⟨Z908,Z3351,(R (R Z6999 u70 70) u119 119),Z908⟩,⟨Z1510,Z3749,Z7357,Z1510⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z6044 u70 70) u80 80),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2377 u102 102) u112 112),(R (R Z6165 u71 71) u128 128),(R u65 Z23 65)⟩,⟨Z666,(R u121 Z2974 121),(R (R (R Z6882 u68 68) u118 118) u128 128),Z666⟩,⟨(R u21 Z1102 21),Z3470,(R Z7059 u71 71),(R u21 Z1102 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3868,(R (R Z7476 u80 80) u118 118),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z2516 121),(R (R Z6720 u68 68) u70 70),(R u1 Z90 1)⟩,⟨(R u74 Z716 74),(R u121 Z3137 121),(R Z6927 u70 70),(R u74 Z716 74)⟩,⟨(R u74 Z1350 74),Z3603,(R Z7118 u71 71),(R u74 Z1350 74)⟩,⟨(R u37 Z1882 37),(R Z4656 u112 112),(R (R Z7767 u118 118) u128 128),(R u37 Z1882 37)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z2591 u116 116),(R (R Z6764 u68 68) u80 80),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z803 u8 8),Z3265,(R Z6953 u70 70),(R Z803 u8 8)⟩,⟨(R u27 Z1395 27),Z3651,(R (R (R Z7169 u71 71) u116 116) u128 128),(R u27 Z1395 27)⟩,⟨(R u74 Z2152 74),(R (R Z5776 u36 36) u100 100),(R u74 Z2152 74),(R u74 Z2152 74)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z2776 u38 38) u56 56),(R (R Z6805 u68 68) u128 128),(R u91 Z544 91)⟩,⟨(R Z934 u86 86),Z3359,(R (R Z7005 u70 70) u116 116),(R Z934 u86 86)⟩,⟨Z1533,Z3757,(R Z7401 u80 80),Z1533⟩,⟨(R u37 Z2284 37),(R (R Z6086 u70 70) u116 116),(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2406,(R Z6394 u119 119),(R u65 Z33 65)⟩,⟨Z673,(R u57 (R u27 Z3015 27) 57),(R (R Z6890 u70 70) u71 71),Z673⟩,⟨Z1113,Z3508,(R (R Z7071 u71 71) u80 80),Z1113⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z4288 u84 84) u112 112),(R Z7527 u116 116),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R u1 Z101 1),Z2541,(R (R Z6726 u68 68) u70 70),(R u1 Z101 1)⟩,⟨Z726,(R u121 Z3150 121),(R (R Z6932 u70 70) u80 80),Z726⟩,⟨(R u91 Z1378 91),Z3616,(R Z7131 u71 71),(R u91 Z1378 91)⟩,⟨(R u37 Z1969 37),(R (R (R Z5316 u84 84) u86 86) u96 96),(R (R Z7840 u118 118) u119 119),(R u37 Z1969 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z2649,(R (R Z6777 u68 68) u119 119),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3274,(R (R Z6957 u70 70) u119 119),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1402 27),Z3726,(R Z7293 u80 80),(R u27 Z1402 27)⟩,⟨(R u44 Z2175 44),(R Z5851 u112 112),(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩,⟨⟨(R u91 Z554 91),(R Z2830 u56 56),(R (R Z6845 u68 68) u118 118),(R u91 Z554 91)⟩,⟨Z992,Z3376,(R (R Z7023 u70 70) u116 116),Z992⟩,⟨(R u91 Z1591 91),Z3811,(R (R Z7407 u80 80) u116 116),(R u91 Z1591 91)⟩,⟨(R u101 Z2311 101),(R (R Z6096 u70 70) u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 Z2322 101),(R Z6131 u71 71),(R u1 Z9 1)⟩,⟨(R u44 Z583 44),(R u121 Z2934 121),(R (R Z6870 u68 68) u116 116),(R u44 Z583 44)⟩,⟨(R Z1014 u24 24),Z3385,(R (R Z7029 u70 70) u119 119),(R Z1014 u24 24)⟩,⟨(R Z1631 u24 24),Z3823,(R Z7448 u80 80),(R Z1631 u24 24)⟩⟩,⟨⟨(R u1 Z41 1),Z2439,(R (R Z6702 u118 118) u119 119),(R u1 Z41 1)⟩,⟨Z685,(R u44 Z3069 44),(R (R (R Z6899 u70 70) u71 71) u119 119),Z685⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3563,(R (R (R Z7080 u71 71) u80 80) u119 119),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z1787 u36 36),(R (R (R Z4564 u36 36) u100 100) u112 112),(R (R Z7561 u116 116) u118 118),(R Z1787 u36 36)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z2557,(R (R (R Z6733 u68 68) u71 71) u80 80),(R (R Z163 u8 8) u36 36)⟩,⟨Z739,Z3175,(R (R Z6941 u70 70) u80 80),Z739⟩,⟨(R u91 Z1384 91),Z3639,(R (R Z7142 u71 71) u118 118),(R u91 Z1384 91)⟩,⟨(R u37 Z1974 37),(R (R (R Z5379 u36 36) u84 84) u100 100),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z2673 u36 36) u56 56),(R (R (R Z6790 u68 68) u80 80) u118 118),(R u74 (R u65 Z441 65) 74)⟩,⟨Z898,Z3322,(R Z6996 u70 70),Z898⟩,⟨Z1483,Z3745,(R Z7317 u118 118),Z1483⟩,⟨(R u44 Z2235 44),(R (R Z6014 u68 68) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2353 u38 38),(R (R Z6155 u71 71) u116 116),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z642 u5 5),(R u121 Z2943 121),(R (R (R Z6878 u68 68) u116 116) u118 118),(R Z642 u5 5)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3441,(R (R (R Z7033 u70 70) u116 116) u128 128),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3854,(R (R Z7452 u80 80) u128 128),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u44 Z2448 44),(R (R Z6715 u68 68) u70 70),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z703 74),(R u57 Z3112 57),(R Z6921 u70 70),(R u74 Z703 74)⟩,⟨Z1307,Z3575,(R Z7089 u71 71),Z1307⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z4584 u36 36) u100 100),(R Z7739 u119 119),(R (R Z1814 u100 100) u103 103)⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z2587,(R (R (R Z6745 u68 68) u71 71) u118 118),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z775 u71 71) u80 80),Z3211,(R (R (R Z6945 u70 70) u80 80) u128 128),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1390 91),Z3645,(R (R Z7162 u71 71) u128 128),(R u91 Z1390 91)⟩,⟨(R u44 Z2118 44),(R (R Z5737 u96 96) u112 112),(R u44 Z2118 44),(R u44 Z2118 44)⟩⟩,⟨⟨(R u74 Z510 74),(R u37 (R u21 Z2716 21) 37),(R (R Z6802 u68 68) u116 116),(R u74 Z510 74)⟩,⟨(R (R Z930 u84 84) u86 86),Z3352,(R (R Z7000 u70 70) u128 128),(R (R Z930 u84 84) u86 86)⟩,⟨Z1521,Z3752,(R Z7360 u119 119),Z1521⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6046 u70 70),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z2379 u102 102) u112 112),(R Z6385 u116 116),(R u65 Z24 65)⟩,⟨Z669,(R u121 Z2975 121),(R (R Z6885 u70 70) u71 71),Z669⟩,⟨(R u21 Z1103 21),Z3472,(R (R Z7064 u71 71) u116 116),(R u21 Z1103 21)⟩,⟨Z1712,Z3875,(R (R Z7480 u80 80) u118 118),Z1712⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z2519 121),(R (R Z6721 u68 68) u70 70),(R u1 Z91 1)⟩,⟨(R (R Z721 u70 70) u80 80),(R u121 Z3138 121),(R (R Z6928 u70 70) u116 116),(R (R Z721 u70 70) u80 80)⟩,⟨(R u27 Z1364 27),Z3613,(R Z7119 u71 71),(R u27 Z1364 27)⟩,⟨(R u37 Z1885 37),(R Z4964 u86 86),(R Z7785 u119 119),(R u37 Z1885 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z2600,(R Z6765 u68 68),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u1 Z833 1),Z3268,(R Z6954 u70 70),(R u1 Z833 1)⟩,⟨(R u27 Z1396 27),Z3661,(R (R (R Z7170 u71 71) u118 118) u119 119),(R u27 Z1396 27)⟩,⟨(R u74 Z2161 74),(R (R Z5780 u36 36) u100 100),(R u74 Z2161 74),(R u74 Z2161 74)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z2777 u38 38) u56 56),(R (R Z6835 u68 68) u116 116),(R u91 Z546 91)⟩,⟨(R (R Z935 u84 84) u86 86),Z3372,(R (R Z7006 u70 70) u118 118),(R (R Z935 u84 84) u86 86)⟩,⟨(R u27 Z1559 27),Z3794,(R Z7402 u80 80),(R u27 Z1559 27)⟩,⟨(R u37 Z2285 37),(R (R Z6090 u70 70) u118 118),(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2420,(R Z6554 u116 116),(R u65 Z34 65)⟩,⟨Z675,(R u121 (R u91 Z3029 91) 121),(R (R Z6891 u70 70) u71 71),Z675⟩,⟨Z1114,Z3510,(R (R Z7072 u71 71) u80 80),Z1114⟩,⟨(R Z1737 u38 38),(R Z4444 u112 112),(R Z7529 u119 119),(R Z1737 u38 38)⟩⟩,⟨⟨(R u65 Z129 65),Z2548,(R (R (R Z6727 u68 68) u70 70) u116 116),(R u65 Z129 65)⟩,⟨Z728,Z3158,(R (R Z6935 u70 70) u80 80),Z728⟩,⟨(R u91 Z1379 91),Z3632,(R Z7132 u71 71),(R u91 Z1379 91)⟩,⟨(R u37 Z1970 37),(R (R (R Z5320 u84 84) u86 86) u112 112),(R (R (R Z7850 u116 116) u118 118) u128 128),(R u37 Z1970 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z2651,(R (R Z6779 u68 68) u80 80),(R (R Z324 u5 5) u8 8)⟩,⟨(R u65 Z866 65),Z3277,(R Z6982 u70 70),(R u65 Z866 65)⟩,⟨(R u91 Z1424 91),Z3727,(R Z7297 u80 80),(R u91 Z1424 91)⟩,⟨Z2207,(R Z5852 u112 112),Z2207,Z2207⟩⟩,⟨⟨(R u91 Z555 91),(R u57 Z2929 57),(R (R Z6846 u68 68) u119 119),(R u91 Z555 91)⟩,⟨Z1003,Z3378,(R (R Z7024 u70 70) u118 118),Z1003⟩,⟨(R u91 Z1592 91),Z3813,(R (R Z7408 u80 80) u118 118),(R u91 Z1592 91)⟩,⟨(R u101 Z2313 101),(R (R Z6111 u71 71) u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11143 ok11143)
