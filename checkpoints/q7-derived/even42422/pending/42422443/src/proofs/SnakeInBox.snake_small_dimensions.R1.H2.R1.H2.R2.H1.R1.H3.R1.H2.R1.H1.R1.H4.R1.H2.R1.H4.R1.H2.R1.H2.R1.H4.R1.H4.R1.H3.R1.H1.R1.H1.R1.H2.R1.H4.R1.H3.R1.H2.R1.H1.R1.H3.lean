import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s17745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1466460) (lf 57349) (lf 57349)) (lf 97318524526761) (lf 893035) (lf 3187075)) (node (node (lf 918828891447050372) (lf 9396289548) (lf 918828891447050372) (lf 918828891447050372)) (lf 1548349) (lf 2007251) (lf 1080971125033140276)) (node (node (lf 8043618171440365453450) (lf 11811913776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 5436416071) (lf 70927023726687) (lf 131952938975276)) (node (lf 101166882300070) (lf 2040009) (lf 3309873) (lf 9371846803936382615596))) (node (node (node (lf 1089541) (lf 12013256784) (lf 1089541) (lf 1089541)) (lf 483379) (lf 8855504637150434525356) (lf 15302418532)) (node (node (lf 10403094675) (lf 108861181181966) (lf 10403094675) (lf 10403094675)) (lf 139100906021037) (lf 7852433461) (lf 1080973874818842696)) (node (node (lf 10537361557) (lf 130854501072956) (lf 10537361557) (lf 10537361557)) (lf 1679499) (lf 3195139) (lf 126459138850916)) (node (lf 499757) (lf 12913288357382577635406) (lf 3375425) (lf 8855464086054305038408))) (node (node (node (lf 10134560903) (lf 792708307516522504) (lf 10134560903) (lf 10134560903)) (lf 1515687) (lf 9372022478413690945710) (lf 1026927927893983260)) (node (node (lf 5838725143) (lf 9932865556) (lf 5838725143) (lf 5838725143)) (lf 17114341567) (lf 2023639) (lf 1117019164512288870)) (node (node (lf 12819095707) (lf 1048668) (lf 12819095707) (lf 12819095707)) (lf 7449862223) (lf 3293453) (lf 7379472334386467536924)) (node (lf 130304007577741) (lf 15839568098) (lf 3260753) (lf 891811141637423112))) (node (node (node (lf 110512261243017) (lf 74773099577352) (lf 110512261243017) (lf 110512261243017)) (lf 12953526441) (lf 70926084186161) (lf 864785690951942188)) (node (node (lf 12416393353) (lf 108861986488346) (lf 12416393353) (lf 12416393353)) (lf 1597507) (lf 2072701) (lf 92369580261406)) (node (node (lf 1315106069726691332) (lf 8590688336) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 134154714497172) (lf 3326235) (lf 8412616109902717845544)) (node (lf 105015240155279) (lf 7584145449) (lf 3514795) (lf 12013748250)))) (node (node (node (node (lf 548871) (lf 15838576691) (lf 548871) (lf 548871)) (lf 132504104607919) (lf 1941613) (lf 3383707)) (node (node (lf 1215997190170861574) (lf 76971988615180) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 68723570860077) (lf 2056419) (lf 878307492936286266)) (node (node (lf 33537051025429) (lf 11812208688) (lf 33537051025429) (lf 33537051025429)) (lf 13490512009) (lf 140204243271870) (lf 125356405981236)) (node (lf 101166882300040) (lf 1794139) (lf 3522869) (lf 9371846808334429126708))) (node (node (node (lf 1409392645) (lf 76974940848136) (lf 1409392645) (lf 1409392645)) (lf 1466531) (lf 69826438291503) (lf 16107724912)) (node (node (lf 29139004497941) (lf 129751902421006) (lf 29139004497941) (lf 29139004497941)) (lf 139100905971869) (lf 16712114357) (lf 1144024269602144328)) (node (node (lf 103914386186381) (lf 13288325190) (lf 103914386186381) (lf 103914386186381)) (lf 1794243) (lf 3326211) (lf 136355548954736)) (node (lf 7315365933) (lf 7181475939) (lf 3211591) (lf 9298239987019668127816))) (node (node (node (lf 11208351879) (lf 9127460872) (lf 11208351879) (lf 11208351879)) (lf 1564839) (lf 62129856946257) (lf 878296496611885096)) (node (node (lf 7895918115861830975622) (lf 9933160468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819226783) (lf 8389615723) (lf 1135039060579942512)) (node (node (lf 1302685) (lf 130857722298476) (lf 1302685) (lf 1302685)) (lf 13893165199) (lf 3244303) (lf 9150620974244193681436)) (node (lf 129754989961356) (lf 1892455) (lf 3490133) (lf 806241099718197260))) (node (node (node (lf 900812294652502150) (lf 84671790792716) (lf 900812294652502150) (lf 900812294652502150)) (lf 9150449853405299277976) (lf 7583965233) (lf 1026915279751897132)) (node (node (lf 32437673631771) (lf 129752707727386) (lf 32437673631771) (lf 32437673631771)) (lf 1630403) (lf 70926889492541) (lf 109962437656616)) (node (node (lf 11745435815) (lf 130850474541136) (lf 11745435815) (lf 11745435815)) (lf 14430036119) (lf 3227941) (lf 8855392010868080934952)) (node (lf 131404458745999) (lf 8121098341) (lf 3309933) (lf 16577331248)))) (node (node (node (node (lf 1204357) (lf 15973376110) (lf 1204357) (lf 1204357)) (lf 132504104607913) (lf 13429788191944845590572) (lf 13087604776)) (node (node (lf 9961593105864873598982) (lf 76974404534284) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 68723839311925) (lf 1859763) (lf 1035935129564659776)) (node (node (lf 51131384569883) (lf 1071953475720052784) (lf 51131384569883) (lf 51131384569883)) (lf 745539) (lf 70927023808625) (lf 125357211287616)) (node (lf 163831125229612) (lf 6376087579) (lf 3359035) (lf 9150666030031676768320))) (node (node (node (lf 10000343173) (lf 81372987424776) (lf 10000343173) (lf 10000343173)) (lf 103916265447573) (lf 110621361578709332299202606) (lf 900827138058944536)) (node (node (lf 6641530511650192507012) (lf 891790797853736974) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9298023808193998979228) (lf 16443547861) (lf 1080981571400237142)) (node (node (lf 103914386137229) (lf 753744) (lf 103914386137229) (lf 103914386137229)) (lf 15906480269) (lf 3178761) (lf 139654620758136)) (node (lf 7315267629) (lf 8634112179769926238370) (lf 3162443) (lf 9298276037806919712880))) (node (node (node (lf 22541666164743) (lf 130851011411976) (lf 22541666164743) (lf 22541666164743)) (lf 3825639465) (lf 7584210993) (lf 954870334661230632)) (node (node (lf 1261038683667218452) (lf 81370169344020) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 70922862567473) (lf 16980599019) (lf 1144052856904466556)) (node (node (lf 105563720745112) (lf 108857960038470) (lf 105563720745112) (lf 105563720745112)) (lf 1513271052884099144) (lf 3375385) (lf 8486276985408123666472)) (node (lf 7449485359) (lf 1108016365720846534) (lf 3277149) (lf 98415686582284))) (node (node (node (lf 1269899) (lf 8781442889593360089100) (lf 1269899) (lf 1269899)) (lf 8254873627) (lf 132507124990128) (lf 1116999921515298860)) (node (node (lf 10404369013426501156891) (lf 891797394923503642) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 56630687899719) (lf 139105067180221) (lf 136350717116456)) (node (lf 1384489) (lf 2040023) (lf 3195179) (lf 6862999537914772619308)) (node (lf 1450033) (lf 8120999977) (lf 3260783) (lf 16577429564)))) (node (node (node (node (lf 1597575) (lf 108859637760070) (lf 1597575) (lf 1597575)) (lf 1080969475564880044) (lf 139104396091565) (lf 12482797626)) (node (node (lf 927837191354310794) (lf 96766553096206) (lf 927837191354310794) (lf 927837191354310794)) (lf 95509714830349899919622172) (lf 8389566565) (lf 1144021520621748288)) (node (node (lf 51131384569869) (lf 12617121852) (lf 51131384569869) (lf 51131384569869)) (lf 1695949) (lf 70926889590849) (lf 139650862661696)) (node (lf 401453) (lf 68725718556701) (lf 3195197) (lf 9372062987713613070400))) (node (node (node (lf 2617319431) (lf 96766150443016) (lf 2617319431) (lf 2617319431)) (lf 1098981675319574676) (lf 9372026984762366017710) (lf 878294296783290396)) (node (node (lf 7822230220957683957892) (lf 792714904452071444) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228341791) (lf 974935) (lf 1117018065000661092)) (node (node (lf 52228882915343) (lf 1048656) (lf 52228882915343) (lf 52228882915343)) (lf 5436465167) (lf 3178765) (lf 8486258964412544385052)) (node (lf 7315365933) (lf 958565) (lf 3342667) (lf 806221308240166920))) (node (node (node (lf 79791760605869319544422404) (lf 891787499318853640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3825541145) (lf 8657969261) (lf 1116999921246863400)) (node (node (lf 1253527) (lf 96767358402586) (lf 1253527) (lf 1253527)) (lf 12953575601) (lf 17114816731) (lf 125354795368476)) (node (node (lf 6778363945) (lf 1071965570348073030) (lf 6778363945) (lf 6778363945)) (lf 14698569875) (lf 3195163) (lf 9150368779262130241576)) (node (lf 7449468943) (lf 8121016421) (lf 3211615) (lf 9530433550))) (node (node (node (lf 147337511141389) (lf 9395994636) (lf 147337511141389) (lf 147337511141389)) (lf 855787295844221082) (lf 16175169712) (lf 1144009971319988270)) (node (node (lf 120409073885339) (lf 1071941381092147226) (lf 120409073885339) (lf 120409073885339)) (lf 7896134315035445444742) (lf 139105000128700) (lf 102266124582956)) (node (lf 3288670217) (lf 2040021) (lf 3326251) (lf 9297996777246626889772)) (node (lf 91882494649641645491191848) (lf 7583899689) (lf 3391859) (lf 655411))))) (node (node (node (node (node (lf 155653) (lf 2023516) (lf 155653) (lf 155653)) (lf 132503030849709) (lf 909419) (lf 3219847)) (node (node (lf 918828892453707914) (lf 891789697402585100) (lf 918828892453707914) (lf 918828892453707914)) (lf 35738222026805) (lf 2007219) (lf 1116999922052169780)) (node (node (lf 8043618172539877081226) (lf 11811930160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 44535120453641) (lf 140204511772910) (lf 139649520484396)) (node (lf 96768366002312) (lf 1646745) (lf 3375413) (lf 9298276000423524368428))) (node (node (node (lf 872488965) (lf 129754385449040) (lf 872488965) (lf 872488965)) (lf 417811) (lf 9298240007368015970476) (lf 15436636262)) (node (node (lf 10403111059) (lf 9530114062) (lf 10403111059) (lf 10403111059)) (lf 106115557073053) (lf 16980582645) (lf 1117002671837872200)) (node (node (lf 10537361549) (lf 12617515068) (lf 10537361549) (lf 10537361549)) (lf 1695939) (lf 3227907) (lf 131956697071716)) (node (lf 368653) (lf 12913148743045081579550) (lf 3408193) (lf 9150611991234194735176))) (node (node (node (lf 11208302727) (lf 103363220307976) (lf 11208302727) (lf 11208302727)) (lf 1564851) (lf 1974385) (lf 1134992876326379548)) (node (node (lf 10671546515) (lf 9932881940) (lf 10671546515) (lf 10671546515)) (lf 12819325103) (lf 2039929) (lf 1135033563021803622)) (node (node (lf 10671546511) (lf 15838576734) (lf 10671546511) (lf 10671546511)) (lf 6375989263) (lf 3326221) (lf 8855247889082935050268)) (node (lf 130304812884109) (lf 16376439010) (lf 3293521) (lf 98415418146824))) (node (node (node (lf 756688309476966532) (lf 78074720927756) (lf 756688309476966532) (lf 756688309476966532)) (lf 16711688377) (lf 62129722499121) (lf 878307491996762156)) (node (node (lf 1253513) (lf 10335420442) (lf 1253513) (lf 1253513)) (lf 581699) (lf 70926889607277) (lf 94569274638376)) (node (node (lf 1315106070263595012) (lf 129749620605008) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 1761367) (lf 3490077) (lf 8855337967672552390696)) (node (lf 131404458762415) (lf 8121016393) (lf 3178861) (lf 16577151002)))) (node (node (node (node (lf 548883) (lf 15839158380) (lf 548883) (lf 548883)) (lf 106114751766697) (lf 68726792429613) (lf 13087473688)) (node (node (lf 1216014782356905990) (lf 76972122832908) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 68723570860061) (lf 2056403) (lf 1080971125435793466)) (node (node (lf 51129237069845) (lf 891809488611885104) (lf 51129237069845) (lf 51129237069845)) (lf 13490503816) (lf 70927023841401) (lf 131953475846196)) (node (lf 3959808045) (lf 6376104027) (lf 3359031) (lf 9298239976024551850036))) (node (node (node (lf 106501) (lf 7305541231908302716936) (lf 106501) (lf 106501)) (lf 1466515) (lf 110621361578709332567834702) (lf 16644595832)) (node (node (lf 46732801155093) (lf 130851414065166) (lf 46732801155093) (lf 46732801155093)) (lf 139100905906333) (lf 16980549861) (lf 1026937276360065108)) (node (node (lf 10537312397) (lf 129755660517446) (lf 10537312397) (lf 10537312397)) (lf 1925315) (lf 3514795) (lf 138554572243056)) (node (lf 7315234829) (lf 15504023779) (lf 3227975) (lf 9372081006510169096264))) (node (node (node (lf 13355835527) (lf 9127559176) (lf 13355835527) (lf 13355835527)) (lf 2023575) (lf 62129856946225) (lf 878300894658461736)) (node (node (lf 1253401) (lf 891794095449096212) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 8389615675) (lf 1144046259834699888)) (node (node (lf 1302681) (lf 15838740588) (lf 1302681) (lf 1302681)) (lf 16040714383) (lf 3260687) (lf 9150666010240467468316)) (node (lf 1433647) (lf 7449927751) (lf 3359063) (lf 12013633548))) (node (node (node (lf 900812294652502148) (lf 693631313797922828) (lf 900812294652502148) (lf 900812294652502148)) (lf 1531963) (lf 70926083956785) (lf 1026927928967725100)) (node (node (lf 50031738740763) (lf 130852219371546) (lf 50031738740763) (lf 50031738740763)) (lf 1728707) (lf 70926889361469) (lf 125355600674856)) (node (lf 15503532199) (lf 1108003719927611542) (lf 3309861) (lf 8855464068462118993960)) (node (lf 855780697969049742) (lf 7584129097) (lf 3342701) (lf 891811144321777712)))) (node (node (node (node (lf 1335429) (lf 15972884590) (lf 1335429) (lf 1335429)) (lf 864788446912544936) (lf 13429788193594314358828) (lf 11543273516)) (node (node (lf 783713206178758790) (lf 81373390077966) (lf 783713206178758790) (lf 783713206178758790)) (lf 68723839311917) (lf 9224480056518695862450) (lf 1080971125838446656)) (node (node (lf 33537050976269) (lf 96763332231216) (lf 33537050976269) (lf 33537050976269)) (lf 876611) (lf 70927023808577) (lf 131954281152576)) (node (lf 163834346455084) (lf 14698569883) (lf 3391803) (lf 9298239982621621616704))) (node (node (node (lf 10000375941) (lf 84671522357256) (lf 10000375941) (lf 10000375941)) (lf 846777897163571348) (lf 140203907735783) (lf 1026927927625547800)) (node (node (lf 7822122132367603810436) (lf 84672327663636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362592287) (lf 16443547829) (lf 1035953271707844708)) (node (node (lf 846763051944411276) (lf 770128) (lf 846763051944411276) (lf 846763051944411276)) (lf 5436465223) (lf 3211529) (lf 139654889193596)) (node (lf 33538393350157) (lf 1876069) (lf 3195211) (lf 9372063014101892137072))) (node (node (node (lf 9740061028098481635332) (lf 9127854088) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 3825639449) (lf 70926084202577) (lf 1026927928699289640)) (node (node (lf 10330428896601853558792) (lf 1062930883168305172) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11806208975238779568176) (lf 16980599003) (lf 92369446043676)) (node (node (lf 15235080355) (lf 1062958370958999622) (lf 15235080355) (lf 15235080355)) (lf 184725470322766) (lf 3408153) (lf 9150359772062875484200)) (node (lf 61026184060943) (lf 1108016365720846502) (lf 3293533) (lf 98415686696972))) (node (node (node (lf 1155085) (lf 103363488743436) (lf 1155085) (lf 1155085)) (lf 94905178124558541550665754) (lf 132507124990128) (lf 1144021519279570988)) (node (node (lf 10404369013426366930962) (lf 84668570009626) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 98530627489893313900199942) (lf 139104664527037) (lf 138549740404776)) (node (lf 3288670217) (lf 16711868617) (lf 3244331) (lf 7084360466799689891884)) (node (lf 26941189365801) (lf 6778593321) (lf 3285391) (lf 891816092325429308)))) (node (node (node (node (lf 1597587) (lf 108863664390214) (lf 1597587) (lf 1597587)) (lf 1080969475564880040) (lf 139104127590573) (lf 13087801408)) (node (node (lf 7600842271574514024582) (lf 792711605111881742) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 95509714830349899516968988) (lf 8389566549) (lf 954873085252239432)) (node (node (lf 10478020865789331144716) (lf 12617220156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1679555) (lf 70926889525313) (lf 125357748158536)) (node (lf 4094042157) (lf 1567320846287716436) (lf 3309885) (lf 9372081002112122585152))) (node (node (node (lf 4764803079) (lf 7305703361494888349704) (lf 4764803079) (lf 4764803079)) (lf 93696104730989123072213014) (lf 8855513644349823500462) (lf 774704902311346204)) (node (node (lf 7822230220957885309060) (lf 103364025614356) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228243487) (lf 2040055) (lf 1135032463510175844)) (node (node (lf 52231030431771) (lf 770140) (lf 52231030431771) (lf 52231030431771)) (lf 6375989319) (lf 3195149) (lf 8855193845887406506012)) (node (lf 7315234829) (lf 7852630117) (lf 3178833) (lf 806229004821676040))) (node (node (node (lf 9740205152083657170950) (lf 8707754990291166740488) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416622761) (lf 7584194641) (lf 1135014319756378152)) (node (node (lf 10268876937) (lf 792718202181648410) (lf 10268876937) (lf 10268876937)) (lf 12953559217) (lf 17114816699) (lf 131951865233436)) (node (node (lf 6778429481) (lf 6308986960) (lf 6778429481) (lf 6778429481)) (lf 1744981) (lf 3244315) (lf 9297942731852075089960)) (node (lf 91277957943850287122137102) (lf 6913040457) (lf 3277151) (lf 98415820800014))) (node (node (node (lf 1206988891270258692) (lf 9396011020) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 1126004373065261234) (lf 111830139851395718072385586) (lf 878307492533633076)) (node (node (lf 6862900449933387776138) (lf 103365904662576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 8486430125394151096454) (lf 139105000063164) (lf 105564659515436)) (node (lf 97318121824393) (lf 1745049) (lf 3440943) (lf 9150449846254446313516)) (node (lf 11216124826914795126824) (lf 8120770601) (lf 3539315) (lf 1466448))))) (node (node (node (node (node (lf 548869) (lf 1466462) (lf 548869) (lf 548869)) (lf 106114751783081) (lf 16040960235) (lf 3375485)) (node (node (lf 7527046286980775231620) (lf 8781541968785162420236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 68723839311931) (lf 2056439) (lf 1135014320561684532)) (node (node (lf 1286173) (lf 129754184122416) (lf 1286173) (lf 1286173)) (lf 4899528713) (lf 1148555360443678910) (lf 102266661453876)) (node (lf 101166412513416) (lf 2039961) (lf 3391797) (lf 9372062976718496792620))) (node (node (node (lf 1409359877) (lf 130853897093200) (lf 1409359877) (lf 1409359877)) (lf 1482931) (lf 9298226494919463764140) (lf 16107266160)) (node (node (lf 7748434236364146507923) (lf 9530212366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996946589) (lf 16712114405) (lf 1135017070347386952)) (node (node (lf 12684861595) (lf 13288210502) (lf 12684861595) (lf 12684861595)) (lf 1794255) (lf 3293443) (lf 136354743648356)) (node (lf 892973) (lf 12913288357382577569822) (lf 3547567) (lf 9371972920119112007752))) (node (node (node (lf 13355786375) (lf 7305757404690416893960) (lf 13355786375) (lf 13355786375)) (lf 1466535) (lf 7584211053) (lf 878296495940796446)) (node (node (lf 10671546503) (lf 129752305074196) (lf 10671546503) (lf 10671546503)) (lf 12819325087) (lf 16712114361) (lf 1144040762276560998)) (node (node (lf 12819095695) (lf 15972810846) (lf 12819095695) (lf 12819095695)) (lf 7449731087) (lf 3162383) (lf 8855464061865049227292)) (node (lf 129754184654988) (lf 134156258156770) (lf 3342673) (lf 98415418261512))) (node (node (node (lf 900803497552822404) (lf 7305550241306580729868) (lf 900803497552822404) (lf 900803497552822404)) (lf 12416524441) (lf 8657969233) (lf 900814488306475052)) (node (node (lf 1515673) (lf 10335518746) (lf 1515673) (lf 1515673)) (lf 680003) (lf 68727732019293) (lf 98967321215016)) (node (node (lf 3154452519) (lf 130849266450512) (lf 3154452519) (lf 3154452519)) (lf 12618104422856248672278) (lf 3178789) (lf 9150485872852442087464)) (node (lf 131403519221903) (lf 8121016361) (lf 3195245) (lf 846775148047990832)))) (node (node (node (node (lf 1161964988953313284) (lf 15838666860) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 132503030833321) (lf 13429734148749317144620) (lf 10469531676)) (node (node (lf 1216014783430647814) (lf 1062926485121794060) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35738221977645) (lf 2056371) (lf 900827140743299136)) (node (node (lf 33537051025421) (lf 96763197915184) (lf 33537051025421) (lf 33537051025421)) (lf 745551) (lf 70927023841393) (lf 125356808634426)) (node (lf 7181131821) (lf 6241869907) (lf 3408183) (lf 9371846811632964010042))) (node (node (node (lf 172037) (lf 78074452492296) (lf 172037) (lf 172037)) (lf 4094074901) (lf 110620845065368920025317422) (lf 16913031292)) (node (node (lf 46732801187861) (lf 9530507278) (lf 46732801187861) (lf 46732801187861)) (lf 7084401006900703232156) (lf 16980549845) (lf 1144030866671910996)) (node (node (lf 12684861589) (lf 130855172161606) (lf 12684861589) (lf 12684861589)) (lf 1925339) (lf 3547567) (lf 139654083887216)) (node (lf 4094042157) (lf 15504007331) (lf 3260743) (lf 9150666049822886068324))) (node (node (node (lf 13356032135) (lf 9127575560) (lf 13356032135) (lf 13356032135)) (lf 9076653869361316282518) (lf 8657969263) (lf 878307491728326696)) (node (node (lf 13745439023113) (lf 891794096254402580) (lf 13745439023113) (lf 13745439023113)) (lf 17114325151) (lf 8255135803) (lf 1135043458626453624)) (node (node (lf 1286297) (lf 15972958318) (lf 1286297) (lf 1286297)) (lf 1513271052884099144) (lf 3326223) (lf 6420241649148895789096)) (node (lf 4228259887) (lf 131407143526599) (lf 3178845) (lf 16577036300))) (node (node (node (lf 1155211) (lf 96766418878476) (lf 1155211) (lf 1155211)) (lf 4094124059) (lf 132507192107185) (lf 1035935128222482476)) (node (node (lf 50031738707987) (lf 10335813658) (lf 50031738707987) (lf 50031738707987)) (lf 1859779) (lf 68726792364093) (lf 126455112319016)) (node (lf 15503515811) (lf 1761493) (lf 3326245) (lf 9150611973642008690728)) (node (lf 1071961176731410598) (lf 7584129065) (lf 3162479) (lf 98418102501424)))) (node (node (node (node (lf 1597573) (lf 16577839214) (lf 1597573) (lf 1597573)) (lf 8855301943827497320616) (lf 139104396091621) (lf 13087637548)) (node (node (lf 927828394254614662) (lf 8707529813608332689422) (lf 927828394254614662) (lf 927828394254614662)) (lf 68723570810925) (lf 2007157) (lf 1116999922857476160)) (node (node (lf 51129237020685) (lf 1071953475720151088) (lf 51129237020685) (lf 51129237020685)) (lf 876635) (lf 70927023743041) (lf 136352327729216)) (node (lf 163834346553388) (lf 16846119067) (lf 3506491) (lf 9372026958916594040896))) (node (node (node (lf 1105927) (lf 7305604282303086018568) (lf 1105927) (lf 1105927)) (lf 1098981675520925874) (lf 132507192058031) (lf 1135014318682636312)) (node (node (lf 7822230220957885309074) (lf 96766955749396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8523358271) (lf 16443416757) (lf 1080989262411497539)) (node (node (lf 1302559) (lf 15838576720) (lf 1302559) (lf 1302559)) (lf 6376005711) (lf 3227913) (lf 9371846792941266337816)) (node (lf 59926672416781) (lf 7315693667) (lf 3260747) (lf 9372081028500401651824))) (node (node (node (lf 9740205143286557491204) (lf 891787498379329544) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 4362543129) (lf 70926084202545) (lf 1035935127954047016)) (node (node (lf 84122774184073) (lf 1071938082557263892) (lf 84122774184073) (lf 84122774184073)) (lf 11806492703664705601592) (lf 16980598971) (lf 94568469331996)) (node (node (lf 124256760676515) (lf 1071965570347958342) (lf 124256760676515) (lf 124256760676515)) (lf 184725470322760) (lf 3490073) (lf 9371720700947792756776)) (node (lf 7449468967) (lf 1108012517094375590) (lf 3342685) (lf 9529876494))) (node (node (node (lf 147336437276676) (lf 108861046964236) (lf 147336437276676) (lf 147336437276676)) (lf 105016045559963) (lf 132507124990128) (lf 1080971124630487086)) (node (node (lf 102815008792731) (lf 84668704227354) (lf 102815008792731) (lf 102815008792731)) (lf 98531217785703672605851654) (lf 139105000128748) (lf 139649252048936)) (node (lf 401449) (lf 16711868569) (lf 3260715) (lf 9297969755648862617644)) (node (lf 35737416622121) (lf 8121098313) (lf 3309935) (lf 13289021510)))) (node (node (node (node (lf 1597603) (lf 108863664406598) (lf 1597603) (lf 1597603)) (lf 1080969475564863656) (lf 9298240007368016167116) (lf 13423370312)) (node (node (lf 1812111379) (lf 103363622961166) (lf 1812111379) (lf 1812111379)) (lf 106115557187757) (lf 8389566517) (lf 1026930679290298440)) (node (node (lf 10478164998020038606868) (lf 12617236540) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1794253) (lf 70926621089857) (lf 131954818023496)) (node (lf 3288702989) (lf 1567303803656110108) (lf 3326269) (lf 9371900862525073948744))) (node (node (node (lf 4764852231) (lf 792708306576998408) (lf 4764852231) (lf 4764852231)) (lf 1515699) (lf 9372026984762365821102) (lf 810733699330375708)) (node (node (lf 2080579607) (lf 108861583835156) (lf 2080579607) (lf 2080579607)) (lf 12953575611) (lf 2089207) (lf 1144039662764933220)) (node (node (lf 10671579287) (lf 15838576732) (lf 10671579287) (lf 10671579287)) (lf 7449731143) (lf 3244301) (lf 9150341751067296202780)) (node (lf 103915728511117) (lf 134156258156770) (lf 3211601) (lf 806241099449761800))) (node (node (node (lf 9740205152083657170948) (lf 8781541966586139164680) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12416622745) (lf 7584194609) (lf 1144021519011135528)) (node (node (lf 1253525) (lf 792718202986954778) (lf 1253525) (lf 1253525)) (lf 12953526449) (lf 16846250171) (lf 136349911810076)) (node (node (lf 6778429485) (lf 129749620588624) (lf 6778429485) (lf 6778429485)) (lf 12544308438262509879316) (lf 3277083) (lf 9371729708147047514152)) (node (lf 97318524477583) (lf 6913040425) (lf 3318163) (lf 12013699092))) (node (node (node (lf 774704907278172292) (lf 129751768203276) (lf 774704907278172292) (lf 774704907278172292)) (lf 1126003273486450842) (lf 2056437) (lf 900827139937992756)) (node (node (lf 8043492070650799079562) (lf 108863462883376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 8486466157489704943750) (lf 139104597409980) (lf 109962706092076)) (node (lf 101716705222793) (lf 16711852233) (lf 3178801) (lf 9298023798844391161900)) (node (lf 11216124835161333678124) (lf 1925227) (lf 3252619) (lf 974928))))) (node (node (node (node (node (lf 155655) (lf 2023518) (lf 155655) (lf 155655)) (lf 132503030849705) (lf 15906726115) (lf 3416479)) (node (node (lf 1171471) (lf 891789700623810572) (lf 1171471) (lf 1171471)) (lf 68723570860085) (lf 2023603) (lf 1144021519816441908)) (node (node (lf 15944730714125) (lf 130853695766576) (lf 15944730714125) (lf 15944730714125)) (lf 5436416009) (lf 140204511772862) (lf 109963242962996)) (node (lf 828759099802173576) (lf 16711753881) (lf 3506485) (lf 9372080991117006307372))) (node (node (node (lf 73733) (lf 12013535312) (lf 73733) (lf 73733)) (lf 1532083) (lf 9298240007367613317292) (lf 16107044931)) (node (node (lf 29138736029715) (lf 9530228750) (lf 29138736029715) (lf 29138736029715)) (lf 139100905971885) (lf 16712114389) (lf 1144024264971190339)) (node (node (lf 86322065875085) (lf 13288308806) (lf 86322065875085) (lf 86322065875085)) (lf 1925327) (lf 3318163) (lf 138553766936676)) (node (lf 4094009357) (lf 12913288357382309134366) (lf 3162439) (lf 9150666034429723279432))) (node (node (node (lf 10134610055) (lf 108860778528776) (lf 10134610055) (lf 10134610055)) (lf 1466519) (lf 70926084202605) (lf 878307491057238046)) (node (node (lf 14429708439) (lf 130851816718356) (lf 14429708439) (lf 14429708439)) (lf 17114325179) (lf 136905708437688) (lf 1117024662070427760)) (node (node (lf 10671595673) (lf 1048670) (lf 10671595673) (lf 10671595673)) (lf 16040714439) (lf 3211535) (lf 8855473069064303984668)) (node (lf 1062952877965025420) (lf 16376496357) (lf 3391829) (lf 806229005090111500))) (node (node (node (lf 900812293645844612) (lf 81373255860236) (lf 900812293645844612) (lf 900812293645844612)) (lf 16711622825) (lf 8657969201) (lf 954870334929666092)) (node (node (lf 1269787) (lf 10335535130) (lf 1269787) (lf 1269787)) (lf 811075) (lf 70926889492573) (lf 102265856147496)) (node (node (lf 6912548903) (lf 1071986461069115472) (lf 6912548903) (lf 6912548903)) (lf 12618104419007622332438) (lf 3195173) (lf 9371846801737359360040)) (node (lf 131403384938639) (lf 6912811049) (lf 3260781) (lf 12013928496)))) (node (node (node (node (lf 1106053) (lf 16577822828) (lf 1106053) (lf 1106053)) (lf 132504104607917) (lf 13429788193594314407980) (lf 13087506460)) (node (node (lf 1216014783430770703) (lf 1071933684510752780) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 35738221977629) (lf 1859795) (lf 1026927930309902400)) (node (node (lf 51129237069837) (lf 96763332132912) (lf 51129237069837) (lf 51129237069837)) (lf 876623) (lf 70927023841345) (lf 131953878499386)) (node (lf 7181131823) (lf 6241869851) (lf 3424567) (lf 9371846814931498893376))) (node (node (node (lf 9463472261) (lf 639585920185647112) (lf 9463472261) (lf 9463472261)) (lf 93091568025198314593337364) (lf 110621361578709332567638062) (lf 878296495538143256)) (node (node (lf 83417800140907063963435012) (lf 891790796914212878) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9298023808194401697964) (lf 16980549813) (lf 1026938375871692886)) (node (node (lf 12684861581) (lf 13288603718) (lf 12684861581) (lf 12684861581)) (lf 8634058124478226382986) (lf 3383707) (lf 138555109113976)) (node (lf 3288702989) (lf 15772442787) (lf 3293511) (lf 9298240002412830916708))) (node (node (node (lf 1122313) (lf 129751499767816) (lf 1122313) (lf 1122313)) (lf 4362543157) (lf 7584211025) (lf 900827139132686376)) (node (node (lf 31337759285257) (lf 81370035126292) (lf 31337759285257) (lf 31337759285257)) (lf 1581121) (lf 17114833147) (lf 1144050657881211000)) (node (node (lf 1581213) (lf 108857825820742) (lf 1581213) (lf 1581213)) (lf 184723389923400) (lf 3227925) (lf 7084324435803647606824)) (node (lf 3288719375) (lf 131407143297191) (lf 3195229) (lf 891811141905858572))) (node (node (node (lf 1171595) (lf 792710505600253964) (lf 1171595) (lf 1171595)) (lf 4228341787) (lf 16175186156) (lf 1080971124496269356)) (node (node (lf 10404368998033204142098) (lf 891797393983979546) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630279) (lf 114852675792889672658419772) (lf 131952670539816)) (node (lf 15503581351) (lf 1761481) (lf 3162411) (lf 9150666016837537234984)) (node (lf 1071961176664227982) (lf 8121000009) (lf 3211631) (lf 12617932860)))) (node (node (node (node (lf 1204359) (lf 108863664291910) (lf 1204359) (lf 1204359)) (lf 1080961229026328744) (lf 132507057823917) (lf 13087703092)) (node (node (lf 927837190347636870) (lf 84671925010446) (lf 927837190347636870) (lf 927837190347636870)) (lf 95507501207548606221221916) (lf 8121131093) (lf 1135014321366990912)) (node (node (lf 51131384569877) (lf 108864268189756) (lf 51131384569877) (lf 51131384569877)) (lf 1486246157188972610) (lf 70926889590897) (lf 138551351017536)) (node (lf 1417261) (lf 137453652033690) (lf 3522875) (lf 9298276011418640646208))) (node (node (node (lf 1006706695) (lf 693629114774667272) (lf 1006706695) (lf 1006706695)) (lf 1098979476296319124) (lf 9372026984762366017742) (lf 756690503801831452)) (node (node (lf 7822230218758660702340) (lf 792714903646765076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228341807) (lf 2023543) (lf 1080989267981631588)) (node (node (lf 52228882915351) (lf 15972810832) (lf 52228882915351) (lf 52228882915351)) (lf 7449747535) (lf 3326217) (lf 6641584557038233780252)) (node (lf 4094009357) (lf 893029) (lf 3293515) (lf 9372081032898448162936))) (node (node (node (lf 9740205152082650513412) (lf 891787499184635912) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8120705081) (lf 62129856716849) (lf 1080971124227833896)) (node (node (lf 10268893321) (lf 81372451045396) (lf 10268893321) (lf 10268893321)) (lf 12953575613) (lf 17114816747) (lf 109961632350236)) (node (node (lf 3557138473) (lf 108860241739846) (lf 3557138473) (lf 3557138473)) (lf 5839167571) (lf 3162395) (lf 8412499016312405999656)) (node (lf 7449600047) (lf 7584145509) (lf 3162463) (lf 12013649934))) (node (node (node (lf 147337511018500) (lf 9395896332) (lf 147337511018500) (lf 147337511018500)) (lf 138001394393243) (lf 16175186096) (lf 1116999921649516590)) (node (node (lf 120407194837147) (lf 1062934181703188506) (lf 120407194837147) (lf 120407194837147)) (lf 8486466157489772093634) (lf 1139548161054703804) (lf 98967589650476)) (node (lf 335881) (lf 1745097) (lf 3309867) (lf 7084387488397454164012)) (node (lf 11215908654132681343016) (lf 8121098281) (lf 3342703) (lf 16577511494)))) (node (node (node (node (lf 7158066364012550996100) (lf 108863664685126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 434227) (lf 9298240007368016167084) (lf 14228676692)) (node (node (lf 10134659219) (lf 7305757407988951777294) (lf 10134659219) (lf 10134659219)) (lf 139100906021045) (lf 7852564533) (lf 1035937878545055816)) (node (node (lf 10478164998020038606860) (lf 129754989428796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1925325) (lf 3162371) (lf 131955623329876)) (node (lf 7315267629) (lf 1567320846287716380) (lf 3350935) (lf 9371909869724328706120))) (node (node (node (lf 9597689991) (lf 792708307382304776) (lf 9597689991) (lf 9597689991)) (lf 1564857) (lf 9372026984762097385646) (lf 878307490923020316)) (node (node (lf 5838675991) (lf 9932767252) (lf 5838675991) (lf 5838675991)) (lf 12953575599) (lf 2023655) (lf 1080990367493259366)) (node (node (lf 10671579279) (lf 15972810844) (lf 10671579279) (lf 10671579279)) (lf 5302181903) (lf 3260685) (lf 6641602571436743295004)) (node (lf 130304812916909) (lf 134156258156770) (lf 3244369) (lf 12013600776))) (node (node (node (lf 110512261111941) (lf 891787501600555016) (lf 110512261111941) (lf 110512261111941)) (lf 16711622837) (lf 70926084186193) (lf 878300894926897196)) (node (node (lf 10268876937) (lf 103364428267546) (lf 10268876937) (lf 10268876937)) (lf 869299194305118384) (lf 16846119099) (lf 138548935098396)) (node (node (lf 1315079681447624708) (lf 130849266434128) (lf 1315079681447624708) (lf 1315079681447624708)) (lf 1531287650685304852) (lf 3293467) (lf 8855247895680004816936)) (node (lf 131403519221927) (lf 8121098343) (lf 3342687) (lf 16577101844))) (node (node (node (lf 918820095354028164) (lf 130851279847436) (lf 918820095354028164) (lf 918820095354028164)) (lf 1126004372998078618) (lf 2007267) (lf 1026927929504596020)) (node (node (lf 8043618172539944263818) (lf 11811815472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1646665) (lf 2089087) (lf 125355869110316)) (node (lf 828759099802173576) (lf 16711852185) (lf 3211569) (lf 9371810775139363586092)) (node (lf 11216124835161333661736) (lf 7449976939) (lf 3449251) (lf 2023504))))))
set_option maxRecDepth 524288 in
private def p17745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x256206bc0d70c0d290e4bd838f148603ba25ac4b5046929164bd838f01e6290e005852094830e3c5014a3f87960bd251ec2f5085a17d42d74a3b814203f2511c2d9144528e60118074946f07944d54a3588021482519c3910bc128c601b808a943b0d1c17c4a1b83ca0d2c04c4a19806e076404649fb806e02324e1c4010325261e1a4804b0135256605080b28f6704e44e480070115181e0bd817d0499180e1a4804b0129180620081cf032517f60e785fe8bf700dc2f6c1cf01191216038848484cb00fc13245e18052270a2eec3331439175e1998a1a8b930ccc50c436589720d921b3c4b906cd0bd617182f485e70b8c17945a5844e27ea2cfc95906661eca2cbc5a50b2d14a62cf85288b3b167c2ce45798b3e15e22b6c59f0ad915862cf85608a9b167c2a645b18c0616c2006c6030019159e30185668b6f17842e445638bc2158a2c9c6070b25166e2ee859a8a4717f429145ab8bfa16aa290c6010a41147e300851e8b6b18042f645b38c02175a23dc5fb08f50c5e2da83168b6316cc18b458d8b6e0c5a290c5b1062d08ee2c6823a801b148400645298a520032292c5250019148e291800c8a3f147c006496b824601fc18e80fc8bff0cfc4c3416b897e05aa2f9c4bd0bfd03fe03880fe81f701c407d410180e20402081c07102050bf617482fc85ef0ba417b409380de024a284c06f12d5026e037809a8a0712f4281427f844e09fa13ec22704f9141625e850481fb01c407e408380da020a042c06d010901f6036807c890f12f428440a5845602921eac4bf07a90f4625f83d085f30ba417c43b185da0ec20aac22902a902660378098812b01bc04a408180da020203fc06d00fd0dae260836a812f0d2c04b43d3890e0f4a2f8c42f074a17c42edc5f30bb5270e083809d138601ea517c04501b600c4516c30900c928ae1a3832e944b036c504817d02f6276451281509453077412645f58bba17d2513c501085d28964ec806f05b2081412680470125288e16e8a1f8082287a510c1ab00ed287e021824c943b008c50e45378b3e14da50eca190b7a14ec03a4a1b86020d4250cc30306a101ae0bb89a280d301a4007806a942f13b41cf4a158076279a2fcc23b08f617e42c6409780de01240f380969427096c058495992b20cec19e89649423149c2af45598c061562507c5330a77180c29d4a0d9236139c4914a078046281a26cc4d912dd282e276840e8aaf008c2ab4a09807e00c40314a0782f2268a502c033024e028405c45e58b9e16f202ec5e50c0616f202dc05d0002016a2a7c5fd0a9d280e04e80f284f7089c13d4a01807e26aa4acc7b312aa0d044a847b3866e0cd44ac45c78f66171a4ffc19f081d27f600d832e93f7135413d49f985da124a2ccc57f0c0616624fbc9a10bc515be2b786010af9173e30185ce93eb05c403149f180da27c24f9c06f13e300fc04a49ef804601da4f6c1ff13d716042e143d3848a12441e9455780ea14e429d86010c06155c29980ef000e015a4e3c107138d27a60b9805693cf008c02b455d8be615724f2c175135127764ee807686430c8418c80948ba717a42e949e386360c844f0c22b0452007a4efc07513bb25d420749db81c201924d3c02302f2269a2c0c5dd0b0127660a18145049917a62ee85e88a0f12f4163850693af0a8426a84f68a87150c200859f0b7316e418b49d580ee274e1a789d18a86167c2e249cf85820b7a29ac5fd0a69273630185e484e7088407482729397088413949c9872204e407749c7813a03ba4e2c5a70bc5270e077897b0a71270606f80648c1302ac11745918c1216424dfc16903d608fc0c043c7853e0f1a0b5c16b07a926f607180648aab12ec2aa49bb8956105427a49b98976099c2aa49b7859610ea4dac2610582084416f44c78976099c26345898976131a296c52d0b1108be10f822e936712f426785028b1712fc2c549b1895613e211cc225047109e61138278935f038c0314279857a09e24d6c4bb094a162c12084c6931712ec254825f098d034605580d08f67181c2a945cb8b0a154a2c5c3ab07a9161630385848a0f136c283452f8a5e162c11d455181a208ec4c585508aab128c263452b8a56155211ac225046908de112823689fb2414273890089f718242e54485828204f4080822704f612141264233844a08ca23fc4fd08fa13ea1e3c22709aa09f21d6c22704f105b625f816d075a0f4a1e0c3c108fe0f1a3c8c7910f62143c3d945ff8582141a2c7c12b0af701b4019807e85f7092416f41db83b608ec2bd85ff0b1d062617482fa8307060c1208188935701bc04b49a9805606bc4d3c07703f6269629d86030afd09960378095012e019c03280c7059209944b649a3860a26524d0c6010add267e1cf853f8a7e17462f985d0933b0edc4cdc17702c115de013817700ad149e293857693331014197456b8bba15aa2b8c6030ae1265e0e9808c92ef25dc2b849958076015a4c9c40303a2064a4c8c265030117e630385f88b4f18042d3498f8ace180c299498d880210324c5c6090b1526262b786010a71261e01e808c930b0b344c1c4cf12dd2606046897f861e064a2a2c6010a8925f606b824c92f718042ab49798ab225de301854692eb17a42ee854092e714f42b4c5fd0ad125c61db840c86cb0d5c1b2496f897a141a4b6c4bf02d609324b5c34b0135) (ReplayFast.packedGroup 6 0x23a41c7826d01e225ec2e68b4694f3036c05180a1028202cc3038a7896970a04088811711d2231406d8b49814202cc25a817d14f30ddc03440ff863a202c407831305c624ac0228b4511d2028c07f826b032a15d42e88b49022e231406d8a4d028229e25a4c311168f0e7c275894a81ff028c171892b008a202c40780ff0282052c53c4b458622002c1898b3b04da2d0e2af8b418a4e065259fc12f167b06f403e4b3b84da044407940a3814604f407e4b3984b608ca59bc12f00f9154620185508be302544d58135039617c259acaf915312cce1a485c30b7617d42d983a5074204d41b1809b05fa072c1e48430829305243014b31866a0d4a597c337066a2512570c31d15c12cb619b844906a527f6234835484ef01c41ca827713f92a7601e85450b4e2a740464b2b880206a4136858d1653149c57a4b278662070c0414a178716285a56ec97b134203c40c8813515b92c9602e840c85eb00ec17a4b23836a01da590c10500e92c7e09f860283b7076c0ca40d184a6034258ec4a904be08d22a8c5010855096612c855086bb0d5c1ae49d393a601d258dc46b06a92c66025834905f129f6232835493fb27f40804a3193420642179c33f05e51de619c834e8eef04e45184775836e01da3b9c1b700f51dc625684f485230edc4544285850a1df43ba82830ef10a161428777050e1dca142c28505221dc24e4c339011925e618387be8f471d843d188488ed705d43b547b38b760d423b1c97b0a8a0d0c3d9400395421d8c2a3800314f91eb622e84691269030e061801e811300dc04447a788d21cea3d1c30512491d861808307108d1d1e499813911450fd61fa87608c0b0f943a345918b2218123d0c33306a11dbe25f84bd086d1db601b80568ecb0c1c01b8aec8ec72a844bc89c887eb0fd43b183f907d61db23b1c3f50ede0fcc3d643f587ea0fec1f7876a8ec31d843b187a107e21e9a3b1c3ed07ee1e8a3b0c7630eca0fa43b04b1788d2175a58ac3ff066e1482589c46306a50e9e09a8363074d2c460178064873b045454c853f07392c3e1c583350b612c3619c8a30961700f417a4b09859207b24c8c06500ce05a44c84b07805e2ad2582c50107492c0e16d821885e700f41794b018682100c5134a65871e29922eac34b13e516762ce85d495ff15842ea4afd81b600c416c82db05ba12d450f809f14f12bee04981dd01c12be64e8835295ef08c40584af58802065252bc02f14ae280255ac3311569109e1a58a00883f107c18f842689a705a40c044d189a2134c1974af383d2051404c497580560edc4ba4af1899e13d216ac04b069226aa12ac49b04aa0a4430442b385660b52577c0bd01a12bb619c835115b60232575c40508452ba61c5839e944300ac5104ae788da0d2c21d4ae5866e113c1a84ae395b617fa570c32d08412b7e0938a3a81b3039406c824c880f109c21084d1080d29de0d18a7695bb072c04c4adb8a9a171256cc09d071e296a56bc1a508b610041db8ad5881a0584569c56d0bd52aa622d8027155114de29b85c495532aa42eb4acf8a6614c42b385a702c20f5c17a4a158a8214e42b585a705ea0f841eb816089270ccc0118acf09262852568c5ab0b7d2a56202846d03ca0d2c04b8a9508412aa655485be942b00ec29985a905ea0f8450a4975881a25d403b4acf8046175c566c9d100ed2b2e2de89cd13192b261c785b0958f15142be4ac5880a10f24c7c177131d0c5e18b80f2931f009c1db806b131e058206fc0df14110ade2008a5083b70adc0ed4ac382e2085a54bc33d152d2b062b8819294a710040cf8a5308192afe01e833f01152af64f882c9140128d651a85cc957710040cf81928b4b04042d280fc95730c24132c349008a062413282f8932f0d144cb4ab7826a03ba55ac1c101012ace29885a7147d2ac60b8815e955f0d042904a29812a26ac1648a28955b072c4d54aab81420402554c53500d5165e4e5859708f52a9e201819294570d2c04a498185d228aa2d2c2c50b4917e60e7898084e300bc03f426f84de09c42fc40a78332057c0538522945710145154aa5866207040414aa382d209840c04aa1868604e40474a9f8696025c4ec89f2938f0e444e34a37869628da249c53b00ed101e20384929523073c54885fe896b02c425a80b2953b0bd40e583c908752a6e0d18a4a9533068c5234a4b8806292a2ecc5b10bb12a5e20185b0952b162c21d4a8186862a0205dc1830dd102d605d801101692a4e4f78a0f13cd2a462a3853b151f067403b4a8d821e155a545c13f01352a260d189ee87270e4c2494a87827e2932542ca071507283c4f74a818272022a53fc34b13e129f629d807a94f700fc0a38145028629e6303806294ef147c53ac53900f529ce0e88451134d25fe4bf89fa94330d1450c4a3f867a28fa538c1cb03f529be03d8a6d9312064a023c095008e0932535c40508da1082527c02f010125f61a28a4e862f157418b40e181c225f24dec2ff137929a62d3853094cf149c0c94a65813a042c07740918122298e4bb819294c3005c0324a5f806e180252ec045003d18060cf81cf0c02151c04646018ae2180252dc4010a5314a42dc4a59880216c252bc31900fd2956071806894a714842f14a51832615e42dc4a4f806e265a526c1211475292e0ec819294930e3c0784a47822a00a403d49598242)) (q (ReplayFast.packedGroup 6 0x2dfe19a8b7d87221482557c38b08062aba47ac38f071623d25bdc22b044e04021c9c39507252de601f89c096ef2acc5984b758a762dc25b9c31d065a10925b8c5bd166117162bc85c496df2be403a4ae7855e2766092827e842f11f424483c2808f276402340c583ca0d2c2028ae7146e10f410b821901320314166826112d92db626080c7049903d615780f505612dae10b821904c206122dac5b50b75289e1a08a26818700fc037860700be030a5b4c4ab07852d9e280872c96cb2d342dd414b8222052a53bc02b14ed17e60cc85f88aa30d042a84aef84a62bba4bac1bb12e9124e182849295cf07945734b5986622d62585c33f16152bce1a58af29483042c5204b638bde10ba5b0c40303292d7e16d821c96bb147c2988056944715042018b40827b04f40a843a387160e8a162c4b30779010601889c101b604840208a2305892d6e01880db12b126de4db843681af00bc03e4067806604ac03e406586660c0c17a4043824a09d40a080fa8083010403280d700cd0106021804101c2181c0344b59838602025abc0fd16ab0c9404a4b5394b216f202dca0f00b52d4619a834e969f06744d349f985d627e25a3c027168d281e0118a07141e2c8a5a6c2e307160cec2904b4782ee2b5a57ec177060e009c57e4b3d82e6066401b80270bf2015a59dc34301152cde01980848bf314c42a285330ae217e2599c301147d2c861828a3e962b116c2eb443f807e28da21cc43f064e10e2586c33101090c5e1368403062d285e58a85cd142d2b6605080fa893f127c1174235895e08d2165c2cb090d0e76055839c953b00b456c497392e6058a4bfc5390a8a1504293897e939f0cfc54e452980ba103a0c6c18d0a5125ae13189ce864304fc091896b00fe005c19049c180622702571c4a5098d15362a685de8367073c0d94add86a62ace2de853b148902260448478951f00bc59b41b395c6175a03cc1b3023201e2522c02b151d17ee1a185fa9477012c00f457b824e15ea3bbc3430eed28260e789fb8bda2b1c0fd480d860e0d42404c38f04da2b72369c32b088103fe16880fe885b00ec181842c8bcb0d24025860305f204d41b183a2885b2acc2e44383839e07ea15dc25d04650a2620181a304b310b42fb819282cb012c2e18b330bea0c542154089811224d40b28307109d059604482ff168d051e01f8a57028e024a0a5c26d08062912078c38f16750226078891f029621f449a84430112048c09588e9127a23140b285bd1662250a0b2c38f013a156459d40a38bca0e7a044c14b10fa03c448f808905121b4c5a680a3127903c6044814b10fa0a240de812f0daa1b4c0ac83c10db102260a5887d169e24d4144844302ca03c44628259020a06f403e802f109e04d416d821306aa24f40e585bb021615144748089027e22a212cc259118903c62218b4f029621f40b28135020a24d4019807d037a15ec48f831d06aa24f42dd81110a8a23a409f80f111522c344274165820a0594462803305762cf448f42bb820a163c18e893d14760444474416582ca096648f81171279059608282db070605420a5c93508862034404814b11520ce41a885bd0b7616fc29d85450a6a2824427802315fa2c844fd8165006e022c0118055017a0aec12c4a09926a0ce4144880b101e28244628b21953224f2504c03101b6018c01a808d0116072c09a8a23042605440cb810500f1271e49589490e67079416a414b926a0a24221880b101e1ccc427803f12860cd41a685bd0a7615640a58093041207840ee80e100c605440108b208297250c09a814b027e282447489c711891cce5a7893508860d542de853b14720414399813f11d2043c49e47338706286c0a8894905b60b644a58487123e250c49e847f0a0213ac3994b4f85121ba452a8b4d82ee213a5a5c87d034e247a035c02700d52d1e1448a548bef15e42fb4289851224d253cc5410a4e2a6a534c1a30bc101665348058851324f4407880b040e29e4427826911520a2443e802b0672110c5a383510b7a14ec16e4b47901e202c1038a79109e09a4454828910fa0ce422182ff060224ac02280e300ca00c459a88c48513203c4058207041a29e4427826911520ce40be8211088600bc03e8b3f127a0414091812b123e08cc47488c501c60a2417f830100ca01144954289871e0d342de85cf0ab20e7c52084e104d60a241424a798422081c0b8844314f222a416a892b05c60ccc181803b168e0d442de85bb0b7e169c2d9853505ea0f245a58151026a04fc4a188e9072216c41d28a3f07fa13fc4a4834b08812d2e16a892b0606032c02d4b47840e29e445482d512560c0c1998443020a177443e812f024604ac49e891f11d223141368a410aba17041a64a7982e2110c01b8339168e29e443e4b47841a05c42218b4b00fa00845a34b4b82e2110c09588c5004a2d1e1838afd867200dc1a88ab38a6e015a53cc30706a214dc4f349f586320202242c02b05bb068c03b429980760c1455989a284d300fc0be817b13b2024a07fc4eb0531028e017827100fa0c740cb80f101fe038c46281970502202c40789f511d2028c134860704160b160a0815084d301a403180170086040407e8485058a0b7413d847d04720e0413449f5805a08b404e838f1676157c2ad856b0a46057c01a89f481e32d2c405880f01b62bf40a8813514f2) (ReplayFast.packedGroup 6 0x8ac09f812501f529de4c981d10adf15bc0fd4705844e089438245b5844e08ac2da4a75880225d2536c46913c9297656381f6947f09b43f04a258aba2992216c46902f210b20d9c4690365285e1438af4900f01b44034a018356278e011830708b6030a4e9c02d1781201e01788068e0b08b41368704938b08b43f7480f860e203a4b9c1e506961014236843a901f00a44e94807845208ac1748a5c90070ba4114822b006229723f8c1a714e91f8e0d28b6081ab00cc06a47df83421bf23e6c03b16411ece04e8a768ee717d42a8443f813a09b4291857316c10fe60d0826d16c10c1601383f88533009c0bb829880b30c1401d817700b228fa1fcc1bb051301dc29e853500d5091e0d2803b07fe0c141db8445147e27142064147895e08e202fc43f00be205402f896d0fee0b8c3ff8807028e1f34583802f048e2cfc190880f0fbe200c3f887e30216285a0a3c05f0ffe25b43fb833d007e00ac1e5844f0602068c12c83f9039601ec049813f0fc6043c401409f86021dca02fc43f028e20440a38289013e10fc496887f06920b540178abd03ba017a04fc289028e027c21f892d128a231c3018135027e174e0d185d28ee706942f0c401076e116c592834c8513051c21f8289013e231a144c43f028e0b8c144887f160e00bc4a4893706662cfc1908945127e248459588ea851310fc0a3893703460a222e9ca3311d50a2621f8333127e291c29d85bd06020d3a0a3c03f00de051c14487f505d20b544f081cb004200bc2e987ca851301bc01f82e3067a0a2401889e113c60c8c50081cb080617843e5807f010220040938197171e1f822f0c1cb0056174e0d18a6c8513089401f806f0fba1fec14487cb160e00bc40589e113c611241918081140206f410187ef045a1a02144c80505c6089c115803f05121f842dac13f012a0c940814289805a100c0d185d2828f027c0a34269876e1c8a0f0c10d02f5027e018803f02da270406f8a250c0e29ec1b7809e82f700ac3b94147807e05b40f0802f02f6051c031417b807e05b40bd860683c300fc0f08269117a249443a844f0512072c0498135027e2f7a144c1e10346100c49481930ae217bc5e5426983c200fc4b9843f0b3e0f2c1348867117e068c227830107f20a2403d81cb012604fc218c8b3021e2302134c3cb05c600fc4b9843f03c2167c134887710f6113c18084030862072c049813f10d22df43d9443190f610c4440426987960b8c21f81e10b3e09a42278301007e0a240e58093026a04fc0d185b511ce17841c7893a8b6b28cc1fc8a4711c910c6280834d0b6a10c2134c9330806068c1348afb123229d44984bdf925223845eec1a314652f6e2b085de94db100c53643f9866e14ec2de834c84b3100c12c43eb87d60fe40b047a18f422b4451f47438e8a1cec0ad874297b3197c0ad866a828f03840ee81469797289c4974269917e24cc492826911c52bee16d803f02da04fc57d8af8977f0c644d54b438722042413689f5880606845a18a0292e700ac016886684d30b8c2e94113822608b44b9807a81ab06f406a424b834a0582123c03101be04ac52b820100f905ee0bd817d005e00fc0b68247049609a4023820113e9017e01f806f05d225b45df805e96d30bb418d832b08462da4210405f8612017a15dc2bb00d12be609f8bca842b113c06140af95f201da028c2a5016d001e0af800700a202ba0f7c215048207ba5ebc1a7123107be11f81ee97ab0284090810097a713ac5744bd1824202c25e7c345072204e45824bcd83be078c1264bcb824a05425e4c119021a23ca5e3c397065d29d6557811914e92f161a18520978708343914bc1845a058a109c1cb04252efe4f080e0977b0ce40614bbb948614e25dcc3ff0892103a5dbc3ff08921032536ca6d00ed270e03b85410a4e270a518c26d021a28c453a45d3820e174c53a405b82e6016c5224a7182e229c24efc11509ce277a5bec33b16f92ed61eb85310b4e01925d9c45b0e452ec6025834903122c2616a816f16112d5e11880b486432d5c19045d386822df2209c5d308252ebe09a8602975b0d8c09a83a2956f2adc3014b57801e004409f812316ad2eae2b88b88975306640fd4ba1866a2e825d3cb6517392e960e8840314a12e8e2768111073d2e865a98b9c973f2d4c1a84b9d866a0d325cdc12d04620ddc05a4b9980ba104a15fc2bf05bd2e5e1ff833d0a410b061608486901304444044b95879e0bf25c9c10914052e46116815e93ff10044ff41fd833607f2555c12715552cae1c58b2a942f0e2c50b4b8f871e294212dc401169908ce12d82a504652e361a889eb03f52e2e1c8809d062d0356098807c81932dfc2dd409f81aa027c0644b89880206940c94b87871e2caa5c2c9f7157525b61a4896c931b067c4c64b8383960b525c0c40102c22db656984108b272df42f1423b9396164c11d4b098c062c2416a4acd824e2b6230ec2e906161872514c2db05610cb618e832d0845288e0258603028628a24b6c4bf0982012c17e41e186120782132ca2300f50786071805e82db07840a2809280bf017c03440c583ca2bcc202834b08da10f4062848d12dd030e566835080bf0b540f08603069210fc01f817d0186017c0c482f907a6031c4b640c382fa0b540f081dd0c060d24174843f007e01bc4f0826516da0bf425f816d0185))) (q (q (ReplayFast.packedGroup 6 0x90c0e8882303da1d343ae89a1083215f43ad850f03f103262488483048a08f40e280c9081211b40bf8be3030e1fb42c4817501da0f5440b806b0a66159c1d783b30dd903b62458347019210240bf81c508da1fb40ba823d09061624122818717c603b402589ab086a1bb2076c0270fda091412187db01da07ac15b40c981921dca15bc76d0eae0fbc3ac40c9847a120c15b85890192124424682ad09ee0efc1db8227044a1c2438686ff0e4e1c94107828709261c4215bc1c5047a09140c3849109060efc59082b68927146449141c5838a03242218ac109261c840e28ac10ee6124412280c9100e0f54241823d0fda16241df86ea8e431dcc58a83b715951bae1db87210dfe1c9410683e50dd9124e5608773100e00bc248848d09061fac40f83bf167e0edc40d84f50fe613ac39341c58192201c22181c5010e124c204817f102e03b40ba803d14b9124e3b9849109060ef40ba81f1047a09140c082b7876e1baa0e2c0c9038a07c4017806d048a08f43ed803f13c205d40c08610838b201c017806d02fe1f5c213803f0642072c4f087f50fc220041708333071e0ada064c0c90fae124c22181c50f951ee64bb89c886d70c1c1b5449395821f2c3b984010ee6110c4ba41c5839e2792064c1c517ce0714560877314ea03245a387bc81930d2c2218491091a091412181e514360b544b7813f07aa11041fe84930f721f3c3e987c705c603242e4449389261f043e287bb05c6032458a44938046124c183881d066a030a53ac1c515821dcc2218a750fa12b06204846d02fe1fb20e2cbbd038915fe560857e977b1024405c17f0ff501764c6805d1629188631083d90c5507162418491077a202c0f881c517791bb637886ed07b21baa5f3c05f0fcd2f965a28b8697c705fc3e1448b8922120c1e1436b8046030a076c1cf0fb5031e16680c712de122c1b5400d8ae2296400680ed15e92f8621d85048deb142c37a4bdf8346223a5edc86910f2042c4334bc7876e24f25cac31b06561092139c2b904e528c61f686da8da70c8c3694a2b9232210c1818916941b0cc420e474b83d628ac0f64749834e28c239ec04d068e2e5239cc605141a247a302c4eb09d224f20eec1dd0c0a1ce41ef873a8c0b0fdc30241dd8e7a1d2c1f0874881270ecc0ee8092972f06a44394b5d879e2b464d7830a83bb0fc41f486568127196436383ed0d71012602481dd0125112e2258907089223fa225c463089624da179c3010bae2b441794b5586c60e8a516c04501c628b2509c069133e284c5cb4b1181c601141848b1096a7139c57442f580ae0bd41f085c8966f0f7402b49a387c2268a563c44d0b5d2ae62b881d115751e8622787a089af135c281499980de0d2c4cc483f804e014a247c17502ee20fa244c48f09120e5a1d7c0271335055620085eb0821007600e8155091e12241d78bc694bf17442ba459182621642524c34314bd17ae2bc85ea8497092c569898c842b06dc10a4a11827e27ca4e5cb55158e16fa407c115066a203a1d1ca6517b60e8a3dac17713291e565a98b148b230cc40e18b3689df292450881908997132c277859113951e4628687910f6a1e524cac2e300760c0c5ae496d804e05cc4ca450d89fe1432114c2291571200e4b688028ecb116c3b24a9785c62a5a411c19913250ab609782ac8ee705fc41145f1868217c2137c22104dd05961a081648b5f1f341e587730b5d2f4626b832e80b3009c02c4b55860e2d42543c03f027e2d545434b7f88062dfa5e5c03703b227224acc03312b12ef61db86fe972f267c25a40478696025c5798046953f0b8c5cb49db807e276c54f49e9804e27a254aca3700962a5253bc45114ed2ab64db81ea86db0db458c49a7955a269a5d2c45103a22792193c3270839298613084d2933f004453047b7822a267c52347978f6a1e443c9c7b50f6d143628687910f6a1e4a286c5110a2a14343cb47b78a361eda3dac51d0a261ed23c9c5110a161e4a3dac5190f6908161028261057d2cee43a803d10c5297619f89fa89a7081c2694a3f86622e3a511c1cf14ba17b24e1c1b5039e270a309c6130a4127160cc8ba492f306bc0db88fa859326ac1648094900b04ac13848038692288a03ac10f00e91f7601b8b3a8af315e40ca470580562ef2312c45b005606ec4ba830f018516d60258349031108ae01882250456036c5e8417f844a202c382817f0fce28fc3e5897900be1f5c0d1802b00ee15042b5852714962044236830107d61fd438587010c4a200c0df89c50fb905fe0f882ff048a090c0bf87cb033a25e45e5803f0b6a270440287e10fba28cc09a89f301260d2c0f64bcb82fe1f2c3eb87ef839e29b2382c80b17961f2c0bfc331147e1f9c0bf87bf04e228ec2c781230fde1f7438287e0947f2f7c1138aa5038204bc09186f9147e1fba0bfc04f048a08f411281f102fe05cc5f086e48edb05cc3b64be1964e1f7451d89c497bf2f7c0cc87e697bf2a9409781a10fdd2f2e0d1802b00ee14ec2de8b5110092f060918aa48edb00dc2fc876c964305dc5904b278662163a51dc12f164d08a6037822904560ba451d42ad844e08940de82ac971f048c1384b7d83462a4a595c0370bf229ea592c17503f52c860ba87bc855b0b6c1564afb8a7a2b1e29a8a7a957b00dc53dc3070aed044e089815f07e60fb45de40fb844e) (ReplayFast.packedGroup 6 0xf5c35c82010cb1087e191846d01260f241ab832b086e10ec18d86c707b20f9435b865704030804254850481270d5c11982ed05d2024c232821f1146017c4b9830b0f4605ac35183f70c9d087e174823306ae024c232892506460cac236833f007a10c41ae84a9043d0d7618d82ed065611b41748925123210840cb81c106ba21dc0b5802b074a0fd40bd82ff142910c611983570862024e191832b08da08cc17682e90d7e05ac1ea80930b961adc2548493042e17ca254c4cf13610d5e119832b06460d5c254881508da1dba254c2e90fee12f425d84bf07961b04362851305b61a421abc1bf04660cac18d82ed002a006419182e906ae110c064846d092e0f4421283c3094a12a41038211010226ac1f184b909f70ba429685830796249427d88a08b0724dc45584fb83461c1225cc4b90d850f8e18d801501020ba417683d109f619c41f1866c895306fc195831b06ae032424b842505da0f0c25282e908da0f4425487a3160e0ba42a984fb834613ea254c1bf06560c6c1ab80c9092e109417683c3094a0ba423683d1088612a41858b0700be14b40d185538ce219b41f286488a5b0ba4431887510fe2cec20181d907960342295c2e90f462c1c27dc875060221da26bc64d0a32196225cc6c10a321a42254c64f0d460f9434f4357830a0d5a249c4930d921b1c28c86928937126c28a851d0d9d128625085150a361b42250c6cb0a1e1b2224dc6990a221a52249c4930d2e145c34a44938a3a146c36644318c56145c31643a58652006c08283a50b4a246c1d4c10f11bd0e96194801b020a046408685a511c90dd619f84f286cf0f94315436585da0d9432a83ed07ee1acc19e86c086cb0bb41ef83e107ae196419e865286bf0f7c1f0865886bb110c195832308761b0410083f70ca90cf625283c285c305ac326429580320c8c249423392720a5430e82e9125e08cc484805f115a00f449c829505c222042468625129a0cf44a542e185d224bc119890900be22b401e893906660c6c17080150b1e2ad45c789411192252c54e88ec867b0c8c195846d05da005400c82e9135e05ac19e435786560c6c0df84d6867b10ec1008b68857b05cc4ca429585d20a54497830310a50a5600a8019137908ce174829504661e8c30e4233802a00644d7831b110209c44028081025e23241198923045a185a14ac2e9127224bc2348ab30bad0a2e31f868905161a5a146c1a5170109562328908845f041c218421f8b96162c21b40b7920e073c4554051816e014458e40d386861802068c33d1479030625283bc817f0d5c06985c706bd02f625287a509521e24253879d09461eac1c280bd0f1e03041408295050e1e043c682bd0dd6056c3b340bd89521e241c28735094e1e74055821f094a1e9425187ab017a09542c185870a5a13ec2db80be818312a43c4821f094a1e943d5849b0e6a02ac129822f0b06161c29684fb0a5616dc06080bf86e21cd424d86a70f3e12e41ab80bf06ca0d9c1ae83a906760e2c2ec83a4818312a45778788817b02f406083790f3903064c5878904a6128406885530b0a182412a828d05061eac3c0878d094626e44eb87670836056c3d240bd817a030439a83750f3d11ee200847a8e1300c450946eb84c2082c16f411f894e0ada08ec11d020e047a2e5c43702de10f22d7c02b0ee913ce0da81cf13861004000819312ee17b2059c4f30165104e1c781110372104c1cf457f8056068c057c339015d15de59189d1162513060e789a885ef130425f82f6820f041c08a88e48ae70c1c312456f835e11a4061450588da2baa279c4f30efa142c3bd44f38a26143c3c140b38f0e1dfc28c878480a3014405944f1834a19aa26bc4970845132620081a50819126624b81c31729125e27884f313f111ee2bf81fa83fb0b440fe43a9893213241d4847a8927080c4d5449189ce104c5a9400d805a0032246c3010f41122e0d888fa879f2afc56d8b14809b01341e7818888eb0f2c12cc1d104b111be2b78822822708b408944299442116c5ba43d3880206a450543c588b62bf2144c02b05110efe0ce899284af095c24b8aef0b96182215bc2630b11097e254825f046d034e05f80d2855b135c4d98422850b13b45dc4245860e2b92121c33708a60d4a113c3c3083907e6201833d0b7107161ff83450b71061e116878a830b032424884830ff605fc20483c5076e2eca075c13f1435022e01b81a3150615da006c09d034a296c00685230a8e15cc04580eb15e903b628687970f35032606481a301da0614064819903421f92076c0ed1476061406481990f91061606480ed081205fc0d181a10fa20ab448c40ed819206943b940c983f205fc0768773104e08f4241858904861234064850507a6089c48c81bf038a017c3e18187048a06140bb87510eaa1d4c21485130e9a08243a74227844e0adc07681f902fe071402f87c3030e110c41385af1041089e14081c501da12342418227044a0b54104820309f20a1215bc1f902fe205a0fcc409019211ba0f5ca9b12ee28620e2c7fb088607143df8afd0fad07160e2818702fe0ffc22189750f9507160c3880702fe0edc5db85e30b4e1f5c3fa803d1665061e064881081db03b4122823d030103b60c3817501d9061e06487ed02fe102423940ed81921234121850508ea10240bf88250fda209c0648443048a)) (q (ReplayFast.packedGroup 6 0xba40c083d5038e055c2a941f3863600540a7807e83170bb4174818107aa05a4028847100c20cac191844112d60d9c311406185da0ba40b58061042211c20b4c23300a218a40acc45908ca24d20abcb4b03562e5a064c22f17b5031e2568360817f246413688e2817b2f640ab81590cfd02de367850f0d9902ce05b81d903a22262049c901039e2292028c051016602f405f8419082a024c17682e90d821ae4338816b02b21962049c0b3017e1064064805101260bb417480c707e205a425e8497031607a621983d083170c6c00a82950cd905a6064823302d2144c07a818b0caa2984369847683170bb417484bf07aa125c0c0c24105f505a617682e90d8a05ac32e40f585da0ba41708690818f1054064823305da0ba435984bf07a20f5421984970482092435e82df0a261a3a05fc0bd0166014411982ed05d202fc0b880c707a210cc0b4818101ea0a4a0c0c3f307f61ae20b4c0b305d20bb40498051017a02fc06383d1086a05c420b81810cee19c40f988fd11fe0c040b486a283030ba41768051016602f405f80c707a210cc0b8823307f60a4c0b4c2e901eb0c2c00a8019135d031e0b8801500320ba41b240bf817a02cc02882330c460bb417483d105da0ba40b584330cb2196c285865c817b02cc064809306560ca418d82ed002a006c17484bb131602fc1e8816b07aa10cc4d68241049215542c48425094e02f406382df09320a7415181010172060407a864b0ca205a431c4181802a006c05c86ab0cfe19040b4c22f015a219a07ac01505da0ba41ea816b07a200641f98b5d02b619f2063c64d0d1e0fcc1c0868c817b262c11980c7017a1aec0ad8684817b08cc28786bd07020fcc05e40c78cb6143c32e40bf80a2188a059c093046618a4233846511fd014602880b3018e02fc11980510166031c07a83c901260cac191816908ce0f7c1048695154610ea0b4c23300a207a405980c701ea0f2404984090d6e1b1c349826102d2202c0c5416984660cac19186c90a16085c0c086cb049205a45f041e986560c8c3b7835c8317106c33784ab092e27e410284d50cea062c34540f586be089c36340c7843e031c131869307c21932059c051046602cc25d8201043e031c262823d01ea07a41f0851b0ca6106c32d41e98cae0f9c1c086a081eb0f5c1ee86568167014405980bf87b20f5c36340b3859e08cc05f80b2818f099c10f40b3892602cc35c40bf859e08cc261851d09261adc059c41b16d102ae25e84cf13f1026e34a83d90d1d018610289b50da501460598621012607a4059832b063626e4212826709a6131c25384951316060c02784430792005400c832300360ba423b86d300c202fc105867f01c6014431980f50156031c04d420b87b619f410580e30c61082e02780150036032c0288427015502fe34d83db0d55018626384a7092a262c0c1804f002a0064191801b00c226ac028860b0c2e187c055c2e904a602ac45e88bf112602fc17940f58cfe1aac31986af04a603d20f4c0b305d207a420c820b07ba0f941f386bb0d721a744c5837d0cfe1aac128849d06160dcc1c3804f0d5e03d4319420b8ca60f6c1ec864f070219620f4c0b303d2082c32983d90cb2262c0ae864a84170f741f286b91316055c33f41e98cd60f7432440b381660cf41b340f5815602fa059c09304162b8c20a8417079208cc195831b002a0c8c07a81e9088208140598295810209fe4bc8873035a21b20f4c9b50c5a18ac28c861a81eb0bb41e184b3042e024c1058ae3082a105c1e480f5046618b431585190be6186a07ac32b00320c8c22089bf02d2134c0f48261055e09fc07a874a85271a8c352850b0d51082e049847684130ba448383cb11f9024e00a80190646024c1058443052a105c1f4820915c6081c55a89ab07c613ea104c3e904160a5420a841705d20bb404983d106ae08cc19e820907ea154c1f783e505250fd626b865a85271b34149869486cf0d9c3084209882e110c17482ed07a2005400c832304122ad44d5855307de069c295852c87df0ba448b83cb12410fa61058295082a0ba4176809307a20fa41198ae3042212e21f4c01500320ba432a833d06cb1b041fd8ad10d3d0cf6176833c852b082c17482ed01260f4411982950d660d94107820d0832195425c83f307021a7a1b2c01505d20bb404983d104160a5455a86b3088600641918b950cda0d9410389b913561b041f781a30a590d9633686b302b2195214ac20b0886024c195831b07d20d94212820d052a0fd427d83e70ca50d9610583e901260d5c20c836487eb005400c82e907b60f641ee864f0cb20c2c1c3806287d3005455a436586ca19ac0d183a5834221ca1b2c44305d20f6c1ec83dd09f6017c18586a31372193a105c09305d20bb41e8832b0636082c20e83a506ca1adc1ec83dd0d8e26e432b436587ae0d941ef89b90d710e96195831b0126082c20e82ed05d20f4435f86b306ca0fa44dc86c0841708cc049820b16d10d7617482ed07a21fdc40a83cb089a1afa105c2e905da0f441e1841b094a124c10583650d8e1afc113c3e50cad024e0498323065611b43b7831b05da0ba4100821f048213141ea89f9086e133c113423d86360bb417583c3080d087e195831b0aaa1624252841c840308f4241858881270c8c195846d06ae0c6c04983c9087610dc10f83e107be) (ReplayFast.packedGroup 6 0x1c6c1db884f004e29ec0bb8acf15f90a4e41c8aa912090a3e5b28b508517065c5384285866224f213ec27d0bf9099e12e884e847b143c39642218bee289a0e6c26713d106c60d8857108c60ccc171823d15ea08840e684b71026075c3ec427d8332073c5314129837a04a406b425d9152017c48241d7884e09740e582ff171217141a840f585c603d40eb427783720a120e6c571139a06c4200898d13fe2e2452c8af515920ed41dd84e5039a0e342cb42758662070454a4273805e00fc4c8842684cf14dc58d426184160d4a12fc1ad045a13ac14d425d805e276a11ac959140a097411a42598376089a068c03d01a1005600a899884af00542684251802a0cba00fc015003d09262008b8913ee089a120c1b108f508f619988230a4e170c589423b8b7a15c41df423383961d22068c1d9080603420cdc19b04b108be0d08a4a84572ce415d422788b625c2100c401034208020a6c45b060205320fec1fd13d60d4a112c31315a901761db805c844709b4277421f802a29fc198899901ee09c2108c4df04f907d60fa8296841716f4104c571104508160cc847484032db44e9408588060e3c1368579010907e622f84e90a5217220b1c1a5004e00ec18185bd0b7616fc0b185a70a6a2cdc032416b834205aa0f9c5bb0b7e169c29a89a300c907a616881fe83b7069420081db1711075e2b889cd034a2a9c5b08a9707a6075c266823a838f009c216418b88be0d520b1c401139a159c2b88411142e058a0c0c44f15f905ae0ec87b9149505a6240839682bb11a453e82d113d9047622b811c82b707643b2414d86a216f44e683d2826314ec2de8244823b07440b9819908dd046e0908ad881eb088c28f40e989da104a063c01509b22f444b740c1860625b205ec30713f902e61ee83f3161502de02f88fc816306e424540ab87162e82054c26d11b5029e2258904813707440ec889a810b0b8c0fc406380be210a020c515008101361a3804c80c315a405340078002001a028c1a1087d00a601489de8083110c3c9401b81ba2e6a00cc22b0081005611980510032018404d80850156005403184a10112006c36884e711820de40f9401b80a20184119809b002a018c25080c10112006408280ab010a0ca400d82e90a1e0ad434286bb049e0a3c0588635015222f424f85870b0a158c2d1820105a6039c07e813f02360dd444940b1870a018200ac061094602ac00c810500a20cac18d8015064611fc27a8277029902ae0428204813700640828015010a006c030809b06fe02e4104409b803204140428015003602c4105408593160186315809b016e018404280c7044a12bc0554061813608cc28c80b7003600640828329023a040403080510926060405e84b907b21aec09881e8813702dc00d8019020a0ca408e810100c2014411982ed01ea124c34b828b0112060427184e7097203a432382cd12de11f41de809a81eb018434a80b7030a02ac255868f07e20f6407a4085810a081205bc01b00320414194811d020202f405b8205019102de1198061016e1a5434c850b010a1a5a05ec169003102de11980b7017a021410280c6817b08cc05b8019020a0474028815d017a0414175815b095a071c1b0415d80a211fa08ec019020a01840288233002a006c283849b023a02dc26a818b0ee202e4063816b0d8d047611980610a0e126c02886950d261a64285869709aa062c33d847f13760a84347815d0cc503a634480e904e616542b1811c816f02dc28c85130da105a60828168810b014400c810500c208cc18d801508fe0a9c108808502ae144c3314211844a12bc055831b002a0a9c04281570ce5081600c8105038d031e11982eb0a26031c00c820503e6082e00c810504130ca400d82010a0e0402102c019020a0c6c00a814d00a2231423f8019020a0ca418d80150036040413a82a1010a219c0d589830ce50806082831b002a05320f9c6ad015a1a1a0c5c4af09aa0a7c27b40bd8636005415380850179056e0828015003602e40ad416b80a211fc00c8105002a006c27a89bb095e1ae434180b902b60a840ae867082b70414194831b002a006c080814d80fe0322098c2ed058902f60ab867080c7018430d40198c1e006403080630d2e014423f82ab040a198a031c06100a208cc1e0868f178e139c044869307ae0fb407a40198c1e08cc02880bd0e7204c4152801904661464315401984660144031851b05da0ba406080190d6e1a041b886b102b6195c1c086a102d60bc435f406385d224ac27389268033014406082330112139c0a68bc70ca6005400c838502ee018c425414d80a2083423c41318466146c028814d018204c404483b709e104c6060866f0d6e04c420582010d010536119851909c201840288493031619c205ec60f017a18b4028847f05560aa4140823303e6055c338865f0a2619cc4c28af10c8a12b43338257029a18ba0f9c051025e11fa05ec0bd0c59030617680c082632c7412f813102ad02f6307805108fe0aa415584a303e608144dc80bd0c9108160978156840302240ae866e83e70bb41de4157834a055a0b4c31b002a01fa030c05100c205a416d847883d303240e3c015003602c41bd80b8831706940444157834621f2030c16900c20c6c00a820f010201440ab861483030bb417481e880c301440b4818b057e098c0f9806105da)))) (q (q (q (ReplayFast.packedGroup 6 0x1761858740803f081400f819b00562a4200fc1f100020bbc00f802f066208140008b59123200045c7880511c6017445f4205881201bc000819d150a2124000840900de228c01f834b135607d60e5893908ce27920f9c1cf033227ea0f4c21709120e5c24083c283cf05d408b81b305a2166412f41db955a10ea037c06f031d06c6506816984ae05a427c406f80de06c20d9c46703d106c6000893480df01bc0a1cb27033501be0378275033501be037819a814b029437940bb82ee05d441e40a58dca0a1c373406f8662005400082ef003a007e18587a3017605dc424401d869601bc01f842713e200bc13881e701ee050c00e801f06b202920cdc00110ed063e00088a2831b0664436418b806a28da0b3c119123904a61c78ba2800300040358333060214d42df834e8003059c00081291051059e094800110f6071c0c581b102ce04a4180800116a20a3c2dd85450b4e17fc58581cb0792063423684391102141c232818f0e1d06360948001036621b20c5c18b031a04a4000887a831b04a4180800116a2170c431858100be00fc1a5886d08d206320c5c1290002066c0c541c78252000443c41b1807a04a4000848d10fd066e02f8862831b05d44d581cb1751062e09480010316113c2348870831704a4000833310fe0814436416782520004149887c827b04fc2ea40e183c60934070813c82c7068c4ea414d826a0e3c534412983460ccc180802b13a903d6015856e81bf06fc58140d7961e2dc2067c46b06a5033609a8a4c80cb04645e94057835e00ac23580ae80030c040004055821600960d286d48003015401280010642229202ac0d7004a000406f832102460154552812907820a4414986d9031a225202ac00102462a9419088a900020c844168055031622b202ac0270076000419080df11261f543ec81f101ce16f42dd85bf0ae2169c29a806500aa015c0b380cf019a05c40b1889d037a0b6c10e81db088603d206bc0250002053406f832102462e3c51f831d07820a445bd86d91132224c4548117162e227406b85bc829b000419081c681af0a040d84025807a000406f8123004a2a942468293029a035a0c6c117123d035e0918aa5109e24f44a48089118a2e3c09480d7005a0c6418f891f032e273c11681170aca274c518815e829b0f04177804f06161c6c01e8afd176a29ea012c293029a037c59588b5004a2bf448181f316a1053614b8001147e06cc41c40f38802069411340d18796066a028c3cb01a1003629283151681000600088e501be230419982e300a203cc0a6805f114a00f4006414d8002037c46088e500a203cc19982e31202083c1c8893a81e700bc04e893d050a2c1c5ac808104e2240448d8197020a08b4136802d12760e44079855f0ad6149c2cd815f03ea064202ec02d05c600f413e831503f10146000884b1552037c00088c1004a00ec47282e3127a0a1402e81c11476246c11681a100a209b437b893f0df20f1c282405d81be0004460802511ca027415e89008003063402e800111d20ccc5548833005e2cfc14d400180ba06340f8828b029a00bc59f802f053e00d4000803d135e09740b88ad6853f0e3c19982e30f2a247c01681f8829b0a2c08582ef06161b5c09782ef06160f0438d814d076e247a14ec3b7109d0a2e06f833305c623145548831005e2cfc5c388ba831b01740c68b0701be0bbc45988331476237c116830b0e0e05dc59c86e8831b017458382ef0616070455a8a3b0dfa008414e809d071e0ccc171829f00760a2c0c68a40853f0684421429d81be068445d429388b62c54060c3b70b7a2734264405d80ba236402e80c1071e0ccc171879512090a2e01d83330ab6157429a85ab0b820bd2060c0c1013a0174016828b005e00b404e838f05c62d6447d80f103f208b40d0855f006a15ac55889ae85171ed441c405d81820a4c145846900ba23a2145cb170b7a156452082e306662b242e1858108d205d40cc828a8527030414f8b170b7a159c1498175005a00bc5ac829d11bd0a4e14f8b170b7a15641718333159229042e1858108d205d40178292853b06b45c84293866202040cb828b831e07ea107c463173d030610780df116a030406f88b3162e16f406f838f05160ccc1718a5911890a2e58b85bb08d2037c199802f066202040cb8b5908ea0a2a060c0df116a037c58b85bf0a6a0304418428b918e22ec14e8892841f037c0d988b483f3042404e826d0a46156c50141d786161ba206fc301041e037c0eb81f900be22920fcc20f01be075c019884b156a035449e891b080206a40fc894083af0a2c06a805f160e013c0f8833303ae099a145cb2705de0c2c14580d5029a018c554891e829b0ccc0a683330112213c38e803b14f605dc01381a1159d0a2e4548aa91059075e0a6889c81bf083c593833307820a4c06f87e704ba22643f4845b076e1c8c0eb847281bf11a458b85bd0b8627342c082a1006604ac06f8a57051601f2150c8a905222632149c293053f0bbc185818302ea1ba214ec34b1011071e44c81c710590a5623486ee841f0a54593829f079e04d414e83c108b604ac06d80d7076e05441078722853f0a5401e848d164e02244a4812b04e20c6418f89cf0b761de214ec29708b60f0423c82688537053446f42978366241214acb27007a00cc19982ef025601f40cb830b0782) (ReplayFast.packedGroup 6 0x24c400e8003109223fc0d789ef0a72151449980390bf6228a01cc01d0006212447f81af13de15042c080bb017a023414088e3009623fc0d788490ff21ff41a389a7035e27bc2a0856b00560fac0af81af13de14f429a85410b02062c4f3805b026a04ec09b803904a6261c29781cb0b4227940fb84670565023600e808d11fd02f600e88ff00960d1c0fa8a8a811b24640d9893880ef007443b801d000621240d1801d0e6600ac03b853d0a6a14e42a285410ad605dc015846d068e228c4988933006e0e2c54083430fba20fc04688e3026a072c5628507023622fc1ce815e811705e414a401d80060384425808b060e05dc099808b017a0cd403480e112020384089801c817b02f401b830714f614d42df8778817b022c070801d022602f448941138e662292070c08b022603840a0800310590386183808b0056038419a816281c30c1c04580e10282229a070c02b01c10506045801d000606340a08733020620e20a0c18d066a0504045418d81160074001818d0e660b540e58a6d1081063600e808b0e6606340e58a6d120506360bb8307130e04d409f88e70317043c1c7855681eb00ac0d189ef13aa03d42a040c586c60e82045c08b060e21ec5a885c30b020074062873302ee21b423482d5039606340fd4143825a2d5a07ac30f14cd03160458863007e21ea051c38f0222028a045c0031051007600e801f124d01a618380f4803b050c0348003003a0314045834b003e0c1c0bb88fd035e29b407a8a9303960c3401a8a8b0a1223c409a8a8c817b29144e880bc828701a4001808b066a0506015830702c50316045830702ee03140cb818b152501a600f8874803b000c00f8069003904f60bb8307026700dc5be408b803e211a034c01f1142211c3b0808a807f00dc4e5401d90ca20ac0348afc8007007c001801d007e0cc410f8271149e065c0e18919084e072c53f8135020a00bc11488ef0446253a01fc003003a00fc0998877035e0d2c09e89f3026a28bc107413380be0d2c09e89f3026a28bc0ef403f803a007c492401d800600fc198858f003900fe01f81410006050c0a081330006017c1a589f3026a28bc0eb4143970629b201fc1410266000c43c803f069627cc43d813510d20cd41848a2f143a2d5443341418006007c01f834b1356072c02f887514da23f2099c13d0005040e2348b7681c30ce40b1406b8342066447d406988ca221a001c00316220cc40178081032e2d644028b07003e249c47e8917117a079c49740319126229c0a1889c800701a40018045061228741b4834705ee00c445188770ff624e4099846d037e03845af4069800600c4034891910ee23fc13f8175090a01ac49c4069923201141848a1d06d20d1c17b80e3080a11b452a81851382267c0be80690c0e2f340f18141158a065c1638103071221dc498893904aa22fa099c8ff02ea119c26040e183c6181a018c40902fe00c40db813301c2226445388ad090a0cd44e880ce81c303840014133806206dc204817f00060384126802b015e12140d7853b16e2240a070c347008a101423681bf16be1dbc0704069868e1dbc02280e3061228bc0348a1d026605f41b48607179a0b6421e82cd02a106de0188003145e044c452889d114e224c45681b70716095627587b6822700ac089424d88d20952089c1a300ee150429d856b0b7a02bc1f58778806300c4431886d11020ce40ba8469049a033a018c003068e1014236876f081205fc0228863006206fc5af80e183c6181c1848369143900c619c8879068e1014236876f081205fc0228873074a28b4517830910f600844338a55143a0e2c116817102fa0d8c1b48bcd087a13fc1d0815f0ada177a001c01f124a007c001887511421fbc47e4003803e1fdc00f8925030a11b400f8875006206fc06f8b5f02fa038423680df0396228449388e10346043c00189288063007c43a81a30056044c01880770a722284493891711c204643b189288227068c01580770a8215ac4508917022622f2070c2db01c109362e1858103320e0a113c335067222c20f1c1e305b20862107c8e3126628cc45f41df90de236c4878bdd116d075e43688b511b22f74481412595ce28a2090c13914c900c606d803102422d22070c12503be0382051c4eb0146066e232834c805b01ec4048538801b00b413681a103f202740064107820e1eca0a1c11705a213ac574859d04bd03fe088886a819b2f4c2ce80fe8173009c01e406f8f46075a035c9a50365018609f811a80a7028409084b4807b05cc2f685f90a920184029401d8662007400a401f803e0004498401f80de0bbc00f80b9028600f43d1846d080a0004424802300d6000429985310a76033403a88e2819b15144e78abf064a033201ec1430172007c236806f010e00043ff802b034601dc29c85450bfe2afc0e580df1232046401e82ff0032066a01ec5390a8a2afc01e833f010e000450a86db0242066e3a388e28287050c05cc19b003e11b403780010056083c2a385a90bfe072c06f891917ae01dc2a0856b117e08b44e980b902bd083e000853b153222fa0cdc01f031f0bbc0c7830b0f4600040cd891910ee07043ef419b833608160978aa4831f0004583887680df10240378001040a007c0c7805f17ae0a24424401f8002007c47f4205803e000410288a3037e0312102c00111fd)) (q (ReplayFast.packedGroup 6 0x2b441140bb802600fc47f4057807e000c49b403f807e000c4a280570026240c01fc0bb007e114c19a8260807f004c01f8898819b100c0ec8221045d00fe009803f0176114c19a83530b7a15c451d822f11f502ee01f80130006241c23583351476248405981fc80af082c121403f8026000c597803f08a60d4c2de853b00ae240c522887a80af000c009803f08a62cbc1a985c30bea004c00180b3160100fe483887f00ae22aa009c00300262a945838123017624cc4518937109200fc47140bb80262ad40108331000607041568aa50246163c58382050176229c48e89450082213205dc07710a222ac49f8921118e23ac01b838b03422d140fc4041806e05aa00fc85115fa22aa009c013003e000c445888f0a0211340204013803e004c49940ad8bee10ba020c0410e59004e00f89310026019448c401f8006007c020887b00ee21fa00fc00300260104056894508a60cdc49d8167003d02b6037807788a62d9a020c2c10a0626cc165847d0082131c10d406f927e2484032c5af0a7e0192009c185002501b65878b62809b0d1420181d90342294201fc7770a9a2f3a00fc02b16dd004e001801313660b6c00f82db037e004c00180f68027004c001803f00820b04073806c807f00fc0098003097603844c5806f01ce0134395870b056e098c08f82d7054612940718a1f016a1c7c36d80c7019a0e6405688cf038e2332037c98b083e085c2528589056e08fc15789d9056100fe0098003030601dc02082c1029e00fc03780bb091e093439580ed07321c7a03bc1830006038403b80e7009a1cac07686ef0e3e0a8c24783990db501de001841f094a0adc073804c8027000c0df82db083e085c2818013094a01da073c24d01cd03de4dc81ef0aa903b6395872d0a160de439440e7889a119c488407180620eb4038825081c3121c281823f08fa1622066c37107020be2063c319064d02f602f8272814b0694124408d8666089a03fc1a502a901de15b8ae30439010602080770a36147439740778e2a145c38b406f8dbe1b7428b86da80db1ca4396850b0e55016e16d82af058e136c16d8124809b1c4c11e872a803f007c026851d0a2a1cc2026c7290a261cb2020c72b0e5214643894015802a246201fc6f30dea1bc201ec2fd06de062200fc7130e2a144438c401d92322f2407f8888802b0c1c42140138a1a03b43c880410a2e1e62001c05b0026007c01e894f002a22bc00e803d0026007c477800310aa22bc01b8919129e06845a2800d011a232a00ec0130006007c01e8855006e24640d08177004e25441a1801d12162cf42f681f30a8e159c1f5401d8026007c01e801d066224640d081c114d6141403b84ab119608e408b822d02461cfa00ac0131232007c01e800310aa05dc00e8331002a09d40c1804d007e23ba01ec0030026212401e805b9476007201fc21100b500f600e806d0662260401e82110026000c01f80bb030602fc373403d8026013400e8933007e246409180030176060c037802711fe24c445188bf006e0d0c08b8637007901be00e83310af500fe00e806d06620704535898103d22f0400e403189be09ea009c01d1476004c018801f0006211a018c0310026000c00f803f0f4623f459e88a0807f007c0098031007e00740e080030f460c2c3ef403f913e00fc48e405b84da1b9a018c01f0026007413a806b00060134018885710b220ec4228835022209b4066885e8063007c009801d04ea000c0c188fd02e601ba009c00300b6004c03f8843006220e40d6885305a211ac0ff85810b860d4c5988339105d01fe026801d00da0cc44c081e900960d1c2028169014a2832018c1751071001e2b5854f000d004e05e801300b60074036833113020d1c018844302d207a45b9817700fd02f6018804b068e029616a84350b6a0dbc17e4031803a004c018408d964e0072018c06d066226041a3840503d206c2009c0130886007402d804d02ee02340188307114a24044a08037039900c657e88ad00622262046c07700ff065c1838afd115a22640ae889c80ef00cc0938b0c8027007402d84050662000c0098077011a12ac25984b1084628140cb807e811b0074036833113020d1c202876f081205fc03b8393075626dc063843680ef0074204817f00b6004c1a384050ede01b41988981000628345708197009a01dc1c984ad095e08d403fc18302ee0c1c12687690ebe02b445d88b502ba2322026c3210039004e202801d00da0cc44c08395002610844d8832c80270d1c202876f003a01b4198898101ce016c204817f0006004c03f8183083601341e68393092a129425984b1140a05dc379808d01ee03e437886ef0dc21b9c05285170572132a046c1770e761cdc23488fb045a22d2026c34703b61cf402683730246077203fc013003a0d1c202876f00da0cc44c0805b081205fc0018a0d00ee0e4c2578183024601fa03bc347079a0ec40a981da8027007403683311302016c204817f0006101404680770836004c257818300ff09343a14013868e1dbc1c983cd0762004c03f4077803a01b41988981011a065c202805b000628340c1830700ed023607b860280ef0ecc013807716a216f42b3899a80ef240c0bb87a680b700740368347080a11b419881c113020cb412b89b1084100e60d781cf12fd007600e801f124a007443b8077003a) (ReplayFast.packedGroup 6 0xd40518b47000622a401b89cb128502a6049889c8147028c42887330006213c51b800f108e0b8c1998321167e20cc5c3806281470c840548b4701620b8c1998303007600340018a3711d2003c59f891f0146252a006c8eb129208145938921001a231a058c92d0006271a054c32105de1ccc16a8603165e23ac0e581350152271c0d28b8917ca15d4490855d01aa299446340a982922a9201ac035015202c4414818110c502ee17f85b48163000443a8829048a16ec2df853514f6002458f886916fe21ea054c03510fe20a404dc003168e21f201ac0350136210c08c817b0a82149c0548851016208bc41640b1805602a44288337000202c442340a9823205ec2a085e90006213c2008258813700d4054809b017607ac44e409b815200d404d40bb826216ba04dc3370002008c04d89170f46085204dcb1f018a026a054c035015202ec00188ab124200dc57d85ae817715cc48f80ad141e16ba054c0350002008c05d873300061e8c312892a806b00d4054882d01a2214406dc02b14f20b72068c003109e28842a085e901e6213a054c02b0002211c0548851066e02c2063c44f16dd02c658f8603106604d4087807508062eea054c001016100d60548034817b06044544035806a02f4001813d1155007e22d801e817b055c4f7853d0a6a2d1c056cabd115100d601a80a982622a2201ac001006a000c0df80ad025a02a4475810f03461b5201ac001138e02f451b8733006a272c49440bd800202a405688eb025a28841c7810f0c1a2cbc2a140bb925a24840258349163e26ac11988ea81631ccc42340ad8002231c0548001125a23ac0a6860281532c7c09f8a1b125902760d5833913c5026e0988a38810b02b416a407780ee11e40018476810302745a2831680ef01dc009808080ef01dc482808100ee026c042890109fa117c58888fd01522a3c0cb8401081e178c5a6890281532c4447e833309fa117c23f80b101520bfc2f040a991f601e445a822b030d01de042807701362c44000892a813702a404d8904815f117c2738b990335026e054886d005606ec042808108be02bc44c890303760edc480809b092102a603b8085010211ac43e8b77128501de042808108d601da042c8ff017624d2040c0d11622015c0688331005e02040cb8271025e04144028a3f000602a447d859f11fa0b8c0428913122a22e45c588dc810b23f4483808511b102a602b80030b3e02a406880bd066200bc0408271025e28fc49180c701a7000449340c7832e000406389c5168a2382063c38f071623c205ec001125902a602b80d1066209c40978105100a28fc001891901522c4405e40a99222243c46d88b70152031c4fa40bd80ae0344001833104e204bc2cf80bd1231034644089091272040c4a340c582320ea205ec937124a1144068409383522f9202bc057121101e609580db0e11015e4a58057017a01e400089270126118c062824102e6212a049c1cb05aa024a062c0011622249a061c2ff173901e603c80df017b02ec0c183c1018902ee02b807912620e2c1e0845d076e1ad4529834106760d0c49b892511460c2405e40578176015c03c80c3000221d2061c46316ed02ee02b8079126221dc49280bb1489015e073805708c601e40618879166216ec07080d310c503862318879166216ec2d985bd066a15c455d81cb06120382061c0e700ae118c03c8335036a038c01580c305fe03b41a48b7913e62844460813514662392076c4f31149039e02b807901ce21e406fc463166216f41c5833501bd039e03c8057036a118c19a80e306d6212a02bc05710ed031622e80c481c7118c19a838b166215dc2de800514b1038658c8bad130d037e3138a5881a70e2c20080d300122f12062c3b70ed502ee12d853880f301e448140ad8396029203cc9431266118c03bc3c104d1015e1db817508ba00ac125403f8692012c28083350b7601dc0b285b303960f244c383a705f9004e01f8933002602b401f8003064221ec4a2893b08a6015c48e81670176240c062807881770c8443d805f163e21342ee892880af2514229832110f6015c11d80ba815b00fc0568932819f068c53740ad800600fc056891d165e251449d88e709d60e3c088839f02961732062c53b0b7a02ee59780ce815b00fc51d887b007e000c056846b165e24ec4738b35021e230c09686da815b119401f8057920606fc0d18700807f00fc02b8455068214040e880ac80af015c47f80bb00ae00fc0628012818f23d41c888f2818b017c4928ac7109102ee05d8057007e1404009804b0692031c062890c818f012c280800302da121c39640c58716100c2f840bb889a00fa03bc3490096114c1a085010b8616ec0b285f50b660f2451382fd062a031202bc013000601dc281821700ad01de03b803e8137045408788b5150e236204cc37716b501be00088fc80af121c4d982cb028a031c04c403f800624dc01f801300060cd4235805715ba248443f82d1064223ac136870f04f21c4a02bc03f08d60cd40018a3b15ba21fa01fc013007e015a003c22d03420e440fc826d0212280c2af80070ab5015e001893f120e2484037887f06422c9c55288eb118e04141368a4115fe2f4a01fc0031476241c43f81bf05b6037c16581a30df61c0c28a8700802700fc499803f0026015c28083410176115404d80ad8806))) (q (q (ReplayFast.packedGroup 6 0x218c583801a806b00d40008003089e11944a640358afe00d4000800700ee2c1c0008003089e21fa01ac00700ee00d41848a5502fa28bc0008b070672000c43c887f10f6100c0ec888100261404066820d040e01b443986790a0626cc02d847d046d00d6000800700ee2c1c43a8007000201dc583800310fe0c04028402f805e2cfa000c007007200d4020887d000e013c133800112560ce451788c5127a2cd40ac894a8083001c01c8007162200d4495830107820104232894a808300d4003804f04ce00bc4828b3f123e24f40448943173a16ec2d38b0b129611fc27587a90f5e0e041ec87b0807f000400380b7114100d60038077007e001c01a83c10612001c52a845b076e2f0c37f4035806a01cc0ab403f806a00042148928807307c403b4035807e116c020800700ee017c588808d005e2cfc0248035013201e201ac3b700c200d448b88bd00720802024c041000e2c440038077005e2cfc1db800700be023403080350091018604f89268093245c07488e08083001c03b805f162202340178b3f12520edc49d891d060206e40578946807f116c024887a807324bc3028916806b0b8c18080aa804b2b4c264402180be01da00dc077000f00840128021007220b4003801b08c6102414e80348073021400d4035839e2e144c64021968e006e01a801b004200040038035003605d4001803f10b9006e00080351256000401a8003125a00e40018007000200d400d88850b3e01a201cc00702f2115c19b81f1060e07445c68a3b00d500d601a8039109d00fe0cc8a76807300d40018851000e07444118199134215f4003800310a2115c5924035800e00d401c803f115200dc2fc80ac807f001c08e8173004e07c400180b3066222ac19c80371392066451181f30a8e110c2b3857102c2057c0c9819107660ff414184210386248201cc03f000621f401c88a8807f0474455887f007300e45224035800e07c40c180350112022a01ac00703e2060c001817900960d240f88b090332022c5d886e305fa105c1b986ec80370474003400d9006006c1b68040800f001c0068900800f0034003884a804b000442340218002216a00ac06103c1001e0038003001a2d1c49e4007801a034c0128015001a2d1c49e8ab500662304010828500960d2416483211476239449d8035123609b430c8006802b00fc0018063000201bc399892b002a24a2037c063007e0034001893d013a2292031c09b007f0034012893f066e113c406844f0002249c49d803f12810096006802480c326241fc4025914a060449f400d801a20e4012800d00dd0096006807100c2018c48183070006241422d8b9d0b7a16ec2e785b307160cd4001890508b61fa40c28321008e179446c8025025222d400d88fa80c700340308003120a15cc436406180e2003403089030716241c19b83490096018c053890507fe17c4280807d88e6015a031c32111b228ec03f88fa80c30034481800d00e221b40118907066e018403188d880c321b4030880f116901861a4804b1516072c4368061058607b407a816f017501c600680711132000c1e2890480e30034483800d03022262012c3350049018e08780c680ab0edc100404981822cc2021c3ff03b2069452880090121010640180e5028500d613d84dd00e1007e16d813f15f2012406c816d002e010a00ac3351401003601a800d066e005402083211066100c00f884f040a01fc031401f864220cc049801f1086072c59f81bd025e003c5df8082808300d40068015105a0cdc20181d9008220cc00f884f040a01fc421401f871e024c42181bd025e035441881a50216007a020c82d03b2048c55280a5109d0056006801500690096301813514ca0e8c2ae83630b82030c58c4015802a009419b8403008201f402a807f871e100c1fc81a10a4e2d142c64055923e0154552407d864223a446f81c1164e2a9401381a1116608b4473838b00fa16e452880d70ada072c2218ac302bd01f6171814911c101062018015004a0c8419b844900820414040838f0126042c03f88bb034a072c0198a5100fa080c31340818806237c13b85e313422e240e582d511c22d34473404180820e3c04981a500fe072c5c48a510aea0b8c005855d156e245a03fc2d5122e28ac5d3891c80ab00040a489168083237c27683d30bce174457488e6804b0c841028b3f037a04bc06a800f01060c6404a8135066e100c01288e9118a042c52185bb048900964d581cb1712149c2e18b2c803f18ec5284015804a00540208337003e2c9c55281050302225c44e8893071e0684040401f915223a400f891e802b00940208449066e015401b8bcb03b2151c57689cd07a6005202ac0a9112d00960208205037a04bc06a80bd004a056c44b810b112501060918aa500fe01544548041123d01560ad8449113a09dc2f485c31662015203fc123154a2cfc0de801101060c74080826b017a112402a8b310b7a15c43f1405582b6229a00fc38f066e100c5e585470ab216c400580f0801b00d4051800d10a220b40018339109e007c41980550126210a02ac1bd025e035402a8830803f00d400688510006213c00f884309da0a74100807f106209ac2c7831d1555007e001884f05b62cfc0de802115ae02940b88212801b00d405180b1115600dc00f8949040a2a94490812311d600340d08b448163) (ReplayFast.packedGroup 6 0x16c00481a50886007406280d5037a04bc59f8083001e0c6451b89ab03962e2400886d5007a15c408583c90bde01c4036855100dd00ce00481a500be263c04e401d83520072013c009002600bc0198b3f018a026c02f809d004e0232019c0090062003c019803505b604bc0de821901060c6404a81350136016c0e58b890aea0234512807e806b00240078a37006600c40628035018a00cc0d2807f008600dc04540438062016a01bc26d072203b45c94035818e01440588b43015d00be01b80a3006a004c0608401005e002400980c100be02742b280a0806f002401880bb00261ccc05183910182030c1ff8349009602dc28084470be1004e00c80b70026002400c80310176028c1c880030186110c05b85010806063c0268034806300c407580088063002402f8b1f013a01ac14c8090803700241bb836c802300fc00d8039016600c400840258532027200fc3b7004a028200ec26d006d006659380190006007c00e806a803f0c840044007803e001a01bc4010bd60f4a014c7a300b9007e00f80ad006e00a420480568053007c0568021013a0224014806a806f007c0568021013a002401b806b0112010c0e58a0705aa0242021c021013a007c5a780ac806f007c5d280ac8017002c18880ee803f010c01b809b003e016c010809d0046022c022808c809b0d2402585f0808b0e441a083ff0012043c03a8539153e015452140378116008404e80230086007c01b805b011a01d429c83910682100c0df81a30c2500de02d80c5017e04340d38264803f010c010809d004601e4004808b163e0244171801f006e0312021c06b0112008404e804313de15042b580a0808706ac04440378fe20232010c021001300240404031975617ba004c0090119006651d80c48013036c004800680230ffc04c400980220024593809a80130024042801914762a9406281230039006604d801180320024042801101aa00dc0624011803200240428043018a06f40978b3f010601fc008831d01160e2c0e280310ac2048402d40438032021401bc04d0716022a00cc08500120c440438019037a04bc59f808300220c74018805b019a010a018c0e301f900660428311018a00642c7831d0126038c56f4019818a13b403f822d022e006409180928033190c0a3863c8013019c00c8009015a021404d859103a600cc1a280dd00a608fc0188135011e037c2a34019803202b404280d7013d00660568085008a151c01b80191572014200cc019006e021405680450a96176c1a28139015601f201bc085015a00dc022c1d312fa2a8403b8044806f021400485470ae2164411780c4801302b403f8085068a0024188838b013e00dc05c4009810a0d1406f8547132e00244e240df8412021206bc0d712f9036e00c80db00d502ae1c58b048133111c5134085803201aa02acbaf012100a60ce8a728033015401480190132008c044808501190266517809c8113000c04d401980aa026400c809d011a008c0018089010b03cc042401981220cfc171807900aa02640018089005201dc00c8085011a016c1c7810f01f2022a04cc003013202ac18587a3015a1eb438e40ab80ee026604c809d01220154182809a81330154014809b00f2024400c833f00b6023408780df013604b41e083b70e8a056404240558006015404d80678116039c52480ac80ab000c01480dd0136001c045803300ce163c59f8197063a023406280f708020e2c049895917aa0d6c135839b14be0652017cb4d0155006604c80188053000c04d807f011600a41a1802f006e0154056805701e90156046838b005e0f041db81a5075e100402a8565178a03140de8668805f00bc04e40f9946a2d4a017c07700fe026c0178029800e023420081ab00520212017c09b011a00bc062805589da015403f40578886118402b402789da009a07bc4e909da029a049c08b00b60d0c04940f582f203d204fc077013d03d60cf8a0881e710040d584e708b22772078c459092103b6594855e81d304b457b402988b200a2050c3b7034a0eba018c127014203f40188acc81cf01dc04e401d80fe007404540e3826a010a013c3b7004e05dc1464043868a010a00fc0fb003d03863a480c481bf024c0624005800a089206bc2090a8d00765a1805a8003000400e40d3800223d205fc001017d03460008bde819b00043a340c78002259a062c0011231030e000888e8183000444640bd8002206205dc00110d502de0008890816700044a940b18002258a057c00111a502b600088fe8157000444440a980022572053c00112c10296000895a81470004445409f8002218204ec0011091026e000893481230004492408d800224c2045c00112650216000893881030004451407f800222fa03cc0010ffd01c600088d080df000446a406d8002235a035c001126d01a6000896480c700044af4061800225a202dc00111c5014600088f6809f000447c4049800223ca022c001106d010600088ee807f00044aa40398002254201ac001110500ae000894e803700044ab400790ee00060038021006a006c00080031155006e0038021000e00e401f80351132006c0158007006a229c45280450612113c19b80011382295444981710806068c4568a47002614042a08539041a15ac2fa8aaf02c210ac1ed8664807f00d401f401b800e008401a8001000e)) (q (ReplayFast.packedGroup 4 0x2e00580890009002e0048005012e017c0f28b6b0886007c04e40058012002c201801100e600c40028015001a032416a81cb0012017c04e80110046033a006c009030a003200ac009018a002c00282d50396004403980310002002402f809d0022008c20181a714dd002e004800505aa072c02f809d0022008c018804f01c2002403480050c0604d40c2880301ca002c037812d0462006c05a400b802200c42e940058012017c04e80310016013c01f82e30076001400e806e800b002400a80c5025a00140df80110062002c0278063021e017c03980d100510056008800b00c601a40328060801700c402d80090b3e0044018805f013a002c082810f021a031416d802b0f9a01642d680cb0bb6054409a8027014a2c14053400b800a167c012800900720e4405e805f013a05dc00880230346100c00a807b018a150429c82db037e15ac293897b0a420ebc0af819316c2002c17382e50cc20ee40ea8137049e09ba012c00900be0092002c009005e167c02f809d000a0a6405940058012017c04e8177002200c4123844507fe06ec1db8039008210340028592805f0044018804f00d2031c0dd83b700c6043c0788060804f034c0528391009100760088031020d004e004805f013a0044011899c8023004c04d8013005e009c019808d0062) (q (ReplayFast.packedGroup 2 0x1451b800f002e2bcc0c2809700be0274008802300e600c402380d90016065c000800301d2032403d85410ad6004a001c00b000a000c008807303910006004800b032e0614002804715e6025c06c8a1b026a28dc007801700060d2c02f809d0022008c03980310162014451980af01d20004054802d0189) (ReplayFast.packedGroup 0 0x1c00c8021013a000404d87ad003d000605680790012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17745 : (runProg 6 (evenMask 217) (s17745,get4 s17745 0) p17745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 49] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h72 h80 h82 h85 h98 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s17745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6546 u34 34) u98 98) u110 110),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1228,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨⟨(R Z296 u72 72),(R (R (R Z7000 u34 34) u98 98) u128 128),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1500,(R u121 Z2933 121),Z4456⟩,⟨⟨Z669,(R (R (R Z7646 u34 34) u98 98) u110 110),Z669,Z669⟩,(R u52 Z1824 52),Z3219,(R (R Z4809 u8 8) u72 72)⟩,⟨(R (R Z1037 u82 82) u116 116),(R u112 (R u108 Z2266 108) 112),Z3550,Z5472⟩⟩,⟨⟨⟨Z35,(R (R Z6610 u104 104) u111 111),Z35,Z35⟩,(R u57 (R u27 Z1267 27) 57),Z2802,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u65 Z437 65),(R (R Z7128 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1535,(R u57 Z2956 57),Z4576⟩,⟨⟨(R u80 Z698 80),(R (R Z7695 u34 34) u98 98),(R u80 Z698 80),(R u80 Z698 80)⟩,(R u101 Z1893 101),Z3319,(R (R Z4889 u8 8) u72 72)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R Z2403 u48 48),Z3614,Z5775⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6824 u111 111),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1380 91),Z2858,Z4168⟩,⟨⟨(R u27 Z531 27),(R (R (R Z7251 u34 34) u98 98) u110 110),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1586 91),(R u121 (R u91 Z3041 91) 121),Z4700⟩,⟨⟨(R u80 Z753 80),(R (R (R (R Z7758 u34 34) u98 98) u110 110) u128 128),(R u80 Z753 80),(R u80 Z753 80)⟩,(R u37 Z1972 37),Z3378,Z5092⟩,⟨Z1137,(R (R (R Z2590 u82 82) u98 98) u116 116),Z3692,Z5994⟩⟩,⟨⟨⟨Z187,(R (R Z6858 u104 104) u111 111),Z187,Z187⟩,(R u91 Z1425 91),Z2874,Z4327⟩,⟨⟨(R u80 Z608 80),(R (R Z7353 u34 34) u98 98),(R u80 Z608 80),(R u80 Z608 80)⟩,Z1659,Z3158,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R (R (R Z7807 u104 104) u110 110) u128 128),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,(R (R Z2168 u98 98) u110 110),Z3449,Z5376⟩,⟨Z1182,(R u52 Z2654 52),Z3763,(R (R Z6254 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6557 u34 34) u98 98),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1236,Z2753,Z3881⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z7010 u104 104) u110 110),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1509,(R u121 Z2939 121),Z4472⟩,⟨⟨Z677,(R (R (R Z7651 u34 34) u98 98) u128 128),Z677,Z677⟩,(R u108 Z1853 108),(R (R Z3262 u111 111) u128 128),(R (R Z4832 u8 8) u72 72)⟩,⟨(R (R Z1041 u82 82) u116 116),Z2276,Z3570,Z5616⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6721 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 (R u91 Z1295 91) 121),Z2824,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z471,(R (R Z7134 u34 34) u98 98),Z471,Z471⟩,Z1545,(R u121 Z2976 121),Z4588⟩,⟨⟨Z705,(R (R (R Z7736 u34 34) u98 98) u111 111),Z705,Z705⟩,(R u101 Z1898 101),Z3327,(R (R Z4898 u8 8) u72 72)⟩,⟨(R u21 Z1104 21),(R u57 Z2493 57),Z3644,Z5784⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1387 91),Z2862,Z4256⟩,⟨⟨Z560,(R (R (R Z7256 u34 34) u98 98) u128 128),Z560,Z560⟩,(R u91 Z1596 91),(R u57 Z3110 57),Z4716⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R (R Z7766 u34 34) u98 98),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,(R u101 Z1997 101),Z3385,Z5184⟩,⟨(R (R Z1146 u82 82) u85 85),Z2594,Z3713,Z6054⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6922 u34 34) u98 98),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1446,(R u52 Z2878 52),Z4347⟩,⟨⟨Z621,(R (R Z7359 u34 34) u98 98),Z621,Z621⟩,(R u101 (R u65 Z1698 65) 101),Z3173,(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z7817 u104 104) u128 128),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z2205 108),Z3491,Z5386⟩,⟨Z1194,(R u52 Z2658 52),Z3816,(R (R Z6456 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6562 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1245,(R Z2778 u38 38),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R Z326 u5 5),(R (R Z7015 u104 104) u128 128),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1513,(R u121 Z2943 121),Z4536⟩,⟨⟨Z681,(R Z7665 u104 104),Z681,Z681⟩,(R u37 Z1882 37),Z3269,(R (R Z4853 u8 8) u72 72)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u37 Z2291 37),Z3589,Z5747⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6754 u34 34) u98 98),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1345,Z2831,Z4084⟩,⟨⟨Z506,(R Z7140 u111 111),Z506,Z506⟩,Z1552,(R u121 Z2980 121),Z4636⟩,⟨⟨Z714,(R (R (R (R Z7742 u34 34) u98 98) u104 104) u110 110),Z714,Z714⟩,(R u101 Z1941 101),Z3351,(R (R Z4902 u8 8) u72 72)⟩,⟨(R u18 Z1108 18),Z2537,Z3661,Z5869⟩⟩,⟨⟨⟨Z149,(R (R Z6846 u34 34) u98 98),Z149,Z149⟩,(R u27 Z1396 27),(R u52 Z2866 52),Z4280⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z7267 u104 104) u111 111),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1621,(R u121 Z3136 121),Z4732⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z7771 u104 104) u111 111),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,(R (R Z2034 u8 8) u38 38),Z3432,Z5322⟩,⟨(R u21 Z1152 21),(R Z2641 u116 116),Z3746,(R Z6070 u104 104)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6980,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u21 Z1467 21),(R (R Z2907 u116 116) u128 128),Z4360⟩,⟨⟨(R Z642 u5 5),(R Z7365 u111 111),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1773,Z3193,(R (R Z4796 u8 8) u72 72)⟩,⟨Z989,(R u112 (R u108 Z2255 108) 112),Z3519,Z5431⟩,⟨Z1201,(R u52 Z2662 52),Z3822,(R (R Z6496 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6571 u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1251 u72 72),Z2794,(R (R Z4003 u8 8) u72 72)⟩,⟨⟨(R Z350 u72 72),(R (R Z7108 u34 34) u98 98),(R Z350 u72 72),(R Z350 u72 72)⟩,Z1524,(R u57 Z2951 57),Z4552⟩,⟨⟨Z691,(R (R (R Z7689 u34 34) u98 98) u104 104),Z691,Z691⟩,(R u101 Z1889 101),Z3277,(R (R Z4858 u8 8) u72 72)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z2348,Z3599,Z5751⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6819 u34 34) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1358 u82 82),Z2854,Z4128⟩,⟨⟨Z510,(R Z7232 u110 110),Z510,Z510⟩,(R u27 Z1565 27),(R u57 (R u27 Z3015 27) 57),Z4684⟩,⟨⟨Z739,(R (R (R (R Z7747 u34 34) u98 98) u104 104) u128 128),Z739,Z739⟩,(R u37 Z1962 37),Z3372,Z5083⟩,⟨(R u18 Z1113 18),(R u52 (R u18 Z2556 18) 52),Z3670,Z5954⟩⟩,⟨⟨⟨Z165,(R Z6851 u111 111),Z165,Z165⟩,(R u27 Z1402 27),(R u52 Z2870 52),Z4304⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z7333 u34 34) u98 98),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,(R u80 Z1640 80),(R u121 Z3143 121),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u18 Z896 18),(R Z7789 u111 111),(R u18 Z896 18),(R u18 Z896 18)⟩,(R u121 Z2109 121),Z3443,Z5337⟩,⟨(R u21 Z1164 21),(R u52 Z2649 52),Z3752,(R (R Z6131 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z6995 u34 34) u98 98) u110 110),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R Z1494 u85 85),(R (R (R Z2911 u104 104) u116 116) u128 128),Z4419⟩,⟨⟨Z654,(R Z7375 u104 104),Z654,Z654⟩,Z1813,(R (R Z3207 u110 110) u128 128),(R (R Z4801 u8 8) u72 72)⟩,⟨(R u52 Z1008 52),(R u112 (R u108 Z2261 108) 112),Z3525,Z5452⟩,⟨Z1223,(R u52 Z2666 52),Z3835,(R (R (R Z6537 u34 34) u98 98) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z6548 u34 34) u98 98) u110 110),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1231,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨⟨(R Z297 u72 72),(R Z7001 u104 104),(R Z297 u72 72),(R Z297 u72 72)⟩,Z1501,(R u121 Z2934 121),Z4460⟩,⟨⟨Z670,(R (R (R Z7647 u34 34) u98 98) u111 111),Z670,Z670⟩,Z1825,(R (R Z3258 u111 111) u128 128),(R (R Z4812 u8 8) u72 72)⟩,⟨(R (R Z1038 u82 82) u116 116),(R u112 (R u108 Z2267 108) 112),Z3563,Z5506⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6618 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 (R u27 Z1270 27) 57),Z2803,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1540,(R u121 Z2973 121),Z4580⟩,⟨⟨(R u80 Z699 80),(R (R (R Z7696 u34 34) u98 98) u128 128),(R u80 Z699 80),(R u80 Z699 80)⟩,(R u101 Z1894 101),Z3321,(R (R Z4890 u8 8) u72 72)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R Z2404 u48 48),Z3615,Z5776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6829 u34 34) u98 98),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1383 91),Z2859,Z4183⟩,⟨⟨(R u91 Z550 91),(R (R (R Z7252 u34 34) u98 98) u111 111),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1590 91),Z3052,Z4704⟩,⟨⟨(R u80 Z755 80),(R (R (R Z7760 u34 34) u98 98) u111 111),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u37 Z1973 37),Z3380,Z5123⟩,⟨Z1141,(R (R (R Z2591 u82 82) u98 98) u116 116),Z3694,(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6891 u34 34) u98 98),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1427 91),Z2875,Z4328⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R (R Z7354 u34 34) u98 98) u104 104),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,(R u37 (R u1 Z1672 1) 37),Z3160,(R (R Z4784 u8 8) u72 72)⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z7809 u104 104) u111 111),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,Z2170,Z3456,Z5378⟩,⟨Z1183,(R u52 Z2655 52),Z3810,(R (R Z6256 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6558 u34 34) u98 98),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1238,Z2771,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z7011 u104 104) u111 111),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1510,(R u121 Z2940 121),Z4500⟩,⟨⟨Z678,(R Z7652 u104 104),Z678,Z678⟩,(R (R (R Z1867 u98 98) u104 104) u116 116),Z3265,(R (R Z4834 u8 8) u72 72)⟩,⟨(R u21 Z1044 21),(R u37 Z2278 37),Z3572,Z5648⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z6722,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,(R u121 (R u91 Z1296 91) 121),Z2827,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z475,(R (R Z7135 u34 34) u98 98),Z475,Z475⟩,Z1546,(R u121 Z2977 121),Z4600⟩,⟨⟨(R u80 Z708 80),(R (R Z7738 u34 34) u98 98),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u101 Z1899 101),Z3337,(R (R Z4899 u8 8) u72 72)⟩,⟨(R u21 Z1105 21),(R u121 Z2516 121),Z3645,Z5788⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6842 u34 34) u98 98) u110 110),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u91 Z1392 91),Z2863,Z4264⟩,⟨⟨Z565,(R Z7257 u104 104),Z565,Z565⟩,(R u91 Z1597 91),(R u57 Z3112 57),Z4720⟩,⟨⟨(R u112 (R u80 Z810 80) 112),(R (R (R Z7767 u34 34) u98 98) u128 128),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,(R u101 Z2000 101),Z3386,Z5187⟩,⟨Z1148,(R u52 Z2600 52),Z3716,(R (R Z6062 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6924 u104 104),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1447,Z2879,Z4348⟩,⟨⟨Z634,(R (R Z7360 u34 34) u98 98),Z634,Z634⟩,(R u101 (R u65 Z1703 65) 101),Z3174,(R (R Z4793 u8 8) u72 72)⟩,⟨(R u91 Z971 91),(R Z2222 u111 111),Z3495,Z5404⟩,⟨(R Z1195 u85 85),(R u52 Z2659 52),Z3817,Z6458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6563 u34 34) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1248 u72 72),(R Z2779 u38 38),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨(R Z347 u72 72),(R (R Z7043 u34 34) u98 98),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1515,(R u121 Z2945 121),Z4540⟩,⟨⟨Z688,(R (R Z7673 u110 110) u111 111),Z688,Z688⟩,(R u37 Z1883 37),Z3271,(R (R Z4855 u8 8) u72 72)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u101 Z2320 101),Z3591,Z5748⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6769 u34 34) u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1354 u82 82),Z2837,Z4100⟩,⟨⟨Z507,(R (R Z7178 u34 34) u98 98),Z507,Z507⟩,(R u27 Z1559 27),(R u121 Z2981 121),Z4676⟩,⟨⟨(R Z722 u110 110),(R (R (R (R Z7743 u34 34) u98 98) u104 104) u111 111),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u37 Z1959 37),Z3352,(R (R Z4903 u8 8) u72 72)⟩,⟨Z1109,Z2541,Z3663,Z5870⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z6847 u34 34) u98 98) u128 128),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u27 Z1397 27),Z2867,Z4292⟩,⟨⟨(R Z589 u44 44),(R Z7269 u104 104),(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1627 u16 16),(R u121 Z3137 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u65 Z872 65),(R Z7773 u104 104),(R u65 Z872 65),(R u65 Z872 65)⟩,(R (R (R Z2035 u8 8) u38 38) u48 48),Z3433,Z5324⟩,⟨Z1158,(R Z2642 u116 116),Z3747,(R Z6082 u111 111)⟩⟩,⟨⟨⟨Z247,(R (R Z6982 u34 34) u98 98),Z247,Z247⟩,Z1470,(R (R Z2908 u104 104) u116 116),Z4368⟩,⟨⟨(R Z643 u5 5),(R (R Z7371 u104 104) u110 110),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1787,Z3202,(R (R Z4797 u8 8) u72 72)⟩,⟨(R u18 Z1001 18),(R u108 Z2257 108),Z3521,Z5432⟩,⟨Z1202,(R u52 Z2663 52),Z3823,Z6498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6578 u110 110),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1252 u72 72),Z2797,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z352,(R Z7110 u104 104),Z352,Z352⟩,Z1526,(R u57 Z2952 57),Z4556⟩,⟨⟨(R Z692 u16 16),(R (R (R Z7691 u34 34) u98 98) u110 110),(R Z692 u16 16),(R Z692 u16 16)⟩,(R u101 Z1890 101),Z3279,(R (R Z4862 u8 8) u72 72)⟩,⟨(R u21 Z1097 21),(R (R Z2350 u38 38) u48 48),Z3603,Z5752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6820,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1377 27),Z2855,Z4131⟩,⟨⟨Z511,(R (R Z7238 u34 34) u98 98),Z511,Z511⟩,(R u27 Z1570 27),(R u121 (R u91 Z3029 91) 121),Z4688⟩,⟨⟨Z740,(R (R (R (R Z7754 u34 34) u98 98) u110 110) u111 111),Z740,Z740⟩,(R u37 Z1969 37),Z3373,Z5084⟩,⟨(R u18 Z1114 18),(R u18 Z2559 18),Z3689,Z5966⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6853,(R Z166 u8 8),(R Z166 u8 8)⟩,(R u91 Z1422 91),(R u52 Z2871 52),Z4308⟩,⟨⟨(R u80 Z602 80),(R Z7335 u104 104),(R u80 Z602 80),(R u80 Z602 80)⟩,(R u80 Z1646 80),(R u121 Z3144 121),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨(R u18 Z898 18),(R (R (R Z7803 u104 104) u110 110) u111 111),(R u18 Z898 18),(R u18 Z898 18)⟩,Z2117,Z3445,Z5338⟩,⟨Z1173,(R u52 Z2650 52),Z3754,(R Z6138 u104 104)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R (R Z6996 u34 34) u98 98) u111 111),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R Z1495 u85 85),(R u57 Z2929 57),Z4428⟩,⟨⟨Z665,(R (R Z7633 u34 34) u98 98),Z665,Z665⟩,Z1814,(R (R Z3208 u110 110) u128 128),(R (R Z4802 u8 8) u72 72)⟩,⟨Z1021,(R u112 (R u108 Z2262 108) 112),Z3539,Z5461⟩,⟨(R Z1224 u8 8),(R u52 Z2667 52),Z3841,(R (R (R Z6538 u34 34) u98 98) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z6550 u34 34) u98 98) u111 111),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1232,(R u101 Z2729 101),Z3873⟩,⟨⟨Z298,Z7007,Z298,Z298⟩,Z1504,(R u121 Z2935 121),Z4464⟩,⟨⟨Z671,(R (R Z7649 u34 34) u98 98),Z671,Z671⟩,(R u52 Z1828 52),(R Z3259 u128 128),(R (R Z4826 u8 8) u72 72)⟩,⟨(R (R Z1039 u82 82) u116 116),(R u112 (R u108 Z2268 108) 112),Z3564,Z5507⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6622 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 (R u91 Z1284 91) 121),Z2804,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z455,(R (R (R Z7131 u34 34) u98 98) u110 110),Z455,Z455⟩,Z1543,(R u121 Z2974 121),Z4584⟩,⟨⟨(R u80 Z700 80),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u80 Z700 80),(R u80 Z700 80)⟩,(R u101 Z1895 101),Z3325,(R (R Z4891 u8 8) u72 72)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R Z2406 u48 48),Z3620,Z5778⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6830,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1384 91),(R u52 Z2860 52),Z4196⟩,⟨⟨(R u91 Z555 91),(R (R Z7254 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1591 91),(R u108 Z3094 108),Z4708⟩,⟨⟨(R u80 Z758 80),(R (R (R Z7761 u34 34) u98 98) u111 111),(R u80 Z758 80),(R u80 Z758 80)⟩,(R u37 Z1974 37),Z3382,Z5179⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z2592 u82 82) u98 98),Z3696,(R Z6010 u111 111)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6892,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1428 91),(R u52 Z2876 52),Z4331⟩,⟨⟨(R u108 (R u80 Z610 80) 108),(R (R (R Z7356 u34 34) u98 98) u110 110),(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,(R u37 (R u1 Z1677 1) 37),Z3166,(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7810 u104 104) u111 111),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2193 u44 44),Z3488,Z5379⟩,⟨Z1184,(R u52 Z2656 52),Z3811,Z6450⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z6559 u34 34) u98 98),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1240,(R Z2776 u38 38),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z7013 u104 104),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1511,(R u121 Z2941 121),Z4516⟩,⟨⟨Z679,(R (R Z7661 u104 104) u110 110),Z679,Z679⟩,(R u37 Z1879 37),Z3266,(R (R Z4843 u8 8) u72 72)⟩,⟨(R u21 Z1051 21),(R u37 Z2281 37),Z3574,Z5671⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z6738 u34 34) u98 98),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R u18 Z1324 18),Z2829,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z478,(R (R (R Z7136 u34 34) u98 98) u128 128),Z478,Z478⟩,Z1547,(R u121 Z2978 121),Z4620⟩,⟨⟨(R u80 Z709 80),(R (R Z7739 u34 34) u98 98),(R u80 Z709 80),(R u80 Z709 80)⟩,(R u101 Z1901 101),Z3339,(R (R Z4900 u8 8) u72 72)⟩,⟨(R u18 Z1106 18),(R u121 Z2529 121),Z3647,Z5857⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6843 u34 34) u98 98) u111 111),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1393 91),(R u52 Z2864 52),Z4272⟩,⟨⟨Z567,(R Z7259 u110 110),Z567,Z567⟩,(R u91 Z1598 91),(R u57 Z3124 57),Z4724⟩,⟨⟨(R u112 (R u80 Z816 80) 112),(R (R (R Z7768 u34 34) u98 98) u128 128),(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,(R (R Z2032 u38 38) u48 48),Z3390,Z5313⟩,⟨(R u21 Z1150 21),Z2632,Z3742,(R (R Z6064 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z6972 u34 34) u98 98),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u21 Z1455 21),Z2889,Z4352⟩,⟨⟨Z637,(R (R (R Z7361 u34 34) u98 98) u128 128),Z637,Z637⟩,(R u101 (R u65 Z1704 65) 101),Z3178,(R (R Z4794 u8 8) u72 72)⟩,⟨(R u91 Z977 91),(R u112 (R u108 Z2250 108) 112),Z3496,Z5405⟩,⟨(R Z1196 u85 85),(R u52 Z2660 52),Z3818,(R Z6462 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6564 u34 34) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1249,Z2790,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R Z348 u72 72),Z7050,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1518,Z2946,Z4544⟩,⟨⟨Z689,(R Z7676 u110 110),Z689,Z689⟩,(R u37 Z1885 37),Z3273,(R (R Z4856 u8 8) u72 72)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u101 Z2322 101),Z3595,Z5749⟩⟩,⟨⟨⟨Z88,Z6770,Z88,Z88⟩,(R Z1355 u82 82),Z2839,Z4116⟩,⟨⟨Z508,(R (R Z7228 u34 34) u98 98),Z508,Z508⟩,(R u27 Z1560 27),(R u121 Z2982 121),Z4679⟩,⟨⟨Z724,(R (R (R Z7745 u34 34) u98 98) u104 104),Z724,Z724⟩,(R u37 Z1960 37),Z3353,Z5020⟩,⟨Z1111,(R u18 Z2548 18),Z3666,Z5871⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6848 u104 104),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u27 Z1400 27),Z2868,Z4296⟩,⟨⟨Z593,(R Z7270 u104 104),Z593,Z593⟩,(R Z1629 u16 16),(R u121 Z3138 121),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z7774 u104 104),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,(R (R (R Z2037 u8 8) u38 38) u48 48),Z3437,Z5326⟩,⟨(R u21 Z1161 21),(R Z2644 u116 116),Z3749,(R (R Z6129 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z6992 u34 34) u98 98),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,Z1476,(R (R Z2909 u104 104) u128 128),Z4408⟩,⟨⟨Z647,(R (R Z7372 u104 104) u111 111),Z647,Z647⟩,Z1788,(R (R Z3205 u110 110) u128 128),(R (R Z4798 u8 8) u72 72)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R u108 Z2259 108),Z3522,Z5441⟩,⟨Z1206,(R u52 Z2664 52),Z3824,(R (R Z6534 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6582 u111 111),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1253 u72 72),Z2800,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨(R u1 Z411 1),(R (R Z7118 u34 34) u98 98),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1528,(R u57 Z2953 57),Z4568⟩,⟨⟨(R Z694 u16 16),(R (R (R Z7692 u34 34) u98 98) u111 111),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u101 Z1891 101),Z3282,(R (R Z4864 u8 8) u72 72)⟩,⟨(R u21 Z1098 21),(R (R Z2351 u38 38) u48 48),Z3604,Z5760⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6821 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1378 91),Z2856,Z4139⟩,⟨⟨(R u27 Z518 27),(R (R Z7248 u34 34) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1580 91),(R u121 (R u91 Z3038 91) 121),Z4692⟩,⟨⟨(R u80 Z751 80),(R (R (R Z7756 u34 34) u98 98) u110 110),(R u80 Z751 80),(R u80 Z751 80)⟩,(R u37 Z1970 37),Z3375,Z5085⟩,⟨Z1135,(R (R Z2588 u98 98) u116 116),Z3690,Z5982⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6854,(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1423 91),(R u52 Z2872 52),Z4312⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z7337 u110 110),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,(R u80 Z1649 80),(R u121 Z3149 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨(R u18 Z901 18),(R (R Z7805 u104 104) u110 110),(R u18 Z901 18),(R u18 Z901 18)⟩,(R Z2140 u44 44),Z3446,Z5339⟩,⟨Z1180,(R u52 Z2651 52),Z3756,(R (R Z6194 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z6998 u34 34) u98 98),(R Z294 u72 72),(R Z294 u72 72)⟩,(R Z1498 u85 85),(R u121 Z2931 121),Z4432⟩,⟨⟨Z666,(R (R Z7643 u34 34) u98 98),Z666,Z666⟩,Z1817,(R (R Z3210 u110 110) u128 128),(R (R Z4803 u8 8) u72 72)⟩,⟨Z1032,(R u108 Z2263 108),Z3545,Z5462⟩,⟨(R Z1225 u8 8),Z2700,Z3854,(R (R (R Z6539 u34 34) u98 98) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6552 u34 34) u98 98) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1234,(R u101 Z2732 101),Z3875⟩,⟨⟨Z300,(R Z7008 u128 128),Z300,Z300⟩,Z1507,(R u121 Z2938 121),Z4468⟩,⟨⟨Z676,(R (R Z7650 u34 34) u98 98),Z676,Z676⟩,(R u52 Z1837 52),(R (R Z3260 u111 111) u128 128),(R (R Z4828 u8 8) u72 72)⟩,⟨(R Z1040 u116 116),(R u108 Z2269 108),Z3569,Z5508⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z6626 u104 104) u128 128),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u121 (R u91 Z1293 91) 121),Z2805,(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z462,(R (R (R Z7132 u34 34) u98 98) u111 111),Z462,Z462⟩,Z1544,(R u121 Z2975 121),Z4587⟩,⟨⟨Z702,(R (R (R Z7735 u34 34) u98 98) u110 110),Z702,Z702⟩,(R u101 Z1896 101),Z3326,(R (R Z4892 u8 8) u72 72)⟩,⟨(R u21 Z1103 21),(R Z2407 u48 48),Z3642,Z5783⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6839 u34 34) u98 98),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u91 Z1385 91),Z2861,Z4212⟩,⟨⟨(R u91 Z557 91),(R (R Z7255 u34 34) u98 98),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1592 91),(R (R Z3100 u116 116) u128 128),Z4712⟩,⟨⟨(R u80 Z804 80),(R (R (R (R Z7762 u34 34) u98 98) u111 111) u128 128),(R u80 Z804 80),(R u80 Z804 80)⟩,(R u101 Z1996 101),Z3384,Z5183⟩,⟨(R Z1145 u85 85),(R (R (R Z2593 u82 82) u98 98) u116 116),Z3708,Z6038⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6907 u34 34) u98 98),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u91 Z1429 91),(R u52 Z2877 52),Z4336⟩,⟨⟨Z618,(R (R (R Z7357 u34 34) u98 98) u111 111),Z618,Z618⟩,(R u37 (R u1 Z1678 1) 37),Z3172,(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R Z7815 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2194 u44 44),Z3489,Z5381⟩,⟨Z1193,(R u52 Z2657 52),Z3814,(R (R Z6454 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6560 u34 34) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1242,(R Z2777 u38 38),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z7014 u104 104),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1512,(R u121 Z2942 121),Z4532⟩,⟨⟨Z680,(R (R Z7662 u104 104) u111 111),Z680,Z680⟩,(R u37 Z1880 37),Z3268,(R (R Z4845 u8 8) u72 72)⟩,⟨(R u21 Z1057 21),(R u37 Z2285 37),Z3575,Z5716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6743 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1330,Z2830,Z4064⟩,⟨⟨Z480,(R Z7137 u104 104),Z480,Z480⟩,Z1548,(R u121 Z2979 121),Z4628⟩,⟨⟨(R u80 Z711 80),(R (R (R Z7740 u34 34) u98 98) u128 128),(R u80 Z711 80),(R u80 Z711 80)⟩,(R u101 Z1904 101),Z3341,(R (R Z4901 u8 8) u72 72)⟩,⟨(R u18 Z1107 18),(R u121 Z2532 121),Z3649,Z5858⟩⟩,⟨⟨⟨Z141,(R (R Z6845 u34 34) u98 98),Z141,Z141⟩,(R u27 Z1395 27),(R u52 Z2865 52),Z4276⟩,⟨⟨Z579,(R (R Z7266 u104 104) u110 110),Z579,Z579⟩,Z1606,(R u121 Z3132 121),Z4728⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R (R Z7770 u104 104) u110 110),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,(R (R (R Z2033 u8 8) u38 38) u48 48),Z3415,Z5316⟩,⟨(R u21 Z1151 21),Z2639,Z3743,Z6066⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6974 u104 104),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R u21 Z1461 21),(R (R (R Z2906 u104 104) u116 116) u128 128),Z4356⟩,⟨⟨(R Z640 u5 5),(R Z7362 u104 104),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1765,Z3180,(R (R Z4795 u8 8) u72 72)⟩,⟨(R u91 Z980 91),(R u112 (R u108 Z2254 108) 112),Z3517,Z5412⟩,⟨(R Z1200 u85 85),(R u52 Z2661 52),Z3820,(R (R Z6494 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6570 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1250 u72 72),Z2792,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R Z349 u72 72),(R (R Z7058 u34 34) u98 98),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1521,(R u57 Z2949 57),Z4548⟩,⟨⟨Z690,(R (R Z7688 u34 34) u98 98),Z690,Z690⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3275,(R (R Z4857 u8 8) u72 72)⟩,⟨Z1095,(R (R Z2325 u110 110) u111 111),Z3596,Z5750⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6771 u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1357 u82 82),Z2853,Z4127⟩,⟨⟨Z509,(R Z7230 u104 104),Z509,Z509⟩,(R u27 Z1564 27),Z2999,Z4680⟩,⟨⟨Z737,(R (R (R Z7746 u34 34) u98 98) u104 104),Z737,Z737⟩,(R u37 Z1961 37),Z3359,Z5075⟩,⟨(R u18 Z1112 18),(R u52 (R u18 Z2554 18) 52),Z3668,Z5872⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6850 u110 110),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u27 Z1401 27),Z2869,Z4300⟩,⟨⟨(R u80 Z596 80),(R (R Z7271 u104 104) u128 128),(R u80 Z596 80),(R u80 Z596 80)⟩,(R u80 Z1635 80),(R u121 Z3142 121),(R (R Z4758 u8 8) u72 72)⟩,⟨⟨(R u18 Z894 18),(R (R Z7775 u104 104) u128 128),(R u18 Z894 18),(R u18 Z894 18)⟩,(R u57 Z2067 57),Z3441,Z5334⟩,⟨(R u21 Z1163 21),(R u52 Z2648 52),Z3750,(R (R Z6130 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z6993 u34 34) u98 98) u104 104),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,Z1483,(R (R (R Z2910 u104 104) u116 116) u128 128),Z4412⟩,⟨⟨Z648,(R Z7374 u104 104),Z648,Z648⟩,Z1812,(R Z3206 u128 128),(R (R Z4800 u8 8) u72 72)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R u112 (R u108 Z2260 108) 112),Z3524,Z5443⟩,⟨(R Z1222 u8 8),(R u52 Z2665 52),Z3825,(R (R Z6536 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6598 u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 (R u27 Z1258 27) 57),Z2801,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),Z7119,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1533,(R u57 Z2955 57),Z4572⟩,⟨⟨(R Z695 u16 16),(R (R Z7694 u34 34) u98 98),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u101 Z1892 101),Z3317,(R (R Z4872 u8 8) u72 72)⟩,⟨(R u21 Z1099 21),(R (R Z2353 u38 38) u48 48),Z3613,Z5767⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6823 u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1379 91),Z2857,Z4148⟩,⟨⟨(R u27 Z522 27),(R (R (R Z7249 u34 34) u98 98) u104 104),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1584 91),(R u121 (R u91 Z3040 91) 121),Z4696⟩,⟨⟨(R u80 Z752 80),(R (R (R Z7757 u34 34) u98 98) u110 110),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u37 Z1971 37),Z3376,Z5089⟩,⟨Z1136,(R (R Z2589 u82 82) u116 116),Z3691,(R (R Z5990 u34 34) u98 98)⟩⟩,⟨⟨⟨Z183,(R Z6855 u128 128),Z183,Z183⟩,(R u91 Z1424 91),Z2873,Z4320⟩,⟨⟨(R u108 Z606 108),(R (R Z7343 u34 34) u98 98),(R u108 Z606 108),(R u108 Z606 108)⟩,(R Z1654 u128 128),(R u121 Z3150 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R (R Z7806 u104 104) u110 110),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,(R (R Z2141 u34 34) u44 44),Z3447,Z5348⟩,⟨Z1181,(R u52 Z2652 52),Z3757,(R (R Z6196 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z6999 u34 34) u98 98),(R Z295 u72 72),(R Z295 u72 72)⟩,(R Z1499 u85 85),(R u121 Z2932 121),Z4448⟩,⟨⟨Z668,(R (R (R Z7644 u34 34) u98 98) u104 104),Z668,Z668⟩,Z1818,Z3211,(R (R Z4807 u8 8) u72 72)⟩,⟨(R Z1036 u82 82),(R u108 Z2265 108),Z3546,Z5463⟩,⟨(R Z1227 u8 8),(R u37 Z2703 37),Z3861,(R (R (R Z6540 u34 34) u98 98) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17745 ok17745)
