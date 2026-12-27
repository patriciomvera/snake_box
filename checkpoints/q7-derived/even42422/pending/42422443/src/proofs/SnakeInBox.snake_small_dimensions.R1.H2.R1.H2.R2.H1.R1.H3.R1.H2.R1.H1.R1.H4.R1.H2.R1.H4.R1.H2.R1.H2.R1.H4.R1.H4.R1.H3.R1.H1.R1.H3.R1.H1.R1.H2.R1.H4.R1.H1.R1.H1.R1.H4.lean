import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32819 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 8486285986010308657180) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 891811143516471332) (lf 1728707) (lf 1728707)) (node (lf 7315726385) (lf 8117306064141126238228) (lf 7315726385) (lf 7315726385))) (node (node (lf 10403111059) (lf 878297595452440606) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 9150611973642008690728) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184283796) (lf 1071984266676387944) (lf 134155184283796) (lf 134155184283796)) (node (lf 141303956283625) (lf 129752707727386) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120407060603027) (lf 878307492533633076) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557072917) (lf 1117019164847833190) (lf 3557072917) (lf 3557072917)) (node (lf 141302345490593) (lf 792710504794947596) (lf 141302345490593) (lf 141302345490593)) (node (lf 8658083961) (lf 96768029491236) (lf 8658083961) (lf 8658083961))) (node (node (lf 122608365592731) (lf 136354475827320) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362559517) (lf 9529876494) (lf 4362559517) (lf 4362559517)) (node (lf 136904835915977) (lf 8191075022739054264334) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522857) (lf 17180917828) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786378440740) (lf 9297996768450533867548) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15570903238) (lf 990888681219186736) (lf 15570903238) (lf 15570903238)) (node (lf 2007251) (lf 120956211920916) (lf 2007251) (lf 2007251))) (node (node (lf 117108525703317) (lf 878296496611885096) (lf 117108525703317) (lf 117108525703317)) (node (lf 131404458762415) (lf 1035937877001551916) (lf 131404458762415) (lf 131404458762415)) (node (lf 8255135771) (lf 8190993956846249820172) (lf 8255135771) (lf 8255135771)) (node (lf 17114816747) (lf 738678304382681120) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129237069845) (lf 123158390063162) (lf 51129237069845) (lf 51129237069845)) (node (lf 93696104730989123072213014) (lf 135799215906830) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930430971973) (lf 8117459182130410602508) (lf 59930430971973) (lf 59930430971973)) (node (lf 141303956119745) (lf 130852890460196) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 4362346521) (lf 1135043454868357240) (lf 4362346521) (lf 4362346521)) (node (lf 8389042205) (lf 98416223354900) (lf 8389042205) (lf 8389042205)) (node (lf 16040960235) (lf 8191147080333092323342) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 130856648556636) (lf 3522871) (lf 3522871)))) (node (node (node (lf 3020136461) (lf 711654512359882780) (lf 3020136461) (lf 3020136461)) (node (lf 128105521225897) (lf 1144037461124431900) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925339) (lf 120958292295748) (lf 1925339) (lf 1925339)) (node (lf 8121131093) (lf 8781713109969049321492) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 4362477615) (lf 9297996781644673400884) (lf 4362477615) (lf 4362477615)) (node (lf 12839492372788973043740) (lf 5903651734897633214476) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 891800691847757856) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682651) (lf 1026927930309902400) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515577) (lf 1112479277309526028) (lf 1515577) (lf 1515577)) (node (lf 1099008066820260004) (lf 8781650055176219508748) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244301) (lf 990888681219326000) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062808) (lf 9150296715071022415900) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575611) (lf 1112485875318915098) (lf 12953575611) (lf 12953575611)) (node (lf 130307497500845) (lf 130851414065166) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162439) (lf 9445795942803289505896) (lf 3162439) (lf 3162439)))) (node (node (node (lf 3288457229) (lf 954848892238331932) (lf 3288457229) (lf 3288457229)) (node (lf 7315267629) (lf 9150359772062875484200) (lf 7315267629) (lf 7315267629)) (node (lf 5839151123) (lf 16577790056) (lf 5839151123) (lf 5839151123)) (node (lf 16443547829) (lf 96767358402586) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416458905) (lf 878300895061114926) (lf 12416458905) (lf 12416458905)) (node (lf 864788446912544936) (lf 8486529196882861523002) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825364418591) (lf 8117288045344570212364) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 140748226822176) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52229017165839) (lf 123159530528852) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526425) (lf 1112519959240359948) (lf 12953526425) (lf 12953526425)) (node (lf 9076870068535266164902) (lf 8781316789903305113614) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162395) (lf 8707854091473201627184) (lf 3162395) (lf 3162395))) (node (node (lf 99517145063587) (lf 6862963500321660567580) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744817) (lf 792721498770374688) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144045712696983758) (lf 8117261028144852451348) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 6862999529118679597084) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259480481796) (lf 999897534573559844) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1056873) (lf 7305703368091958116372) (lf 1056873) (lf 1056873))) (node (node (lf 29139004497941) (lf 878307491057238046) (lf 29139004497941) (lf 29139004497941)) (node (lf 129753983254668) (lf 7084360466799689891884) (lf 129753983254668) (lf 129753983254668)) (node (lf 118211661586583) (lf 1153052355081388083) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 8560280126788628873242) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6862900449933387776138) (lf 123158390014004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 134702322458773) (lf 1135030265761988694) (lf 134702322458773) (lf 134702322458773)) (node (lf 1153045214564941984) (lf 8191147079233580695564) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926889590849) (lf 8781442902787499622436) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8191075032088930599054) (lf 139653010710654) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389091381) (lf 1044933529370951694) (lf 8389091381) (lf 8389091381)) (node (lf 136904835899561) (lf 6493992582353198022670) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260715) (lf 1153042459476590660) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 774702708119928856) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 1026930676673052700) (lf 11342766245) (lf 11342766245)) (node (lf 181426532859970) (lf 999897535378866224) (lf 181426532859970) (lf 181426532859970)) (node (lf 2023635) (lf 140747421515796) (lf 2023635) (lf 2023635))) (node (node (lf 954848893111279762) (lf 878307491728326696) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 855780697969049742) (lf 1135030262943416364) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832853147) (lf 9445372553860781031436) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 8560027928508030550048) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143888187405) (lf 1116994971498381370) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515671) (lf 135805658841139) (lf 1515671) (lf 1515671)) (node (lf 64328208785445) (lf 120955675049996) (lf 64328208785445) (lf 64328208785445)) (node (lf 1157564758855778496) (lf 8781641061171104284708) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123705863954589) (lf 1144052853146370172) (lf 123705863954589) (lf 123705863954589)) (node (lf 11658900732827557789724) (lf 1044933529773604884) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16846282987) (lf 891790796243107854) (lf 16846282987) (lf 16846282987)) (node (lf 3326269) (lf 130857722298476) (lf 3326269) (lf 3326269)))) (node (node (node (lf 112161729912970) (lf 774704907143184412) (lf 112161729912970) (lf 112161729912970)) (node (lf 3959808045) (lf 9371972895929856196636) (lf 3959808045) (lf 3959808045)) (node (lf 15906611405) (lf 135805256138820) (lf 15906611405) (lf 15906611405)) (node (lf 8389566517) (lf 87971265249306) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 878307491996762156) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 9150449850652492824628) (lf 3288703017) (lf 3288703017)) (node (lf 139103322218709) (lf 7305604284502109274124) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975724) (lf 1062937480237973536) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88521223348365) (lf 1135012668542779456) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639541) (lf 135799081828364) (lf 8120639541) (lf 8120639541)) (node (lf 108203214782563847118798886) (lf 9445777877827245113356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 1071953475719954480) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 6862945485923151052828) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 990876586591281178) (lf 12819325103) (lf 12819325103)) (node (lf 1067481769849749676) (lf 8781641049076476379150) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3260747))) (node (node (node (lf 401423) (lf 123158389817372) (lf 401423) (lf 401423)) (node (lf 368653) (lf 1008908582387138600) (lf 368653) (lf 368653)) (node (lf 14430134419) (lf 16577839214) (lf 14430134419) (lf 14430134419)) (node (lf 1040503) (lf 8781442897289941483546) (lf 1040503) (lf 1040503))) (node (node (lf 50031738724379) (lf 954870335063883822) (lf 50031738724379) (lf 50031738724379)) (node (lf 105564995961000) (lf 123158725656640) (lf 105564995961000) (lf 105564995961000)) (node (lf 123710025162911) (lf 8781370831999322030092) (lf 123710025162911) (lf 123710025162911)) (node (lf 140204578824383) (lf 8781641058972081029152) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88521357615247) (lf 1117009268907638868) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622809) (lf 806225706689396750) (lf 16711622809) (lf 16711622809)) (node (lf 66527500755045) (lf 6493947546356924235790) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293467) (lf 8707908134668730171440) (lf 3293467) (lf 3293467))) (node (node (lf 125906229436579) (lf 7895981168451274506268) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 135800424005664) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144045712428351662) (lf 6051252713483388846100) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3424615)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1035923583082487970) (lf 1008905283046899740) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1468229558381068294) (lf 1071955128611618852) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 13577380159482921549872) (lf 8781442893991406600212) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 83417800140907063963435012) (lf 123158389833758) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 7084387488397454164012) (lf 7449485359) (lf 7449485359)) (node (lf 1108003719927611542) (lf 5682236762817187397644) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523849851) (lf 8707863086577828479002) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618172539877081226) (lf 1116999922052169780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1098977826827436180) (lf 1135032465456332900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504023779) (lf 891789696731480076) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002337) (lf 1071946878650187812) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191210140077751713934) (lf 1117018065000661092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362510381) (lf 693635709898276884) (lf 4362510381) (lf 4362510381)) (node (lf 1117020816129196200) (lf 8560027918612425900046) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440943) (lf 1071984262045827140) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1638552) (lf 954870333587488792) (lf 1638552) (lf 1638552)) (node (lf 15637749927) (lf 1008922875233206300) (lf 15637749927) (lf 15637749927)) (node (lf 1925325) (lf 1062947930162167856) (lf 1925325) (lf 1925325)) (node (lf 2056371) (lf 9445723839029763080212) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1026927928699289640) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715618958) (lf 1008905284254859310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569883) (lf 6493920523659648335884) (lf 14698569883) (lf 14698569883)) (node (lf 8658067565) (lf 792721499911225376) (lf 8658067565) (lf 8658067565))) (node (node (lf 51129505521677) (lf 1144016569262653498) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466519) (lf 806225706555179020) (lf 1466519) (lf 1466519)) (node (lf 128108474425509) (lf 130851279847436) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260675) (lf 8707908128071660404772) (lf 3260675) (lf 3260675))) (node (node (lf 106113677893785) (lf 6198817663272125448220) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 1071938082557026324) (lf 4362592303) (lf 4362592303)) (node (lf 8389501029) (lf 1062927584633323534) (lf 8389501029) (lf 8389501029)) (node (lf 3522881) (lf 8707908158857985982556) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1215997190170861574) (lf 810733704162213916) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1342130966160048162) (lf 9372080982320913285148) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 16040714439) (lf 135805658841156) (lf 16040714439) (lf 16040714439)) (node (lf 16980582645) (lf 8781370839695903424538) (lf 16980582645) (lf 16980582645))) (node (node (lf 1261038684137005078) (lf 1026915282369413164) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362477609) (lf 9298113875234985246772) (lf 4362477609) (lf 4362477609)) (node (lf 139103053717661) (lf 8559982881516640485388) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609204256988) (lf 8117459193125526880288) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 720662262378037388) (lf 116561655005251) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3825541145) (lf 9396215820) (lf 3825541145) (lf 3825541145)) (node (lf 131407277777095) (lf 5682263785514463297550) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178773) (lf 120958090969136) (lf 3178773) (lf 3178773))) (node (node (lf 29140078370853) (lf 1008898685977034780) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1062947928685772826) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 8707908115977032499214) (lf 1957999) (lf 1957999)) (lf 3359063))) (node (node (node (lf 1225005489071439884) (lf 1116978478823964700) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 3288702989) (lf 9297996775047603634216) (lf 3288702989) (lf 3288702989)) (node (lf 51132995510293) (lf 1153042462899437660) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089207) (lf 999883785980379162) (lf 2089207) (lf 2089207))) (node (node (lf 10404368998033204142098) (lf 1026916381881040942) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 483379) (lf 1144037463540351040) (lf 483379) (lf 483379)) (node (lf 9371954918371161194702) (lf 7305649320498383061004) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106302) (lf 8707908125872637149216) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606352326807) (lf 1026938372113596502) (lf 122606352326807) (lf 122606352326807)) (node (lf 483355) (lf 720654009127665678) (lf 483355) (lf 483355)) (node (lf 66527500754985) (lf 8191048001141289992206) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178789) (lf 990900775847247940) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 9297933718055750565916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119008) (lf 1112510064977739808) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449976881) (lf 87970862596116) (lf 7449976881) (lf 7449976881)) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 900822190524940316) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035941177416278210) (lf 891811144321777712) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 111830139851395718072385586) (lf 1044916484390289428) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86321931657363) (lf 1116999920575774750) (lf 86321931657363) (lf 86321931657363)) (node (lf 91277957943850287122137102) (lf 1008911881190506540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6376104027) (lf 639588117464072204) (lf 6376104027) (lf 6376104027)) (node (lf 17114833147) (lf 8781713113267584204826) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214830107) (lf 878307492936286266) (lf 2214830107) (lf 2214830107)) (node (lf 516147) (lf 9150621013826612281444) (lf 516147) (lf 516147)) (node (lf 15772442787) (lf 1062926485121695756) (lf 15772442787) (lf 15772442787)) (node (lf 141304358772929) (lf 120957285662756) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 35736342749209) (lf 1144039662764933220) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389140525) (lf 806234503185203220) (lf 8389140525) (lf 8389140525)) (node (lf 893035) (lf 792711604306575374) (lf 893035) (lf 893035)) (node (lf 3359031) (lf 122059079008326) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155211) (lf 1035935126880305176) (lf 1155211) (lf 1155211)) (node (lf 12416524453) (lf 1008923974744850460) (lf 12416524453) (lf 12416524453)) (node (lf 1925327) (lf 1153057306105086000) (lf 1925327) (lf 1925327)) (node (lf 9224480056518695862450) (lf 9445732846229017837588) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838725143) (lf 1144021519011135528) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622125) (lf 9150611976940543574062) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725718556701) (lf 8117234002149041668108) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 8191147090228696973344) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241361941) (lf 963877535526600768) (lf 6241361941) (lf 6241361941)) (node (lf 1368215) (lf 1112473779751305228) (lf 1368215) (lf 1368215)) (node (lf 134706081079461) (lf 8707854071681992327180) (lf 134706081079461) (lf 134706081079461)) (node (lf 3514795) (lf 9445795905419894161444) (lf 3514795) (lf 3514795))) (node (node (lf 864779649745649816) (lf 900806797361922076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4228341791) (lf 806234503587856410) (lf 4228341791) (lf 4228341791)) (node (lf 13429788191944845590572) (lf 120955809267726) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227973) (lf 8707908159957497610334) (lf 3227973) (lf 3227973)))) (node (node (node (lf 113261375774858) (lf 864776899690758172) (lf 113261375774858) (lf 113261375774858)) (node (lf 1417261) (lf 1117015863494377502) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 1062958375723958342) (lf 16040714383) (lf 16040714383)) (node (lf 16980549861) (lf 8781388854094412939290) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 1116999921515298860) (lf 10805780631) (lf 10805780631)) (node (lf 97318524526761) (lf 9150449853951027707962) (lf 97318524526761) (lf 97318524526761)) (node (lf 9298167940976811278492) (lf 6051252709085342334988) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634747966) (lf 122056528871456) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 990879889489035404) (lf 136352864755832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12416622761) (lf 1112511163147206668) (lf 12416622761) (lf 12416622761)) (node (lf 131407143297191) (lf 81373390077966) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408153) (lf 130853695766576) (lf 3408153) (lf 3408153))) (node (node (lf 88253503491431971867082756) (lf 9297915703657241051164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8657575985) (lf 1112519960179884058) (lf 8657575985) (lf 8657575985)) (node (lf 69826438291503) (lf 9445804900524521013262) (lf 69826438291503) (lf 69826438291503)) (lf 3293533))) (node (node (node (lf 82814444134824463330082835) (lf 1144000076588236828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234829) (lf 1008922876038512680) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 1112518865231642718) (lf 134155184283858) (lf 134155184283858)) (node (lf 13872528070710259515496) (lf 9445624763136495632410) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 87421711769747) (lf 1135014320159031342) (lf 87421711769747) (lf 87421711769747)) (node (lf 1532083) (lf 1026937276695609428) (lf 1532083) (lf 1532083)) (node (lf 9371954918370892693662) (lf 8560027917512914272268) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2105473) (lf 9445795903220870905888) (lf 2105473) (lf 2105473))) (node (node (lf 87421577519247) (lf 125359359090788) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998078618) (lf 792711603165724686) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8121032745) (lf 6493974567954688507918) (lf 8121032745) (lf 8121032745)) (node (lf 3375401) (lf 14898937924) (lf 3375401) (lf 3375401))) (node (node (lf 1026919682631049378) (lf 7822203199355556839452) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 1071944679626792992) (lf 1597507) (lf 1597507)) (node (lf 8657952817) (lf 8781370836397368541204) (lf 8657952817) (lf 8657952817)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 6912598055) (lf 9150368772665060474908) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 12013830180) (lf 1859779) (lf 1859779)) (node (lf 1056877) (lf 8707601874500905631764) (lf 1056877) (lf 1056877))) (node (node (lf 14161240211) (lf 878300893987373086) (lf 14161240211) (lf 14161240211)) (node (lf 96768634421388) (lf 9150620980841263448104) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 1112519965414375528) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 130852219371546) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008776339) (lf 109964250480692) (lf 102815008776339) (lf 102815008776339)) (node (lf 7852171301) (lf 1035951073825439828) (lf 7852171301) (lf 7852171301)) (node (lf 141302345474209) (lf 7305703363693911605260) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023808577) (lf 8117360116132747804708) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606218043535) (lf 138553498624124) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140539) (lf 12013649934) (lf 8389140539) (lf 8389140539)) (node (lf 136904835915945) (lf 8560009904213916385294) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162411) (lf 1044956066809086020) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 15033524291) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848227366) (lf 7822284264148849655836) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 745539) (lf 990890336124108848) (lf 745539) (lf 745539)) (node (lf 2007219) (lf 127553281785876) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 878297596123529256) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403519221903) (lf 1117002670294368300) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967087323) (lf 8559928838321111941132) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 7305649331493499338784) (lf 17114816731) (lf 17114816731))) (node (node (lf 1946378253) (lf 1026922978950807610) (lf 1946378253) (lf 1946378253)) (node (lf 1515699) (lf 135800021213210) (lf 1515699) (lf 1515699)) (node (lf 59930430971941) (lf 8560181039900245147660) (lf 59930430971941) (lf 59930430971941)) (node (lf 1157564759124410592) (lf 140748495257636) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10625612834976808796184) (lf 1135043458626453624) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8388976669) (lf 891811142442729492) (lf 8388976669) (lf 8388976669)) (node (lf 15906726115) (lf 8560081961807954444302) (lf 15906726115) (lf 15906726115)) (node (lf 3178813) (lf 140752253354076) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1206988891270258692) (lf 878288799225069596) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15637815465) (lf 8486529180390187106332) (lf 15637815465) (lf 15637815465)) (node (lf 1794187) (lf 135804450734148) (lf 1794187) (lf 1794187)) (node (lf 8121131061) (lf 9445804903823055896596) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 837764098019508268) (lf 14429642899) (lf 14429642899)) (node (lf 4362477615) (lf 7822284277342989189172) (lf 4362477615) (lf 4362477615)) (node (lf 1567320846287667228) (lf 6051225687487578062860) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224653533) (lf 10737975328) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 1035935129564659776) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543157) (lf 806241099718197260) (lf 4362543157) (lf 4362543157)) (node (lf 1099008067021611172) (lf 9445732841830971326476) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3260685) (lf 999895880608284720) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 9297870667660967264284) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 98416626008090) (lf 12953575599) (lf 12953575599)) (node (lf 139104127393965) (lf 140747018862606) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211591) (lf 9445804950002544263272) (lf 3211591) (lf 3211591)))) (node (node (node (lf 122893) (lf 954870333855924252) (lf 122893) (lf 122893)) (node (lf 368677) (lf 7084333443002902364200) (lf 368677) (lf 368677)) (node (lf 14430150867) (lf 15839158380) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 8117360110635189665818) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635278484) (lf 878304193596047406) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864788446912544936) (lf 9150611983537613340730) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025195735) (lf 8191075021639542636556) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358887615) (lf 8191345248612301635616) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 17044242358287) (lf 123159530987604) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711688377) (lf 1153019920293822476) (lf 16711688377) (lf 16711688377)) (node (lf 9076870067985174806694) (lf 9445399576558056931342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195163) (lf 8781641067768174051376) (lf 3195163) (lf 3195163))) (node (node (lf 125905424130211) (lf 7084324429206577840156) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744801) (lf 792721503333777440) (lf 141300197744801) (lf 141300197744801)) (node (lf 1144045712696983726) (lf 8559982885914686996500) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 7084360458003596869660) (lf 11745419427) (lf 11745419427)) (node (lf 11953940565910645915652) (lf 1112511164757819428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8657903665) (lf 96766955749396) (lf 8657903665) (lf 8657903665))) (node (node (lf 46731190542357) (lf 109964250300446) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062946280693858444) (lf 1008905284120641580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609976533143) (lf 1153052358504087662) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933496) (lf 8707854079378573721626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043492070650799079562) (lf 1026919680415924276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 828761849185206420) (lf 9150621006130030886998) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140752589668512) (lf 8560081960708442816524) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067521) (lf 891802890871013412) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627843104918) (lf 1035953267949748324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3959791645) (lf 1112516660839645198) (lf 3959791645) (lf 3959791645)) (node (lf 128108474212521) (lf 738668408778031118) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309867) (lf 1044957166320730180) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 878297595049787416) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 1035937875927810076) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695949) (lf 1112511165563125808) (lf 1695949) (lf 1695949)) (node (lf 2023603) (lf 8191345242015231868948) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250813074) (lf 954870334661230632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1071961176731410598) (lf 1144037462198173740) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 5682263784414951669772) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 8707601881097975398432) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214830101) (lf 1116999922454822970) (lf 2214830101) (lf 2214830101)) (node (lf 2023609) (lf 806222408020246540) (lf 2023609) (lf 2023609)) (node (lf 107598678076773038304280644) (lf 122055186694156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1157563659344150720) (lf 9445723847825856102436) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 106113677910169) (lf 1144052856904466556) (lf 106113677910169) (lf 106113677910169)) (node (lf 11658900736126092673052) (lf 1112516661242298388) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1941613) (lf 9530015758) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 8560289170271767347292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918828892453707914) (lf 878296495806578716) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7181131821) (lf 9150620974244193681436) (lf 7181131821) (lf 7181131821)) (node (lf 14832738445) (lf 129754385449028) (lf 14832738445) (lf 14832738445)) (node (lf 7852564565) (lf 8117288053041151606810) (lf 7852564565) (lf 7852564565))) (node (node (lf 1261025489527685140) (lf 109964250415148) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362477613) (lf 9298023803242437673012) (lf 4362477613) (lf 4362477613)) (node (lf 123709890928797) (lf 84671790792716) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975708) (lf 1071944679626932256) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 1135014321366990912) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362543145) (lf 1112497969007476748) (lf 4362543145) (lf 4362543145)) (node (lf 108203214755541699262988326) (lf 8781713105571002810380) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3326223) (lf 108863462883376) (lf 3326223) (lf 3326223))) (node (node (lf 15235080355) (lf 7084306414808068325404) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 990890334647713818) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930401964) (lf 9445723835731228196878) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3293515))) (node (node (node (lf 270349) (lf 1026906486276390940) (lf 270349) (lf 270349)) (node (lf 892973) (lf 8412553059507934543912) (lf 892973) (lf 892973)) (node (lf 14698569875) (lf 1062970470351863900) (lf 14698569875) (lf 14698569875)) (node (lf 974951) (lf 891797393312874522) (lf 974951) (lf 974951))) (node (node (lf 50031738740763) (lf 963877534318641198) (lf 50031738740763) (lf 50031738740763)) (node (lf 105564995944616) (lf 1008922877649125440) (lf 105564995944616) (lf 105564995944616)) (node (lf 140202833862815) (lf 9445453618654073847820) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204578693311) (lf 9445723845626832846880) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 105014166282395) (lf 1135023667417153620) (lf 105014166282395) (lf 105014166282395)) (node (lf 9150449853405299277976) (lf 666610818162524174) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 57731273498665) (lf 693632412504244238) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326235) (lf 8781695110963702595632) (lf 3326235) (lf 3326235))) (node (node (lf 99517413531813) (lf 1008900885000323100) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197630113) (lf 12013797408) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449976937) (lf 6493974571253223391252) (lf 7449976937) (lf 7449976937)) (lf 3539303)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 9297969746852769595420) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 1112519960850972708) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007733) (lf 891794094777991188) (lf 1007733) (lf 1007733))) (node (node (lf 83418980732527781374738436) (lf 1026907585788018718) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154436111) (lf 1008908582655574060) (lf 3154436111) (lf 3154436111)) (node (lf 1108007568553853078) (lf 5903597691702104670220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 8781650062872800903194) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1135014320561684532) (lf 1286173) (lf 1286173)) (node (lf 466995) (lf 1135033564967960678) (lf 466995) (lf 466995)) (node (lf 15369789603) (lf 9395798028) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002305) (lf 1153011673150816292) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1318945) (lf 1135032459752079460) (lf 1318945) (lf 1318945)) (node (lf 4362510365) (lf 806229005626982420) (lf 4362510365) (lf 4362510365)) (node (lf 1117020815994978472) (lf 8707601871202370748430) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3522863) (lf 1153049056546455620) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1638568) (lf 123155503996952) (lf 1638568) (lf 1638568)) (node (lf 101716705222821) (lf 8412670146501176623132) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679499) (lf 1112518862144634928) (lf 1679499) (lf 1679499)) (node (lf 1859795) (lf 8560289130689348747284) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 1035935127954047016) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176664227982) (lf 1008908582789791790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 666609715228344332) (lf 16846119067) (lf 16846119067)) (node (lf 8658067549) (lf 7305703374689027883040) (lf 8658067549) (lf 8658067549))) (node (node (lf 6241394717) (lf 1144021520219095098) (lf 6241394717) (lf 6241394717)) (node (lf 1564839) (lf 666609718650896396) (lf 1564839) (lf 1564839)) (node (lf 130307497681061) (lf 140746884644876) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293443) (lf 8781695104366632828964) (lf 3293443) (lf 3293443))) (node (node (lf 123705863938201) (lf 6346391615862070296604) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592287) (lf 720660606197432346) (lf 4362592287) (lf 4362592287)) (node (lf 7315693613) (lf 1071934784022282254) (lf 7315693613) (lf 7315693613)) (node (lf 3547567) (lf 9445777921807710224476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 113811198828687) (lf 878300893853155356) (lf 113811198828687) (lf 113811198828687)) (node (lf 1342130966965370924) (lf 1008908581716049950) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 13893165199) (lf 140754065293380) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 6493992588950267789338) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038684137005076) (lf 1026927928967725100) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4362477609) (lf 1135030263480287284) (lf 4362477609) (lf 4362477609)) (node (lf 9298167940976811344076) (lf 8707556834106585333772) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 8191246169420499304480) (lf 2089087) (lf 2089087))) (node (node (lf 990879889489084564) (lf 15034024131) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8120639529) (lf 16577036300) (lf 8120639529) (lf 8120639529)) (node (lf 131407277777063) (lf 6051198666989325418510) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227925) (lf 122057602613296) (lf 3227925) (lf 3227925))) (node (node (lf 55528357437477) (lf 8412471988117571960860) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 1112518860668239898) (lf 17114325151) (lf 17114325151)) (node (lf 8523735143) (lf 8781695092272004923406) (lf 8523735143) (lf 8523735143)) (lf 3178845))) (node (node (node (lf 1204243) (lf 1116999920441557020) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 1008911880922071080) (lf 7315267629) (lf 7315267629)) (node (lf 12544308438262509879316) (lf 1153057309057876060) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023655) (lf 1044919782925172762) (lf 2023655) (lf 2023655))) (node (node (lf 10404369013426501156891) (lf 1026927929101942830) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 417827) (lf 9298276011418640646208) (lf 417827) (lf 417827)) (node (lf 8265145767599913156766) (lf 90169349013516) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099733975230) (lf 8781695102167609573408) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 105014166282383) (lf 1026938375871692886) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001528610971) (lf 806232303759261710) (lf 138001528610971) (lf 138001528610971)) (node (lf 8121032805) (lf 8559982882616152113166) (lf 8121032805) (lf 8121032805)) (node (lf 3227941) (lf 999907975236206660) (lf 3227941) (lf 3227941))) (node (node (lf 810742502202319010) (lf 9371720694350722990108) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1153027620231053472) (lf 1044923081459916832) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8657952873) (lf 8117288049742616723476) (lf 8657952873) (lf 8657952873)) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 1008908581581832220) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1035945575462789314) (lf 1112497971423395888) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2023669) (lf 1071938082557165588) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 1135014319085289502) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524477583) (lf 9298023798844391161900) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869851) (lf 7305550241306580729868) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 9445795899922336022554) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521691) (lf 109964250529850) (lf 51129505521691) (lf 51129505521691)) (node (lf 417831) (lf 9298276031209849946212) (lf 417831) (lf 417831)) (node (lf 8634112179769926238370) (lf 1071933684510654476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751841) (lf 122056797306916) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 4362346527) (lf 1117019164512288870) (lf 4362346527) (lf 4362346527)) (node (lf 8389140509) (lf 1112479277846396948) (lf 8389140509) (lf 8389140509)) (node (lf 909419) (lf 7305703364793423233038) (lf 909419) (lf 909419)) (node (lf 3408183) (lf 9445723866517553774662) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1171595) (lf 1116999920173121560) (lf 1171595) (lf 1171595)) (node (lf 128105521160357) (lf 1026943870812586012) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695883) (lf 108863664209988) (lf 1695883) (lf 1695883)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 783720902490964012) (lf 10268893331) (lf 10268893331)) (node (lf 3288719405) (lf 7084387492795500675124) (lf 3288719405) (lf 3288719405)) (node (lf 1567320846287716436) (lf 8559955859918876213260) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224768221) (lf 8560081971703559094304) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241361933) (lf 123158188351552) (lf 6241361933) (lf 6241361933)) (node (lf 2023591) (lf 806232303625043980) (lf 2023591) (lf 2023591)) (node (lf 1099008067021611234) (lf 8781641047976964751372) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3547567) (lf 9445804912619148918820) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821505688) (lf 7822131141761518780444) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8523341883) (lf 1112479278249050138) (lf 8523341883) (lf 8523341883)) (node (lf 139104127639725) (lf 122055320911886) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260741) (lf 9445795937305731367006) (lf 3260741) (lf 3260741)))) (node (node (node (lf 927837191354310794) (lf 878307490923020316) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288703013) (lf 1135030262003892254) (lf 3288703013) (lf 3288703013)) (node (lf 1071978770998018190) (lf 14764703795) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980549845) (lf 9445471640749164757018) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780629) (lf 1135001673426501676) (lf 10805780629) (lf 10805780629)) (node (lf 106114751783085) (lf 9298023806540972556346) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298154428528259072156) (lf 6493974566855176880140) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634616894) (lf 127554087092256) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 136352865214584) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1044933529236733964) (lf 12416622745) (lf 12416622745)) (node (lf 9076870068535266394310) (lf 8117234003248553295886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424537) (lf 140749300564016) (lf 3424537) (lf 3424537))) (node (node (lf 88255274378863047984037892) (lf 9371702679952213475356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575969) (lf 1153019921233346586) (lf 8657575969) (lf 8657575969)) (node (lf 140203773485231) (lf 6493947549655459119124) (lf 140203773485231) (lf 140203773485231)) (lf 3342685))) (node (node (node (lf 10134659219) (lf 1144021518205829148) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 1026943871617892392) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574963860) (lf 1062977067421630568) (lf 120960574963860) (lf 120960574963860)) (node (lf 113643749955258445950943288) (lf 120956614574106) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 102815008792731) (lf 1144021519413788718) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466531) (lf 1135023667752697940) (lf 1466531) (lf 1466531)) (node (lf 9371950412022486253726) (lf 8707601870102859120652) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841401) (lf 9445804910420125663264) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606218076311) (lf 125359359549540) (lf 122606218076311) (lf 122606218076311)) (node (lf 137451504287898) (lf 806241099852414990) (lf 137451504287898) (lf 137451504287898)) (node (lf 136904835916005) (lf 720654010268516366) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408169) (lf 15570108484) (lf 3408169) (lf 3408169))) (node (node (lf 1026919682631073957) (lf 7895990175650529263644) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 565315) (lf 1112519960582537248) (lf 565315) (lf 565315)) (node (lf 909361) (lf 6493992585651732906004) (lf 909361) (lf 909361)) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 11342766243) (lf 9297942725255005323292) (lf 11342766243) (lf 11342766243)) (node (lf 1459221260487139394) (lf 990890335318802468) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8657936433) (lf 9445471637450629873684) (lf 8657936433) (lf 8657936433))) (node (node (lf 7748434236364146507923) (lf 837756401438113822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129754184655012) (lf 1008901985585709100) (lf 129754184655012) (lf 129754184655012)) (node (lf 12618104422856248672278) (lf 1153051258992459884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058410315284712) (lf 140747824168986) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407194820755) (lf 954870335466537012) (lf 120407194820755) (lf 120407194820755)) (node (lf 93091568007182266614972436) (lf 1117015867118256212) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140752589668572) (lf 96766418878476) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658083905) (lf 8191147092427720228900) (lf 8658083905) (lf 8658083905))) (node (node (lf 122608365592719) (lf 138553499082876) (lf 122608365592719) (lf 122608365592719)) (node (lf 3959857197) (lf 16577052686) (lf 3959857197) (lf 3959857197)) (node (lf 128108608430249) (lf 8781370833098833657870) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195179) (lf 1062970465587003460) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 702645114081869848) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786848227364) (lf 1008911880116764700) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 876611) (lf 1112510066051481648) (lf 876611) (lf 876611)) (node (lf 2056439) (lf 129752305074196) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 878300894658461736) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 9298113870836938735660) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853203) (lf 8707502790911056789516) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 90170691190816) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129237069837) (lf 1026927929907249210) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 135800423866400) (lf 1564857) (lf 1564857)) (node (lf 57731139018789) (lf 8781541968785162420236) (lf 57731139018789) (lf 57731139018789)) (node (lf 1157564759124410560) (lf 8191345250811324891172) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 88521357631641) (lf 1144050654123114616) (lf 88521357631641) (lf 88521357631641)) (node (lf 11658630516849915559964) (lf 12013699092) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 16846266603) (lf 8707655914397899292686) (lf 16846266603) (lf 16846266603)) (node (lf 3244349) (lf 129757271130206) (lf 3244349) (lf 3244349)))) (node (node (node (lf 94568470126730) (lf 756690508633669660) (lf 94568470126730) (lf 94568470126730)) (node (lf 15637881001) (lf 9150611967044938924060) (lf 15637881001) (lf 15637881001)) (node (lf 1925259) (lf 122057803939908) (lf 1925259) (lf 1925259)) (node (lf 8389566565) (lf 6493974574551758274586) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429708439) (lf 878304193461829676) (lf 14429708439) (lf 14429708439)) (node (lf 401455) (lf 1008911881727377460) (lf 401455) (lf 401455)) (node (lf 139103322218715) (lf 6493947545257412608012) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 990879885126303776) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 1116998270033264704) (lf 121506572230805) (lf 121506572230805)) (node (lf 3825639465) (lf 1112485874379390988) (lf 3825639465) (lf 3825639465)) (node (lf 1892455) (lf 8707908114877520871436) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 1044931877553078320) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 6346436651858344083484) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 891811142845382682) (lf 12953575583) (lf 12953575583)) (node (lf 1135037413930598604) (lf 8191345238716696985614) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3227975) (lf 9445804952201567518828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 3288604687) (lf 963877533110681628) (lf 3288604687) (lf 3288604687)) (node (lf 3020201997) (lf 1008901985317273640) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 16577822828) (lf 14698586323) (lf 14698586323)) (node (lf 9298276040562678857908) (lf 8191147086930162090010) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 97318457409704) (lf 9150620990736868098106) (lf 97318457409704) (lf 97318457409704)) (node (lf 123710025195679) (lf 8560009903114404757516) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304358756543) (lf 8560280130087163756576) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 52228882915343) (lf 1026937276360065108) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416524441) (lf 1153057303689166860) (lf 12416524441) (lf 12416524441)) (node (lf 1908841) (lf 5903651735997144842254) (lf 1908841) (lf 1908841)) (node (lf 3244315) (lf 8560289146082511536176) (lf 3244315) (lf 3244315))) (node (node (lf 99517413499043) (lf 900814493943431196) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 1112485875721568288) (lf 106115288670369) (lf 106115288670369)) (node (lf 1076488969238724782) (lf 8707556838504631844884) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3506553) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 900818891990007836) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 1062947929356861476) (lf 1630279) (lf 1630279)) (node (lf 860209) (lf 8117360107336654782484) (lf 860209) (lf 860209))) (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 8412526040109193527340) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 1153057310265835630) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315186360) (lf 8781641055673546145818) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618172539944263818) (lf 1026927929504596020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1098979476296319140) (lf 1035953273654001764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140752589652128) (lf 8707655913298387664908) (lf 140752589652128) (lf 140752589652128)) (node (lf 8658034753) (lf 11006410788) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627843104910) (lf 1035953271707844708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389091373) (lf 1062947927880466446) (lf 8389091373) (lf 8389091373)) (node (lf 136904835670185) (lf 90169483231246) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326251) (lf 1153043558988234820) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490266265) (lf 878300893584719896) (lf 13490266265) (lf 13490266265)) (node (lf 11879653543) (lf 1117002669220626460) (lf 11879653543) (lf 11879653543)) (node (lf 1679555) (lf 1044933531652653104) (lf 1679555) (lf 1679555)) (node (lf 2056419) (lf 8560280123490093989908) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519248530) (lf 123158389915688) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1071953480082833550) (lf 9150611975841031946284) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16846151899) (lf 5903624713299868942348) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 8781388857392947822624) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521685) (lf 1135009370007896122) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564851) (lf 1112467182681440268) (lf 1564851) (lf 1564851)) (node (lf 107598678076773038304280612) (lf 127552744914956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162371) (lf 8707863092075386617892) (lf 3162371) (lf 3162371))) (node (node (lf 123705863954585) (lf 1008892088638734360) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 1062947928283119636) (lf 1564735) (lf 1564735)) (node (lf 7315742821) (lf 990869989521653774) (lf 7315742821) (lf 7315742821)) (node (lf 3375425) (lf 8781650099156684619868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171471) (lf 783712106397941788) (lf 1171471) (lf 1171471)) (node (lf 7181033507) (lf 9298275991627431346204) (lf 7181033507) (lf 7181033507)) (node (lf 15906480269) (lf 135805524607044) (lf 15906480269) (lf 15906480269)) (node (lf 7852564533) (lf 8560009910810986151962) (lf 7852564533) (lf 7852564533))) (node (node (lf 10330428900450345598996) (lf 954870334929666092) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362477613) (lf 1008922876843819060) (lf 4362477613) (lf 4362477613)) (node (lf 139103322218701) (lf 8117261023746805940236) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606910172) (lf 1153009474127560736) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506840682637) (lf 1144019867797536832) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 9395658764) (lf 4362543129) (lf 4362543129)) (node (lf 131407277777123) (lf 9445795892225754628108) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440913) (lf 8117459201921619902512) (lf 3440913) (lf 3440913))) (node (node (lf 1017911383462019235) (lf 900812294920142876) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325179) (lf 1044933530176258074) (lf 17114325179) (lf 17114325179)) (node (lf 9298226494919463764140) (lf 8560289127390813863950) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342667))) (node (node (node (lf 401421) (lf 1026927927893983260) (lf 401421) (lf 401421)) (node (lf 7315234829) (lf 8486340035802906968104) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 1112518865097424988) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974935) (lf 10335322138) (lf 974935) (lf 974935))) (node (node (lf 50031738707987) (lf 123156980391982) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466419) (lf 1117015865776078912) (lf 1466419) (lf 1466419)) (node (lf 122610245099679) (lf 6493992581253686394892) (lf 122610245099679) (lf 122610245099679)) (node (lf 140203773386943) (lf 8560289137286418513952) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606352326811) (lf 1144030866671910996) (lf 122606352326811) (lf 122606352326811)) (node (lf 1531963) (lf 1112470481350590478) (lf 1531963) (lf 1531963)) (node (lf 8121032807) (lf 84671925010446) (lf 8121032807) (lf 8121032807)) (node (lf 3178785) (lf 8781713125362212110384) (lf 3178785) (lf 3178785))) (node (node (lf 125905692598437) (lf 8412490002516081475612) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194036617376) (lf 16577200160) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8657952877) (lf 720657308803399700) (lf 8657952877) (lf 8657952877)) (lf 3178861)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 9371756723147742019612) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 98418102403120) (lf 127008023060679) (lf 127008023060679)) (node (lf 958515) (lf 9932668948) (lf 958515) (lf 958515))) (node (node (lf 83418980840616371454885892) (lf 1026927928028200990) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243471) (lf 8412553061706957799468) (lf 4228243471) (lf 4228243471)) (node (lf 9076798001593970114710) (lf 6051171644292049518604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523833451) (lf 8707908122574102265882) (lf 8523833451) (lf 8523833451))) (node (node (lf 18143888236565) (lf 1144021519816441908) (lf 18143888236565) (lf 18143888236565)) (node (lf 466983) (lf 1135043460572610680) (lf 466983) (lf 466983)) (node (lf 15772475619) (lf 990868890010025996) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969569) (lf 108862657576996) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2214846493) (lf 1135032463510175844) (lf 2214846493) (lf 2214846493)) (node (lf 8389140533) (lf 720657307662549012) (lf 8389140533) (lf 8389140533)) (node (lf 1925227) (lf 8781388847497343172622) (lf 1925227) (lf 1925227)) (node (lf 3391797) (lf 1071986461069115460) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13423149208) (lf 123158389784600) (lf 13423149208) (lf 13423149208)) (node (lf 11879653541) (lf 9150539909450900865052) (lf 11879653541) (lf 11879653541)) (node (lf 1695939) (lf 1112519961656279088) (lf 1695939) (lf 1695939)) (node (lf 1859763) (lf 8707863083279293595668) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 1116999921246863400) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 1008911881324724270) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675162) (lf 7305577262904345001996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389501021) (lf 96767761055776) (lf 8389501021) (lf 8389501021))) (node (node (lf 1946329101) (lf 109964250579008) (lf 1946329101) (lf 1946329101)) (node (lf 1564823) (lf 1112470481216372748) (lf 1564823) (lf 1564823)) (node (lf 134706081112293) (lf 8191345237617185357836) (lf 134706081112293) (lf 134706081112293)) (node (lf 3318163) (lf 9445777891021384646692) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 6420178592157042720796) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523358271) (lf 806232304564568090) (lf 8523358271) (lf 8523358271)) (node (lf 8389500973) (lf 1152999578522910734) (lf 8389500973) (lf 8389500973)) (node (lf 3178821) (lf 8781713149551467921500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 95668115988618) (lf 837755301926486044) (lf 95668115988618) (lf 95668115988618)) (node (lf 1342130966965354530) (lf 1035937876062027806) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16040845519) (lf 13289021510) (lf 16040845519) (lf 16040845519)) (node (lf 16712114389) (lf 90170288537626) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929301) (lf 1035935128222482476) (lf 88520954929301) (lf 88520954929301)) (node (lf 401449) (lf 1008911882130030650) (lf 401449) (lf 401449)) (node (lf 8265136760400524181660) (lf 8781343810401557757964) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726687) (lf 8781541979780278698016) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 990879889489084556) (lf 125357748936804) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120639513) (lf 1112510063635562508) (lf 8120639513) (lf 8120639513)) (node (lf 128108608413863) (lf 6493920524759159963662) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 127555160834096) (lf 3277077) (lf 3277077))) (node (node (lf 55528894308389) (lf 8486258964412544385052) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 1071941381091909658) (lf 1581121) (lf 1581121)) (node (lf 7449927727) (lf 8781713106670514438158) (lf 7449927727) (lf 7449927727)) (lf 3244381))) (node (node (node (lf 1543675923) (lf 1134992877333479452) (lf 1543675923) (lf 1543675923)) (node (lf 3020201997) (lf 1026930677478359080) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785941) (lf 1044957171353976926) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023639) (lf 1071941381092048922) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426366930962) (lf 1035935128356700206) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 417811) (lf 9372062987713613070400) (lf 417811) (lf 417811)) (node (lf 9371954918371161194654) (lf 8117306059743079727116) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881518900173848766) (lf 9445777888822361391136) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606352326799) (lf 1117010368419266646) (lf 122606352326799) (lf 122606352326799)) (node (lf 104466155454618) (lf 738668407637180430) (lf 104466155454618) (lf 104466155454618)) (node (lf 7047258153) (lf 9445426598155821203470) (lf 7047258153) (lf 7047258153)) (node (lf 3309861) (lf 1153030364848504900) (lf 3309861) (lf 3309861))) (node (node (lf 1026915284316102818) (lf 6862972507520915324956) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9445602264933327044768) (lf 1062947929088426016) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 909417) (lf 8560009907512451268628) (lf 909417) (lf 909417)) (lf 3441009)))) (node (node (node (node (lf 106663500726410) (lf 3441023) (lf 106663500726410) (lf 106663500726410)) (node (lf 89464347826477860678582308) (lf 8412553052910864777244) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1035945575865442498) (lf 12013928496) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2056437) (lf 1153002877057794068) (lf 2056437) (lf 2056437))) (node (node (lf 99516339626131) (lf 1144001176099864606) (lf 99516339626131) (lf 99516339626131)) (node (lf 131403519221927) (lf 954873083708735532) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376087579) (lf 78074720927756) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 9445804907121590779930) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 954870335869190202) (lf 15944730714125) (lf 15944730714125)) (node (lf 516135) (lf 9298276032309361573990) (lf 516135) (lf 516135)) (node (lf 1876069) (lf 1152998479011282956) (lf 1876069) (lf 1876069)) (node (lf 141304224751809) (lf 127554355527716) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 2214830105) (lf 1135033563021803622) (lf 2214830105) (lf 2214830105)) (node (lf 3557138461) (lf 792714901700608020) (lf 3557138461) (lf 3557138461)) (node (lf 876643) (lf 96766553096206) (lf 876643) (lf 876643)) (node (lf 3424567) (lf 127558113624156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1269899) (lf 1135014318682636312) (lf 1269899) (lf 1269899)) (node (lf 15637749925) (lf 1117015863360159772) (lf 15637749925) (lf 15637749925)) (node (lf 1794243) (lf 1466436) (lf 1794243) (lf 1794243)) (node (lf 8389599349) (lf 8781695095570539806740) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671562903) (lf 878297596391964716) (lf 10671562903) (lf 10671562903)) (node (lf 3288719401) (lf 7822257255745224917044) (lf 3288719401) (lf 3288719401)) (node (lf 1567303803656110108) (lf 8781316788803793485836) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067180253) (lf 8707655924293503942688) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521223397525) (lf 123158390112320) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023575) (lf 1112477078286237708) (lf 2023575) (lf 2023575)) (node (lf 1062977070778040484) (lf 9445723834631716569100) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3383707) (lf 891809487940780080) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079196) (lf 1008893188418813980) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341871) (lf 792718200235491354) (lf 8523341871) (lf 8523341871)) (node (lf 139104127590605) (lf 127552879132686) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293509) (lf 9445804944504986124382) (lf 3293509) (lf 3293509)))) (node (node (node (lf 927837191354310794) (lf 109961632899100) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 401453) (lf 1144037461258649630) (lf 401453) (lf 401453)) (node (lf 1728595) (lf 14765416540) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 792718201376342042) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349909) (lf 1135014320024813612) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751783081) (lf 1008922877246472250) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298167940976408625308) (lf 720652910756888588) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711701987074490430) (lf 129753110380576) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 18144022454287) (lf 138551888470140) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 1112516660705427468) (lf 16711622837) (lf 16711622837)) (node (lf 9076870068535266394278) (lf 8559955861018387841038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473689) (lf 8191345257408394657840) (lf 3473689) (lf 3473689))) (node (node (lf 88255274414894044026257412) (lf 6420241642551826022428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268019740704) (lf 806234503990509600) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140203773452463) (lf 693635711039127572) (lf 140203773452463) (lf 140203773452463)) (lf 3318163))) (node (node (node (lf 10403094675) (lf 774706006654812190) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577765) (lf 1135030262674980904) (lf 130304007577765) (lf 130304007577765)) (node (lf 134154714497172) (lf 1112518865902731368) (lf 134154714497172) (lf 134154714497172)) (node (lf 13872528070710259515448) (lf 122056126218266) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120407194837147) (lf 878304193998700596) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466515) (lf 1035953272043389028) (lf 1466515) (lf 1466515)) (node (lf 141302345490653) (lf 8781388846397831544844) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658083965) (lf 792723698934480932) (lf 8658083965) (lf 8658083965))) (node (node (lf 105014032031887) (lf 126458871177318) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362559541) (lf 1112485874513608718) (lf 4362559541) (lf 4362559541)) (node (lf 128108608659657) (lf 87970459942926) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424553) (lf 15838576708) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 1008901984511967260) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 806241101328810020) (lf 581699) (lf 581699)) (node (lf 8657936489) (lf 738671707312914452) (lf 8657936489) (lf 8657936489)) (lf 3359091))))) (node (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 9371729701549977747484) (lf 11745435815) (lf 11745435815)) (node (lf 1459212463387459588) (lf 1112510065246175268) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 892977) (lf 792714902841458708) (lf 892977) (lf 892977))) (node (node (lf 1220629) (lf 878304192522305566) (lf 1220629) (lf 1220629)) (node (lf 129754184654988) (lf 6862999537914772619308) (lf 129754184654988) (lf 129754184654988)) (node (lf 122609976631495) (lf 1153057310131617900) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360888) (lf 8191345245313766752282) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073901723) (lf 963877534721294388) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 1135030265627770964) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709958095008) (lf 8117360102938608271372) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067577) (lf 8707655926492527198244) (lf 8658067577) (lf 8658067577))) (node (node (lf 7010483411371519295630) (lf 139653010251902) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 3959857181) (lf 990869989521514510) (lf 3959857181) (lf 3959857181)) (node (lf 136904835899593) (lf 9445453619753585475598) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244331) (lf 1071977664975962180) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 878287699444989976) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 9298023790048298139676) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 999895880608145456) (lf 876635) (lf 876635)) (node (lf 2023651) (lf 130851816718356) (lf 2023651) (lf 2023651))) (node (node (lf 810733705035423890) (lf 878304193193394216) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 131404458745999) (lf 1117015864433901612) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846135515) (lf 8781289767206029213708) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 8117306070738196004896) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241361947) (lf 1035935129162006586) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 135804584968243) (lf 1515687) (lf 1515687)) (node (lf 59930162274341) (lf 9445624755439914237964) (lf 59930162274341) (lf 59930162274341)) (node (lf 1157564759124213952) (lf 8707854084876131860516) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 106113677910173) (lf 1144050657881211000) (lf 106113677910173) (lf 106113677910173)) (node (lf 11658900736126495326236) (lf 990890334245060628) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 16040943843) (lf 8781442890692871716878) (lf 16040943843) (lf 16040943843)) (node (lf 3309885) (lf 129757942218856) (lf 3309885) (lf 3309885)))) (node (node (node (lf 112160656171146) (lf 878294296783290396) (lf 112160656171146) (lf 112160656171146)) (node (lf 8560118009301034123428) (lf 9298185919634883772444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058124478226382986) (lf 127555362160708) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8389566549) (lf 720660607338283034) (lf 8389566549) (lf 8389566549))) (node (node (lf 963857191877664914) (lf 864785695783780396) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 35737416605737) (lf 8412580087702768582708) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103053766813) (lf 693631312992616460) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 1044923081460056096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230797) (lf 1116999922857476160) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 98415686483980) (lf 3825639449) (lf 3825639449)) (node (lf 61029942616135) (lf 8781695091172493295628) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326221) (lf 1062946276330995760) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 6420223628153316507676) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 16577151002) (lf 17114341567) (lf 17114341567)) (node (lf 1135037413930598572) (lf 8560280120191559106574) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162443))) (node (node (node (lf 270351) (lf 123155772432412) (lf 270351) (lf 270351)) (node (lf 7315234853) (lf 8412499016312405999656) (lf 7315234853) (lf 7315234853)) (node (lf 14698602707) (lf 15973376110) (lf 14698602707) (lf 14698602707)) (node (lf 991351) (lf 8560081968405024210970) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 109964250431534) (lf 32437673631771) (lf 32437673631771)) (node (lf 105564995961004) (lf 9298194943326812946490) (lf 105564995961004) (lf 105564995961004)) (node (lf 140202833862871) (lf 8707583855704349605900) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824415) (lf 8707854082677108604960) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521357615255) (lf 1035944475614822484) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622825) (lf 666610813599121422) (lf 16711622825) (lf 16711622825)) (node (lf 7047274597) (lf 6051225688587089690638) (lf 7047274597) (lf 7047274597)) (node (lf 3277083) (lf 8781650074967428808752) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 7822194192156302082076) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 98417028661280) (lf 141300197695665) (lf 141300197695665)) (node (lf 1144045712696787118) (lf 8781343814799604269076) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3408231)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503581351) (lf 7822230220953321111580) (lf 15503581351) (lf 15503581351)) (node (lf 1468220762288046086) (lf 1112518861339328548) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1056817) (lf 8560081965106489327636) (lf 1056817) (lf 1056817))) (node (node (lf 46732801187861) (lf 123155906650142) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719375) (lf 9297969755648862617644) (lf 3288719375) (lf 3288719375)) (node (lf 1108007568553951382) (lf 5460875833932270125068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 8560289133987883630618) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 1035935128759353396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1098979476296319124) (lf 1117018066946818148) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6913040483) (lf 8781442889593360089100) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002361) (lf 1062939679261229092) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8191210140627843072142) (lf 1117018061242564708) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389091357) (lf 1153057303823384590) (lf 8389091357) (lf 8389091357)) (node (lf 1117020816129425576) (lf 8117306060842591354894) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359023) (lf 1062977062656868420) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1376408) (lf 878307490654584856) (lf 1376408) (lf 1376408)) (node (lf 128104984289447) (lf 1135017067730141212) (lf 128104984289447) (lf 128104984289447)) (node (lf 1794253) (lf 1112516663121346608) (lf 1794253) (lf 1794253)) (node (lf 2056403) (lf 8781641052375011262484) (lf 2056403) (lf 2056403))) (node (node (lf 954862087519273109) (lf 1026913083346157608) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1071961176731410574) (lf 9150620983040286703660) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070875) (lf 6051198665889813790732) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 9445471644047699640352) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214830093) (lf 1135014320964337722) (lf 2214830093) (lf 2214830093)) (node (lf 1466535) (lf 666609714087493644) (lf 1466535) (lf 1466535)) (node (lf 130307766132963) (lf 129751768203276) (lf 130307766132963) (lf 130307766132963)) (node (lf 3227907) (lf 8781650068370359042084) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454623) (lf 9150395792063801491480) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 1112518860265586708) (lf 4362592315) (lf 4362592315)) (node (lf 8389501035) (lf 1044913185855406094) (lf 8389501035) (lf 8389501035)) (node (lf 3440961) (lf 9445732885811436437596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 3154370575) (lf 878297595318222876) (lf 3154370575) (lf 3154370575)) (node (lf 1342104577880981538) (lf 9372062967922403770396) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14966972615) (lf 130849266237491) (lf 14966972615) (lf 14966972615)) (node (lf 7852433461) (lf 8707583863400931000346) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261038683667218452) (lf 123158389948460) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 401453) (lf 8412670159695316156468) (lf 401453) (lf 401453)) (node (lf 139103322218653) (lf 8191048000041778364428) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 108862389141536) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572181645) (lf 1144021520621748288) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120705081) (lf 12013633548) (lf 8120705081) (lf 8120705081)) (node (lf 128108608643271) (lf 9445804899425009385484) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391763) (lf 8191246178216592326704) (lf 3391763) (lf 3391763))) (node (node (lf 1351717) (lf 7822176177757792567324) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 1112516661644951578) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413527748780) (lf 8781650056275731136526) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391829))) (node (node (node (lf 401441) (lf 1035935127148740636) (lf 401441) (lf 401441)) (node (lf 3288703013) (lf 9150422822457658785832) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 1071977664975962163) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 990876586591420442) (lf 2040055) (lf 2040055))) (node (node (lf 10404224882845128286226) (lf 123158389964846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 434227) (lf 1135030264285593664) (lf 434227) (lf 434227)) (node (lf 140202699612319) (lf 738667309266403340) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099734106334) (lf 8781650066171335786528) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88521357582479) (lf 123159665205334) (lf 88521357582479) (lf 88521357582479)) (node (lf 516155) (lf 693632411363393550) (lf 516155) (lf 516155)) (node (lf 7047274537) (lf 8117261024846317568014) (lf 7047274537) (lf 7047274537)) (node (lf 3277089) (lf 13288128580) (lf 3277089) (lf 3277089))) (node (node (lf 125906229469349) (lf 9150359765465805717532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231119024) (lf 990879885126164512) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 909421) (lf 7305631310497920057364) (lf 909421) (lf 909421)) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 7084387479601361141788) (lf 57727649128485) (lf 57727649128485)) (node (lf 963883583378350274) (lf 135801497747504) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1007715) (lf 990873288056537108) (lf 1007715) (lf 1007715))) (node (node (lf 83418980840616371656237060) (lf 1035935127282958366) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449468943) (lf 9297996777246626889772) (lf 7449468943) (lf 7449468943)) (node (lf 1794139) (lf 6493893502061884063756) (lf 1794139) (lf 1794139)) (node (lf 8523833403) (lf 9445777885523826507802) (lf 8523833403) (lf 8523833403))) (node (node (lf 18143888236557) (lf 864793392365174842) (lf 18143888236557) (lf 18143888236557)) (node (lf 466967) (lf 1144050659827368056) (lf 466967) (lf 466967)) (node (lf 15504007331) (lf 1044912086343778316) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969537) (lf 8781541981979301953572) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 2214846489) (lf 1144039659006836836) (lf 2214846489) (lf 2214846489)) (node (lf 4362444829) (lf 806232304161914900) (lf 4362444829) (lf 4362444829)) (node (lf 7449976939) (lf 9445471634152094990350) (lf 7449976939) (lf 7449976939)) (node (lf 3473717) (lf 1153051255569743940) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13423149208) (lf 1026904287253135384) (lf 13423149208) (lf 13423149208)) (node (lf 128104984289445) (lf 9298113862040845713436) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794255) (lf 1153019922709741616) (lf 1794255) (lf 1794255)) (node (lf 1728691) (lf 8781650059574266019860) (lf 1728691) (lf 1728691))) (node (node (lf 5838659603) (lf 1135014319756378152) (lf 5838659603) (lf 5838659603)) (node (lf 26941189365801) (lf 1135030263077634094) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810525) (lf 81373255860236) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 8117360113933724549152) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 954870336271843392) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023615) (lf 806229005090111500) (lf 2023615) (lf 2023615)) (node (lf 130307766132901) (lf 8560280119092047478796) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326211) (lf 8781713118765142343716) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454617) (lf 6862900449926877265948) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 1112477079225761818) (lf 4228341807) (lf 4228341807)) (node (lf 68726792429613) (lf 108861181181966) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195205) (lf 9445804943405474496604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 113260302033034) (lf 878304192388087836) (lf 113260302033034) (lf 113260302033034)) (node (lf 1342130966965370914) (lf 1008922875367424030) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14966972559) (lf 990900781685899334) (lf 14966972559) (lf 14966972559)) (node (lf 16712114357) (lf 8707601877799440515098) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893333) (lf 1116987274916986924) (lf 10268893333) (lf 10268893333)) (node (lf 532529) (lf 8412580091001303466042) (lf 532529) (lf 532529)) (node (lf 9298167940976811344028) (lf 9445426597056309575692) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747998) (lf 120957017227296) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990878240020267148) (lf 126457260564582) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526453) (lf 999897532962947084) (lf 12953526453) (lf 12953526453)) (node (lf 131407143526599) (lf 666610814739972110) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293461) (lf 129754184122416) (lf 3293461) (lf 3293461))) (node (node (lf 55528894341157) (lf 9150341751067296202780) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 1071955127940530202) (lf 4362477601) (lf 4362477601)) (node (lf 8523735087) (lf 9445795893325266255886) (lf 8523735087) (lf 8523735087)) (lf 3277149))) (node (node (node (lf 1812111379) (lf 1135014318951071772) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 1117002670025932840) (lf 7315234853) (lf 7315234853)) (node (lf 134705007206549) (lf 1112516666208354398) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 1153006175592677402) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501148690) (lf 1116999921649516590) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1482931) (lf 9372081002112122585152) (lf 1482931) (lf 1482931)) (node (lf 9371954918371161129118) (lf 8191093036038052151308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9408965512754617893054) (lf 8781713116566119088160) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122608365609119) (lf 1135024766928781398) (lf 122608365609119) (lf 122608365609119)) (node (lf 137451705688242) (lf 806234502782550030) (lf 137451705688242) (lf 137451705688242)) (node (lf 66527500738601) (lf 6051252710184853962766) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326245) (lf 14764703812) (lf 3326245) (lf 3326245))) (node (node (lf 1026919682362613922) (lf 900815593455075356) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1153027619828400288) (lf 1112518861070893088) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1056879) (lf 8707583860102396117012) (lf 1056879) (lf 1056879)) (lf 3457393)))) (node (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331929636) (lf 9150422815860589019164) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15638012103) (lf 16577331248) (lf 15638012103) (lf 15638012103)) (node (lf 2007267) (lf 9445624759837960749076) (lf 2007267) (lf 2007267))) (node (node (lf 99516339658901) (lf 1144021518340046878) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015240155279) (lf 1026930677746794540) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586587) (lf 8117206980551277395980) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 6493992592248802672672) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378261) (lf 123157785698362) (lf 1946378261) (lf 1946378261)) (node (lf 319511) (lf 9372081032898448162936) (lf 319511) (lf 319511)) (node (lf 55531981545509) (lf 108861046964236) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304224555201) (lf 129753378816036) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 4362346525) (lf 1144040762276560998) (lf 4362346525) (lf 4362346525)) (node (lf 8389042221) (lf 806241100255068180) (lf 8389042221) (lf 8389042221)) (node (lf 1007723) (lf 8117360104038119899150) (lf 1007723) (lf 1007723)) (node (lf 3473719) (lf 129757136912476) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1155085) (lf 1144021517937393688) (lf 1155085) (lf 1155085)) (node (lf 12416589993) (lf 1135030261869674524) (lf 12416589993) (lf 12416589993)) (node (lf 1925315) (lf 2023492) (lf 1925315) (lf 1925315)) (node (lf 8121131109) (lf 9445777882225291624468) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429659287) (lf 810742500255236140) (lf 14429659287) (lf 14429659287)) (node (lf 3288719401) (lf 1008908583192444980) (lf 3288719401) (lf 3288719401)) (node (lf 1567320846287716380) (lf 9445399575458545303564) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719085) (lf 8781442900588476366880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223397517) (lf 1026926277485690944) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361316282518) (lf 806234502648332300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1099005867797004452) (lf 8560289126291302236172) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3178765) (lf 11811717168) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079192) (lf 8412426952121298173980) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341855) (lf 806241100657721370) (lf 8523341855) (lf 8523341855)) (node (lf 139104127590573) (lf 129751902421006) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 8781713156148537688168) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2214715405) (lf 109964250284060) (lf 2214715405) (lf 2214715405)) (node (lf 3288702989) (lf 8486276985408123666472) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 14899634270) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 7305703371390492999706) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393365) (lf 1144021519279570988) (lf 12416393365) (lf 12416393365)) (node (lf 106114751766697) (lf 1135030263882940474) (lf 106114751766697) (lf 106114751766697)) (node (lf 1826911) (lf 87970325725196) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 130852622024736) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52229017165851) (lf 139651400097918) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526441) (lf 1071955127001006092) (lf 12953526441) (lf 12953526441)) (node (lf 9076843046387410583718) (lf 8707529813608332689422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490073) (lf 8560280138883256778800) (lf 3490073) (lf 3490073))) (node (node (lf 95119098552483) (lf 6641602571436743295004) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691323553) (lf 1112479278651703328) (lf 106115691323553) (lf 106115691323553)) (node (lf 140203773255855) (lf 84672327663636) (lf 140203773255855) (lf 140203773255855)) (lf 3375461))) (node (node (node (lf 14161191059) (lf 878296495940796446) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577741) (lf 8486529186987256873000) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 1071984262045827123) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872496543863466164280) (lf 127553684439066) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102814874558611) (lf 864790093830291508) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 1117018065336205412) (lf 1482805) (lf 1482805)) (node (lf 123710025212065) (lf 9445471633052583362572) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023841345) (lf 7305703376888051138596) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218076303) (lf 136354475368568) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362559533) (lf 98415820701710) (lf 4362559533) (lf 4362559533)) (node (lf 128108608659625) (lf 8117288046444081840142) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457321) (lf 15972810820) (lf 3457321) (lf 3457321))) (node (node (lf 3154452519) (lf 8412499009715336232988) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 98417297096740) (lf 1630403) (lf 1630403)) (node (lf 893033) (lf 90169885884436) (lf 893033) (lf 893033)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p32819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a42d38638a24705d487c405b8076016a3e7c7890ece03ca3acc7590f9d43e628090f8a2431bb427b511f8dc2179a88ec6510d9d446e34f8376a233100c31c511786c20fb288ac35f07dd444e06f833ea223036c01847478f561d1a3b7c7f30edd443e80684bea21b128c27b510b89461b8427e84f6a21300e402b5107826612fa882c03d220701f482451018076015a023c14d008d43fe33a867109f543f6217842b0cea19c427850fb865e18d42ae47678fe61d9a87cc6e109ed43de2918f0ca1eb0f8c1f4833ea1e710b421990f185fa0bec00e50ef848a037c01a50ed806600c41b280e2a1d705bc0b9833e89f308047e444f589f210dc27a50e99b76018c69550e58186123a836c671079a41b2379c6710de50dd634f86c8861b0be4187830d06ea079403e801ca12f1a4433486fd0bae1b624d4c2f7013e0d6c18749a5807a268617c90e4929b24b43848928929326944d089490df625324d0c7030e1226a24a2d097128a1c2c4d042938526407a83cd07912fd439e27f84d88f9b1f3421450e587960dd2344c66f0d11438e01d90b0890319bc24050e188e2218286fc3c707dd1a36337868ca1b300f401c803b06e2436286ec37110a9436e86d8855071a212286dc38f0746230a86ccd6900c6331284cc35f005d206684c88189fff19bc7ff50c386d23ffa49dc03d00760f140628186906724ec8618832a1af00f401d90d586520c940c3489d875e0ed44428fdb1139434e40d8818a1a301ac64b50cf893a059407850cd836a0fca409c07701e11d263a487b790261eda865c0f121933fa439f44818b1a1202863c463092143163a387ab0f7d430e0cc888ea1830a4c3cc50bf879e0aa285ecd5500c632c285dc1251bb942e601e9046a16f08242af50b1878642c285ac65906be0bdc0f7830c822f37b465981171bb942ce2978638a0cf19bc1b39066a163081c16e82a8a15f19bc2c48686a15b0f442f250ab92fe1c3449d4987930e25fa854c0a309a942263338641090a19fc3e8d0990fa13fd61908ff50ef1261e8448986a14f04e46664fdb879a3f6a852c6710d321bba851c70d10b1428601e8039036a054284fc739019d426e26781b52135427617b83570cba0c3a84dc03d0072055284cc81b1005425e383870d1291420e1a986672105425684082228eff1fe43bf475d84021d72849c03d007613ac0c44fdb807a0be47ed50918f5e201e4048806a11f1964365508d8e02261a3c8c04f0f21422e0fb8288901b034439cc73910190c4617b8310a1131c0c49d5087807a41d617c9074a10b1a643645083844619fc840c77f0ff2202a83fc2f706ae0c3a83ec39d070a215283dc795100941e64c187091275063605e83c5030d06260c4833503191ec632e86ca8e771cec3d850778a2214ea3adc8090eb541d61e08374a0e719bc329906f064e1a1a3fec66f0cae0d743434759902e1d6239ec73d0ffa1862838c7950eb141be288855e8f2b205c3ca506d8d4a1bca3ccc73d0f320c82835c7af0efb20243be47e590361f92834c75b10121eba833c6510d0d1fde3fc87f6a0cb18c419f475d86a2088c068877f0ff21d72831c6990c71418634c86ca8ebf031c19f47398e721d7a82fc2f90ce21a9431c48bf917e074c0e8890a917f23440ea88bea0bb0bdc18650598072416482dc26504ce34324d2c9a1134a1bfc4a250598072415e783826d19d94156335820106a23f2411190538fca206c3bc505190361f42157c6990de10ab61568333055d413e0a581c0a09b071c108504b8f761d563f98754a09312a408546d185f20ddc312833e86170bdc18546cd8da21874366504785f21a7c1bd50458cde194c812504385f20dd2820c66f2081407e1d883dd06423fd43d645438cde407a29ec673041a145c2ae43f78a7a187c2a143f387ee0c941f9504186ce1954345503f95e21c3458b503d8e320f1c379503b829240e601c8046a06f0f9c1f0833ea06b00e4140844d00911fbe3f787b990021ee2819c44b029e011a818c3630d191e4614c83210f2220243ce441987fe1062817c66f09030d9c346447b88f61884240502d8c3a18bc23c502b84f60122814c2fd01823f7a813c2090ac140961b3868aa047028c23e502186d21a3280fc3690d15407601d8058a037083c288855ca033194c34250178076015c02c8033006203141e783651fbd40564088782a0270fec39f87b5080e11bc021811309b540461ab83f0a01f1d0c806c7f30fad1e2e1fd85270052102239ac7350f15402e2d08446a013036c053500780520fec20481dd200b1ef43bac7dd0ee9400e25586389fcf0f3c19f47859fce1e12800c4af088d3ffe32886889ffb00a410b852503b53fee12180329ff30d941234ff786c20fd23e0c8110f813fd640d87989fe70f0c1594ff1846a00ca7f7c78310221cfa7f6c23d00653f961e986991fc93fae06c833e9fd320443b047638ec63f9e40987488ee720043b9448588be12127f2c67109d61c443794fe3813200727f0c4550bd13f7e3398209067d3f761e68fdb8d4a0de202ec45900b93f660f1801c9faf0d840d880e29fab19c42ee8fd3841e158a541c5670aea2a0a7e8c2090ab93f3e2b3850f0a592c362b9856d16193f3605f848e9f970904117833e961719ac3368b0a9f93143c2a44fc783be007233cc6670cf126be1a1834d135d) (ReplayFast.packedGroup 6 0x5d490cc4572201485e22c921580b2484e8759100a423140c26c511b88b2446a907d0c5081148362d2920b8b4618e2904c0a70152198c82e520783e607d429c830ea31f166c0e2918ea40b456431c85a5088d47f601d84590b4214dc8fe52038a3a1022900c35d0d1147fe00b81f4a3fb43e48fb51fb82d2016a8fcc4b10c713f2e0b9816f21d63f2c1f282e88fcf1f9c3e2852ca3ef11242e291f58d8a451e35e9159228e18e28f9c169232547c61e487b2a3df166c3cd4813823a204a8f6c5a104fa17223abc7350ead47ae22c9108a3d3114c80e51e7834a05cc0b791e5902e00ba8f1c6bf0c71478622491df8d8617128eec5250811476e2388406a38b09f48e251d98e561ca434c86f6a3af0f3435286f6a16714d485951d58e1e1b2a8e9c42b087217228e8c463091d473e3aa8094a39b1d9c21451cb8b4217228e4c49d0f9a1dac07851c7893603d28e2c23505ca45948e1c29d23833fac01751bf893212f27f5c0e11fd546f624580c6a377149420485470f6a1f0420851b98a6e17228dbc65b0d9546d613d8044a36708f401751b18dc213c28d7c077024203c2354c6a906f146b619f91ab818200728d4c16b021e0ddc3d9862f234f18748d2c47d09b51e16028878504a1468e0e28250a3431ed424d879aa003115480047378b32071439b87cca33f10ac81c519ba33609428cec7d30979466e3c687cca33311042f0519785120baa87cc1c921f146561f581bea32704f4890519184860ba28c7c29704a146360e3801ca317126c079518987d60ba28c3c137003e010a7e4c13d1f9120062578800a30b1b84393518381b2205a8c0cfe9093603d4005879aa2ff126c8bec07701e945ee2a38410a2ef08d41755123846a00ba890c07d0215446e151901c8e931d24028510b893a204206ec0d501ba0cfa881c451082d43e6298854d0a3540ae151805ca047114c02d4fc980fa02a2725c5530421206e12c82ea8aa3154420c4817845a08fc19f481588a64402408c01f22ed202622c8e4a9003115487c47ff88b2448a3fcc455224113e633584f88fc7096c82d47e18cc6408a3eec03920551b6e3358fc88a9719ac2a545498cd61522203c3fb080d102e1fd840a880b0fec202440987f61022242c66d090919f6333867c8cf7199c33d467f8cce19fa334c6690db51b7633486dc8daf19a436b46d98cd21b62208c3fd08210c161778304881f0ff420747cb827a440a3d9c2f922351eae22a910a8f271ecc3c947818f661e0230cc8090c311d3e404874e8e6f1eac39b47a98f561ea23c6c7ab0f191dde3d587768ed71eac3b5474b8f561d2a3e4c7f90fc501e640b80788f8f205c40a47c5902e1f823c7c81b0f1d1e9e3ee87a68e5f2004397479f90021f123cdc8110f351cb6408872c8c331ffc30c44298f9210a23cec7cb08511e6e3e3842886431e7c190474f8f3a0c82398c79b064101e63a78078801f1cc400747378e6e003a399c733001d1cbe397800e8e5b1cb40075179807a00ec0c450fb827e40e4217810aa18719bc8615097877a425a85bc673216d439623490e4855f19c415750af86ce42ba839c57b20e541be339906ea07b19c481e5049807a412280cc66f203140c63379030a04b19bc812501b8ce6406a813c673204d043601e810c821300f4084410f807a043a088c03d0221015601d805480bb00ec02e441d87fe1072377c6710ddd26be1a789ae86f70be41bd46f78ce21bda378c6710de1042e01e810a88db1004236404b8072012a022c03900891a2e337868a8d0f19bc34346858cde1a1237ac6710de9021617e8084861f0bdc187455f8ce6157a7e9c6731fa5158e33985628ab719cc2ad4fd18ce63f422aec6730ab91586339856088370ffc20d441787fe105a28dc4030a35073617d81cc809300e40244fcd8cea3f32246c6750919125633a8494891f19d424744938cea124a02cc45900b118ae31590fa913b0ecc44e50458b124112585c667161545de08e80772197432c02151758ab208428b9c307014d45c62288446a2b3129c8ac516f81c208fc017516981b600bc11f822d21d645a40dc51038076440a8b6c42b086e13528b5c29b067d45a6875803b05ba01528b3c0db005d45961ef82a105d1414e829821c808f00e42258046a2c7090c01b51618d6a12fa11dc23b067d016601d82a500b1457e2be85e0a2bb1964367515b82f20cfa8acc4a50c71455e122833ea2ab0da4394515384a6454639a8768a29f0c0404a47a186421ecc3d0511d8e4e4474394514d802e02aa8a5c5930b2214442b151498d021caa02bc03b02fe015a8a3c401088d3f767ee8127027235427eecd5b023e35ba3f9c2f91fb91f5e3eb87f30f75333e8a38d35024e333a8a3c12302763a1a881c169220544a635186f28f0744a43c151458156055a725c6e3054e179a1bcc2f907960de2666ce4b025e04640998ccc9c97392c09d81271981392e67081231c9540863379020a2870be41bc437785f20dda775c6b10d6a3baa248c67509211fa640487e8a2830d84017513f847244f606f802ea2771a0c3925139817a0f3c0c3513781ea002412a5033807240ca89acfe90f4544ce05e90eca2630cd41f6512f8cca18e2896c207055544ae393872306c60fb23a9c8010ea51d863b0912990221ed2893c0e3064e0aaa873c4a321cd431e33a90c6a24b)) (q (ReplayFast.packedGroup 6 0x81c19f530180664bbc8ab52c78caa150a3b1c165219e1d8c980515189360dc49a89151258d4dbe19c82aaa6db0d9419f536b89024084017536982d247aa9b3c639224a100c95447f189360dc49a880090fe1108e1ec8422a58f166c963536586b60c2a9b1c06f1d914d868cf81a500a946061b8859b23014d7e15191e8a6bb195c4d44d1984d234628c9c07d232612c4824935ba43a11e405453598a22156a9abc42b0091109611f822d21d60152211c6b3074d002e211800b084a4d441b893558ed24d4e39a8254a6a30dc409380f4a69f02040b3810aa69b0d64185534b8452071c0f9534980f6035c05553478a7214cc31c52ab885e4aaa9a2c34906094d0e1a8821a8f430bc41dc87a08a97143c2a55341903a19a299fc537089a0a048e544298b3209ac1b884290f3a1d9c39a80f500124b628b0c133093245823f8cfe9202a03cc127815b0fe14cf620387d709754cee1e182aaa673031424752978a6e171a18bc4a309fa4a5a069c0b90909032e069831701954cde1a4867ca66b0874239d0810cfd117e22f8472a66715dc841517187fe45c2998c36107e14cbe05f8490a65b1f14402532b83a607541d5507ba0f60c12994c10f02160f2c1bb5327802e07da992c6410cf94c8e264865b0d8d4c8627583d30de936c66d88d8b1b2214846c94db19b6214942938dd09b6336c42918daea63f01a464e4a91872e0e741c58aba93c709ac65249df95222a244ef837d13c52a265488381070e2a228a4c27d2565432654f857315452a6e03b801f01ea43240214a9193c22a1c1c98a90952f1b048a44a8fa63e2a6c547837d152d4c7e98f8a9107122a2298fc383072a2a1a98ec0b921114c6e05d801c965b01b40348b2c96f74c545bd53198602355a98bd0c500852dee5bd806316854c56036806916554c4e0348c98a6231dd4987c74500854c362979158a617030c00e53098aae10726d2cda51a1a01a46524da580da018c6d2530784e209d4783530580da368a981cdbd00d23d52980c02b00a14bfe0138406a5fb284450d8389147d4bee22092f9885e1712935c64324d51fd640387f4a5ef110421b92f58ce619c42f0514f80ee453a979c5810d154bc62be906e94ef02bc05482f7251d29d653a85750af22bfa53aca770ae629d226ec02b0821135e26b842f09b94bbe05e803086f31a7c1bc4ff9806200cc1038ff8a5db403426152ad821e4ab408552eb82ee05c440b440f8056103a974c4af02da13ca260d17f012a0e2426052e78d6a13028d7c49b235d1ea63d487daa5cb0dc43e6878d04a54b8e39f8042a5c3101c3eb84bca5bf036c1ef83e5241201ec8f252dd889a40e28d4d1a902154b6e2108036a5b3166412a52d7806200cc05e8816a33f467c80e52d5869641aa942c4bf250a1f4a92fc44d24bd41c622c901c819f0c1483880cea5a7187434452d18b1a40922e7c63f0cf1171e2e384310b9d40f634c84e720794b3e257810ca59b0074878820b067d41ae111906b07b93f9e3188625041e3f9a34dc69b0d3a111a965c3bd0db115a62b486daa5930a9c0b9805aa58f0a4412952c589321e722a8c41f0aa14b0e225814d09a94b0639487270ca2409295fc6430cfd4af61e09142a57706d41f852b98d221b6295bc7390cf94ad632e89a886f303ec1bc52b38b42172a958c6990de54abe24c84bea553128c22a84469fc31b847f0404b84f6012a3cbc77f0f2d498e93191208a5b0874954852ca55b0f2c3d952ab88821722954c7c50ef54a9e22084d4a54b13f48d852a386ee04428d8c45523614a86214900d09754a7e337858ea417173c2e4869b24154a7611b929b84fa0baa94cc6c30a06136422085c48fe30a3402d477787d60baa39bc07709361cda398c7770fe101e603c8730a52f1b0c26952958f6604420edc1c503b5472603b91c8a52712bc0c752918b42179a93fc66124fd4a3e03d833ea51b44f416c80bd005d4a2e8e680f49ffb00a47fe527384b216643e6876b0f1a49ca802d00503b54a268b5928783064402939d27301e14a162cc879aa50740b41bb5281828640e293fc1f120b949f637085e0a4f744241e7901ca4f3115c0c2910884a31664128527782a640e293ac23d03ed49b69368406a02f114c80b527380120942938c44b028e40e2937c47123b649b63eb91bea4d70d2433d4ffda3ba40147fe52698f06102291cc0772471499e35283cd0de149961ea82e8a4c70f2c08751db804e476a930c45702fe442292fc27f009149768068428a26744cc018400f8ece003a92dc46f0f72101a89ed16b102e44f292cd0152025495e17f81d8a4ab44f419f51578462455a8cecfe92339494e24e879aa48f491c8915017882e405c20c516ba20245ac80e525188423fc2927c35b061d49369078042a4970a94153833ea41b11d490652498306061419f5247a202407406f80d722d70f3c8b5524588d21242921c145248301f4087523f888e043c3538376a47b121c236523b83d2007291cc15f093a03c291bc59b04a148d622c9100a2b705f48ad523380fa448426d9231821e05f43d950538402414c27c522f879a1a941bb522d8f321de4111522587fe4892915c5a1200300f4800455188a21542914c7350e65489e2268281009548962d09170a4471d543a1522184ca010a90fc6c31ffd480632b9200a43b029c33180a8a437) (ReplayFast.packedGroup 6 0x2276652806719cd21e601d90b111e200e4843892310f20b7c1434879849223421a8c09f01c5086e04f8150831b0e5c0c68351127e22fc449889d118606341a8893f10f2264c0cd88af06960b4401c8289039e0e0c4918fdb1292265c47886ff03fe0f743d7877d043521e685c8923005e4ad443c48c3872e230a45fc039072e06340098351127e22fc84548c380720634009908a917f435c4d28923005e02f4071809f10f30e044354351915e00f401c80130076230c0e781f7210e0a1c49182b505b60bc447881ff076e21e4449893b078a061c4b880b1017a19b441b83511fea4d0a43cd0871246013c43c8197032a2d3441b4879807a00ec1b88d64831b22bc01e8013007607d40178879117e063444948bf91a200f401c803b117e278c66c8c9502ba330a45fc8d1117e09946c98195169b25e4435809f214121e64688879002607d482c802f127e0b845a68b511126066c1328d938072099c6734b51807a00ec89c4b4d91a2004c0fa80390076278c66c80671929278e01d89e300be09b46c949e384da3aaa4c7c643266d221611a81f4872f25e41cb8885036e263c017498b899e1b32442c88513160e5a4c7c039050e08d4144498b927e4b44485837d124642e41ca8992929b175c3828697259522161cb888505d200bc49f81b310d625241c08922929300f487048c380720a221cbc01311a221e41cb81f5005e41640db82ea872f234401c803b072e224c4a481b52162230c435494991a221e44a4894d05cd252601c803b1b4a09b44a4494d927e234443c81930076081c5a6899716a2262c4f182b30ba225341a1834f069a242c4c788370b06195c2a14b51888a10ec01d85450bc20acc4f1c3c913c52d36468893f1fb6278e1bf8922872f23440d781a9072e24fa4a6c03d076a1c141ee87ad21a61b6434786972286248a4a4c039007641646d2823d0bfe342a498cd4d04ce33fa1cbc39710d519a63488668918723c4020804f13c5213616282d705aa213245dc3c90bcd221601c828690fb004c900902f03ed21e615d82cb05922136478893f21c622ba414c65120c11cde01d8dc10072018c6984163804a1cda075d37b00724e6401c937b007a332c1b8884d02c634cc90080eb10523f6c85c89489053245c494894d0e061974498891f099e4182075c03926f600f46658371272a03ac84393891185058e01c937b1a0a00f46658371109a044c9ca803b193a0bfc222843b02c60e943d18293051a0a5c69885e71fb6245c1f587130e324e32149d0151fd2094c1278427001203d20b1c0eb00724dec5a88b4d0076327401e8ccb272a0dc437c816325a24e5a0b1c03d1052230c1a69043134a0f2443e88bb02ba058c149484da72a00e401e937b199600ec64e8b4d16a203ac4428849104a41a443a803d06e24b4442a88451fb6421c82189a506a221e442c83c910821bfc426815d02c64ada834c885007200f49bd8ccb21724372442d395007200f49bd8ccb01d600444429069270e42740548119024e337c85a8d28a70f41a401c803d26f6332c07581190382337a834c885007200f49bd8ccb01d6004408f8127196e4e1c6944885807200f49bd8ccb00763274219939b20d21be49008119024e0dc466f8d2921ce34ac0b28945210e06bc4425069a73a4e6a065d06901954e7601c937b007a332c9ce8d328f8f1f1c402539d8232049c66f85031a514e6e01c803d26f6332c221843309b2049c694539980764c7a9cbc0eb005d4e5601c937b01d609741318d05224633ca975d2eb005d4e4e09181351bbd4e46422857910e14e362218433007a00e40a88155014a134a846c6970cd105860b08e7c92ff42344bf53418cae4e323a7c74f268145e61e283f09067064c8bc8832a71f0d74187538d86ba1a2a9c5c35d0cae41729c3c4c901514dfe222843304fa172a851d0a310e14dee134937b01d64dfc9c39389a5a200ba9c3d38706e2230a9c3c03d134a410c43e83c9009e22ea9bfd37b01d600f401d8371005e0d6496888c3210e410c1bd88c70792187445d905d0582448c6ce52d1888a10cc01c835903d60a2482e86610cba171295bc28f052542d60758443086613640dd83c5032600441ab9209010e198c018802f22464b449bf90b507de20a446b88d10df20d54065863f256d4dfe1ab801103d648229bdc03d0076018c6b640eb81d64e1c9bd4961930612e44b0537b81b64e12870c3c92085223e01e8039111d23b64768d7d02be36ea476c16502ba3b62447c15103664dfa411c1b309a503ae06482ff007a00e401d80eb1ab232746b6801f00ee047404887550ea31d0c134804281d7018c8708039007a332c65b9387270a344c07581a5023e219a075c039004e208c01d931f1a0a00f4665807716a64e1c9c280c905fe0bdc221843b111e059402790e911da13dc7ed83d1123e3fac07380eb053a024469891ef0ea1438601c803d199632dc9c3938503664e2427f937b0242344c23d90e0a7134e1c9c281b3035a00e401d803d199632dc8748165023e21029c3c067007200ec0358c9ca70b00e401d8d7d2707018c66f537fa6fe055a9c0c1c5200d4dfe04f844308660d6c18792b50cc6134a9bec65d061d4dee01c803b1a52018c6dc537987fe1004997537786c61c5c86f537582d204fc81c9373885644029b8c3cf006200cc977913301be))) (q (q (ReplayFast.packedGroup 6 0x2e568ed90c5230d2e467798ead170f14945bcc1c512152dd677281371be92dc65b791e9053e0a6c40a845307fe00ec94c802f21e2037c89e8c4f0ce610725b7c23f048647a414f829b102a114c1ff911b007643c4627841d0ce614f45f94b67884200ca5a8cea71dd22c9e0e29236964711249024b218892171422084d2950f10ac882475180fa48c4890431b893247ba18cc4572511057e24e815f01e50c4e17e82f9021d0bd606080bd014d0bce880817922d50bb6036806305ea1d445bc827d16ea096418d831905e20bcc011806b16e20c4c5c382ed00861d143ba8735150e093c871878f8ef21e3c14c42ed96420bb40898123026a2dbc5b384a91fe90c4e189831b06320bc417780230276010c59387450eea1e9c5a883a9074a1acc83542f580da2f24224875104b20bd417882f300462e5459180430e8a1cfc39a8fe904aa093c8718427051a03d402a901d02d211645ea4b2384b2044c09a8123173a2c8c2548169176204348f8805496470bb45c88b2322d12ec601184a902d21f2c8158bb124b2438a5cac06b179211243a8825900460fec987911b17f2438c2cd8735202a1e343e68745092e010c0898123026a2ecc5ca8d9300fa05f4964810e973b04d40918b9d0f962ef25e4c06d17de30845f7875104b2309c5e480230276010c3a2873f0e6a3fa4834911b216a2f525e4c0231792010c3a2911b0e6a42d46374c278046316c6138fdb8276010a613c16905e20bcc3a2873500aa0a341274bef8ea20964011930f17de04ec02187450e6a446c8718bf897df01ac5f74a8786260c6c593822316a1015e22b80568ea32a1c031875100da2de23a8c06d0ea127a60b491008ea32a1c9888fdb05ea0bc4011921b184e27a45de8123093a1d4407a49e9a436309c0728141095205a482491f3269e043440a9101010604d422c849523ae09a44d989e909c227ca7edc06d1fb54cde11c802e9fb74c445438c21984204ec0118fdb177a41a43a8c7670ea13f6e0b480e51fb6440421b91f2a62301b4543930f80d62f825e4c123179147e625991f8a3e72ef48f98b9ca613006c0f952f38a0a06f294fc07d0221422e1e087b2a07f198482e4c898c3a18b429f4c7f902a313c20e46d58daa40fa627c675018a0cfa5c0c673253d2c9e01182752622422a543c0631702446c5438b27085610e42e485cb0a3a313c361802325e6446c63f86091911313e2e4851d0046313c979c4090f7a1cd485a4c4f804631bc134813b189e010a95fd33105d52fce01d91ab102d2ca639a930e964f4404543911b05ea0bb41fd8bf3243605a495f8b29164e2c8c24e812311a12fce0358bf90bea2fca964c7b320254afe880816f203a0f3c40b916b07ca0baa95dc6590a7d2c962298420950f090c172829b053e0bac0358a87164a4402543c2f105de10ac21c85cb23721ecc4498269150d2c9617692b7017a17a40d58b25206d4ade121802ea533035c0174bf980d62fe2945c0bd22d5464e05e80e2a127030c849490b8052242a8c0c13d232545460939180819f0d1c0674a9184ba4542544ca9115112a6e08e8a9aa473112494c51bb805246ea84dc27d213521f624d9350872f406443e400d8e0e0e5a005c00d0015488e1ab92baa38f00a48ee51b984fa46e22f4c3c50bd11b6e2b386daa11b0eec846518d8c864d128c1c451261145fe32a92f2a2870d2495f513988b24b22400c16d10014466090917e89f315ac27c50f98e36430a863c0bf218d169e2d390f8a1cb19d487250af8ca642ba882c4390b95438e17882f321c3166c12a50b58b3642d286ec74521af166c9a9509b8892090c29b81fb23da07d40e381c90b8e1b0c84d90b9883e158c900858ea137426c01a50b585e20bcc1348254a15b02f40c750a18952050426c509ba186164a825c3c305613f6e011813723b6412c7ed5069824a41a2849c0bf09124d6a845c02305e60bbc292827503b93f2606d8fc8a0d30bd417891c6a0b342b42f050058a2215fc7e84ff580fa043c89083cb01b64d3c8f24c4f8e821ee42e4851d189e008c2044fdb85ea0bbc23880949b2705148824b8f8eae02425a8c2f305de00840ec4b4da446024212bc12d24dd03a601891830065024e03b87bd0f6a1eec39a879b0eaa095c074809293c72d940318b8e934b036c8914997879e0aaa4c9c3690d1125e60b9915692e3026c00e4949898a111a49fc4471277100488c4923822a48e2354c3fd09321e6a083c1070d51242e802840891e30434088807d02b117a60d593308bc717a421c85e291a30dc42cd928a918701f408445df87fe46322edc5db0bbe111a45fc03d00723332457c6630146493a447c09f111d1b6e10185d50db521ae31f8577109b0d4c33d47378ba21b621cbc63d0af219ea0c6c18d088a10cc2e28397007a411c491884d21b10e5e0c6844508660e5c39b85cd002607d4468803d208e248c435893f11260e14485486b807a411c491837f11a11cde0c68445086617140c6827d2172248c39b893f1126242c1c3886b213625e2449c35710f3197482e48378e3a0d8c7ff4737a172248c1be80eb12150e5e0c68445086617240c68445086600f416f893f0b8a4b44823890b06fa248a0c6c397031a21e449f88af03360684449883716a21cda457c39727091cde47884450876066c44989792126265c2f385d70e6d) (ReplayFast.packedGroup 6 0xcfa9e1c52512154e360e381c90ac54da60368182a5ef4bdc87f52c588a610648b9d1e9041e265a7b2c45913d138ee03f8478986713fc25187f88ed301dc08f830101e21da43b280c927193096004919a97a317742c744bda3b61f5c24d8471024212f20c1c18327a22f446128607185717bc7ac4c2597a23d5c2fd8fa897a32f446128c3298530a3485a4c25a27201648f5816f1852011c61285ff093241c4146845907f61664962879b0e6a1ed483591db1856382c81d9167086243cc97a9156985730b46178e0f27863c72612cc25184631e49ef4c29a43630ac6148c790bfe3d92619c059227230cc61891eb1fd605bc9c2802f18f23c1c1098f69190f0714292826312152f463038bd098f33fac607d157005d2f4602c913908b20fec023907123d64da4146815b02de2f449f08c790932183c3068e3b190e4e14017915725ea303c2ca825b27b1321e7f581ad035619bc3388729190d38ee023936923d6056c5e88059227231f474a8feb0ec24e1471d814922e54f8e21091109e5b09142104c79a436016489c8c791fd60cfc9c2802f1e5a084c1228b791f714f8602c913918da3fac19f9385005e3c9c109824516f23ec29efc5ff1ebd4f760f580ae8ed3047c03b81bb0382056c1ea80f10ed21d943d3875307560254356846f09ad4f6e148859b27b307148cd4bd197a231ac879876120762eb25bcc52504b62de29e8d3d11a094f5e84e81f6a7ab0dc44f053d38e260aba9e8c6071a5d4f3e457830f0cba135a9e6c62f0ded05ce01d83ff08a647a440a817321d64b3410793cba1ca10729c2d3c9270a00bc1ff8453246208a48249212a793038499b53c7893610a29e2c3c307dd2d665ac8b5721d54f0e8b380db045208e49c290eb10291fbe20487ef0b714f0603d801ca77f3fa443e53bd878e1bd29ddc14300894d9e35d86c126cd1fc609387f0a5db476c238812d25da1eea9dcc37121c14ede2ac841ca76b04649d9c37102bd4ec62388ed6a75f01f40c5436f86de093a9d6d23d0c714ea6341858ea7471ef439a91a2a4831b9c3554c398bba107261ac14324811f9e28787e70a91060e0c193a3275230cc61c85ef186930e622c8c330ce219bc312861b066e0cac1f6860325ea30e421887290e4a40e426786cea75301bc5f653a78d9e1c929d1c18327432cf40378b44a7371274214538987fe10828b9c2850089299606f91728c03071c0fb41838c0229949c481830c0e3ad29cad05d26914dbe19a936ea70b00c49add1b3084149ce1e283ec9d53149c2908ea8986f1274468418380de4e8c2f78183186e037c06b8c1d1eb211648f5805922b64e5261bc06f274617bc0c18f5908b247ac93d80bd2751060e2f78603274601bc1fd845724c249e4943901d051a4d6c0c18c372066037c60e833f054a16647848e691ec6071413391278936466a61bc4572212056c93093848307115c80e828d2212056c943927924c20fec01d823d224e40cc9cd81831cd23d8c155849b023649cc9a54183847a00cc22b910924f200ec02c82c7030643c461b857d2741449e9d39126a7571b8427e8728a6b710849ad53a9831649c47a98e0b04ae3d429c2d3851cc23d443b08e0aa74f115c80e8059051a44240ad927924c2398460e82c70b32382c3b0811500ee3d44225804904b24e5e1b89153a2a603ba893c457203a4a1c93c91268307115c80e9109250e49e401d818327364e5a9d2c1c304a14d6e019836508ae4a1c80e80e31ff240cc9ad53a380de00c421091b3262317bc9d1931120394e8e22c8f58a74310fc93e539f810200729ced0810cf54e6e06f809f013640e421692cca7330bdc9cbc2fb03ed4d6e01d935b0c4618c431a90f1185a308c29d86cf0a421ad44ca534d83d64d329cad27b031644229c4d3891db9473e3dd830100ee473a9c6c75301214e260378f56a70f476c7cf538588964dee1428048a6b7115c93c9287246d4d462168048a4bb035c03d80a8a46f08e4114833ea27f0a348354a65a4ba3412163c183227e48da15cc2c7057229929a2c0bd067d4d0e06b807b018d4c461468f01216b1e2c3de873520d7166413391a28c03180485a906b1ead4c3e24d812708514b262ff85ef1ed541ae85a845307fe4124835841f253f17fc7aa52898bf618347df50b58c0e42d291bd299031542d60378edc8c03341430090b48307060c91b513fa27e456a92ec06f19bd18063009259883e405e1ff9049202d441611c9104a487005c0f95237a27e0cfa811c2a720451806300806f19c948c62298c26a40b00ec8f9c3ff21e11cc639885b8a3df1dc40ee5161a4ba45828dfc2a7030a01723e9c6a90fa6458211dc22b047546be0408110a34f12a426d504d8aa64132882c30703e5438e24e91cd124543760968471237d4316254810c932f20544cb91e8a16b01bc673506ba2124dc480e50698952490a824c03b21e140ae1e282e6a01f07ec84e82ea9feb08cc18381fa9be7056494f815498df008c0928c6f201e010a637c49b024a12fa62dc42f0882172a613c6730cea1072610c16902192fe609d81351be52fce23184788f9705a43e584a902824124086808317920ddc3d991a697df010c862840697ab008c091837121ba010a5e4c29f02e601525decb6f006d1d868ed8761235d2ece1f2824105d52ec662e847117492e7675685f71d5d)) (q (ReplayFast.packedGroup 6 0x43a2cfce25172a3e7a2cec4711f3d089e1198227067d0bb603182ed1b790c0e13e91ca85db018c5c482ed060511761808a0c8607008c6ac83030f7e1d1c13493fc8607476c6dc42ed971250dc0118a150a3a10243df87470f7a1cd43ba82ed04d24fba176c5350a5e1474224909b04860bb401182b516d22dac5b682691aa64564021811303b607140ee8387068a0c0c12a824f0b3a167c14681ff05ca088c2df877909b61cf422e847c942b512484d844904d2090c0118d5924ae2c842818d8d1b8604d418080430e8a1e9c2fb8dc10b4245942e292b10d5a1b1426783ab06221c1450a4b2184d2008c6c681350602010c3a087b9080e11bc59086ad0d8a49941888d6d0282284292bc4490046128c27f8bef0d5a1b1492b926509a211f46b680832881495e01184a309fe2fbc26a86ad028249946b651cb846e14dc80792969b230c9c6c84b8980c62e22865c5c70b92472c17582e50b4620dc7e9858e9b230c941594b8b8ca21b2a5c4c26927fe2e246e3802300d6360c06d813b00861d1439f87410eea3fa43dc840708de3f246b9802f042608d46c8887d038a01cc92b4b8984d24ffca258b8b1712008c06d814b287606e48b3904f02b608d411f84ff24123734039807d1ae6048c24e90caa89701ac6c153ffa7fe51260358d7ca88f0cec1595445838a2f52a21c6b3255d364e22490691b260f2ca1f417b82f60cfaa20c10b021e05aca1fc3770f6616942e2543d8882136aa1bc063286d50ee06d912325bd50e61e082e8a86f507c6df54358d66130aa19d2f5284d50c620f8416a85f18a423c53fda7fa010aa16c36901c550aea0d82e505d60f0c81b9330a8534804344865303ed509e19f93d105d250961e385e6a847090c5c2541f80d6094ca11911b283d508e129942180c635f2a0fc5ef1dbd4f4614e93d0a7c30bf49f0520f8226483a2c8c6730cde1642a0ecb7116cd506e17b82fb03e54f46150833ea5174a2c88053a7821e020c31c4a29945e16c4514531797f24c5a8eccfbd0b1e3f4c201913f8a2a111a7decfff0d12195426d4f33972a3a9a645c2f727a12f6e3dc9202977b0a3459348138e364802129c25317b62ef48f4925104a62f6c88d802304da204c1f585ef227e17fc799481384a62ef402a816902b62f6c88d921b0c06008c79a941b0bde10246458fbd1d3a1ed4212849d1fd2459c4098e42977b2f6c129938504a6446c5ed828d004617bca0984090f7a1cd42ff8bbc97b7094c5ed805523b246cc0d59190a7470fac8c851d984862f6c2d5803f27f52f6e12182531792446c90d85ab05364e8c7f691b317b60faca0e91d90a064e9c0d68feb220210d482453a78c36189433893a6a83b19bc2c393991fd52f6e12993a32366180c14d826d051a008c919941d05fa0be48248bdb087a05a4088541d9792446c7f5941b8bde32329d1c2530c0609b41468243223616ac01f93a3232f0fac8cb53a38b32506c9d1878aa83717bc79d4bd782d205bc9198bd693d312d422347cb93d210ac3e554198f062c9a5ded06b1e6518ae5e4911b08a648c48f48bbd08320a6c3158feaa70b3fc49c2842101b205ca99ac3532669505e29387eea82b2f245c08feb053646440d580549e6b149c2908f34a827149c2908f3297af2f5c5ec833ea8231eec3aa8096a81f1984927540d846e2e128d0d1a123b5502e245841ca81304ec71654078a4e148478e540582b603baa01c017015938c609a813b1c6150063de8735231d094e0318252a4cb048c02187450f4e48cc1b8828d24ca0e9a129c2530c06370a9ffc24322cd4ff609a813b1ab54fee14482e4a7f3044c02151898cde19c4394481ba1e23faa129c06304da094c01185ab103636c420487bd0e6a1dd42ff91891b21094e03183eb046a0ba4146917704b2008c9fc84090f7a1efc39a874700861664129838f0fdd4fe640d852127f217bc6e953f987d62e2c5c4823505d2459414e8feb22453f6e7ed8408a7ef0dc48c553f587d630a48c8481b90360fac12185ab007e465a8c4c5992346076c146821323114e968fc8110a6d310ac27952e38f6648bc393481b80c6206a5c2c41f0065206e11b83eb10364b8c5c2850307d62a5c11b80232322413c1469369064a0f3c18781bd0226010c3a287410e6a1ee4204851d274a07da9b4c3eb0a06413c8c88a97046e0acc19d832f064e071c074830f03ee14742c3872b0d5a4c462cc87ee970b4b8c281823707d6008c5c28b8323224594146829d24663fac6b681410381413e06d904ea5c708dc1f5881b25c53f6e3df87471fb54b8e11b83eb00460ba41468db9172a04ec02187410f72101c2378d5924663f246b6513f8a4e1e2c3de87750e6a29de89f82e90426076a2f1c2a10dc6178a06ec0dd14ed48ce1b8812305264b8a615c077186d2fbe01184d309b211bc0898bee828b0514254923283074da47ab936926224da40c193f3183e30749f58c2aa7e701ac75a53958f7e1d1c0978042a41f010c28e920e88c74d0c246862108c64e529f8c11d24a64b8a9f7c135008505ce9e4921b07fe48c48248172a24b11042369124a7db0dc414953eba792485a9f4cfa70a4a3c7a862c14121894b9e238849925cd4ebe03d93aea7cf07147fe53e58806072400e53e185ee02aa92bd25701554f7e32c85408eb3206436c445f819a1d6422f53d186ae) (q (ReplayFast.packedGroup 6 0x18ac3148b7117b72f3c8b34bd78602401a54fc42b153e474a314c4c50c5218ac2108b6f00762f241ff923123d20a6c5c8c81b005d131e26385cc8c5309a4262830304862f2495b80e101b22f3414d906506ee18a45c891008c53090c5e6829b01b22f24011803b086a10dc8788feb282a189c314851d039a102400e87bf010a1d1c9fc8c20972303841218bcd06062e425e6c05503560ba25cec3eb0a0607025cdc1230276378254fc5c505b606e454f81be97230a6c14682431792008c88d816f02d2014c5eb939300861d143a087350f72102428e8b8122d62c9c60144c5898a2e425a8d29924a92c9611a8b992396448c14d8b24898b01ac134862b098a2dbc5e74b1d886a474c54386590a7e189c28993c1067d1d4681f88790b8d13163a884c504fa2d4458e8b9984fa506c891829f0536507494c80df0a6e2e0419f4b1d807e2fe40ac847b16392d46262909b22461d4414d862b04fa2c962109231102a02f4a154b1d8ff6279a262c4c508ae44040bf875105360a343158023007e446c01d8b1d283a2d440a88b990892128c203846f09aa13a4210841d07fe44fc2ae4b1d898a115c9438751053e0a3488d8b1d16a22fac5f6913c963b18ac20f84c50ea20a7c0178b9b257e446c14f829b08ae4a1c01d910102fe2c9401780df20ca2e6c37884a3173a2c745d4d37909e12e7601780df223600ec5ce84490b7e133c8ec4b9d8892440414f828d0046446c01d9013202a2e74204851d17021714946843f21e12e763df874700862e7459381231ca12e6e251844909fa5102592c4a308920a34011803f02a22e6420484070a3a11bc5c090cb09aa136c27e85a58b761af436291d9088e0c8c49d44c5a23618ac3a885a5283a2c941468b5108423b6c262911b051a3b6c8808b5108920a7c14d8b9b09524aac0c5901b018a10725cdc3ff2202008c88d803b088e168c2ae841d018a43940c5923f0226010c3a087b9238e3a92262c62b08424404224911b0ea20a7c14d803b05b62ea422084a9094e062c37b8329066231fc80d85c5098a1b0c5cd4ba987fe112401184470b4616ec2ae841d018a474426d811300861d043dc91c70bea3ab22d2c7510b4a4a6401780df053e0a6c832911b06ee2ea403e8bb717d62fb41794bb7886e014c0884ba98076062c880843521e20cfc5ef8bfb288a2eda3fdd3b11be116963fd91010b4a0bac932802e8b4b1fec880911b0ea20a345a88449053e00ec16d802f017a062c07184a906560c8c1b485a50a162c745f78403087e16fc8fb45a58892008c36187250dee18bc30e862d0b4a11f48fb920f09b52e6e90f8ee11dbe1b5476c4b1d8892111c2dd8bee8ff7446c3a8828d053e0a6c315805317b610dc215828d16a2107c01182db17361fec039850b005e2fbc5d480c927de1b142c785630c6611f426a811300861d143a087350ea62c7404883011d492d460118bf9179a010c3a287410e6a1ee45a891db1bf12f6e01191d30a3a2e642044b9b886e10ac1468023007e0b6c3fd850b17de47c4088815122da11bc2038b998f7a1efc39a8747008604d458ecdf91bd11fee21c843708562e6436185c509b614d42c3847d279a1c923a8c26917221d4480e8439085647a431591b908411d468f4862b179e2f6c01f875127f600bc06f901d08ae47a4a0e9299092600ec21a90f1087210dc215805500460ba41e283f1031601f400e939503951d46a0f8edd17b600bc06f901d08ae47a4a0e9299092600ec21a90f1087210dc21580550c56507c011911b056a0ba41e283f1031601f400e81cb0f7e1d1c3a8804283971024203851d08de17145c0846d0d7e1ae48ad81cb0c711d460e1807d0df215940898751021e2e6c2e2836d23ae07f4106851d0b0e10243de87350ff6438475647fb9216401c1a2822307421e0440787fb24d6184458e85d3163d2f6e8f4862b17562f3e1218420979b3ccc6f44bbb86024e025d5d293005d2ea621b842b004614742df840917de4c5a5cdc1790da2043a5ccc4390856008c01f811302b2010c361874117b617125c8c06b283e3b72551c5f51ded2a7e26781568c5709a47fd8b910c56446c019902717320b645508b9b0ada159c5519045153d2e6e5cc82dd05b208fc8888bc91fe2507c01183fb00762e6c5d491010372044c02187410f72102428e91d327d12ea60b78bcc9737232c06c90f118c2205a5ccd11b0426444490d8ff100460fec02a816917522e6c5cc8424973705a401183fb170e2e6c6098bbb27fe302a5d4c05502d2486c88d8ba9175610925e6d21b223605a40298ba922d62eae63b8bcf19064ffc5d54b99970e2e646088c0927fe2ee25d4cbcd175232049ff8c74972309a47fd8ff12236512c109806b172217d476d544f81ae00c2a25d44b1ff650740358ff122363b6c752828d0046471c3de87bf0e6a1d1c02181351bf32c9c6fc544da832471aa25c26900d63fec7f8944b04263b6c5c38ea4a8973feca0e9449a52600daa20c6c317dd4ffe2cd93f09fdf3fbc59353ef86d2142c9f750658c4a41929fec28905c14fbe86186890caa134a949c05505d2499605e925786c2038a8c5c11102ad0c6e7df8fb906363ec2515ca2b0ada28b25c4c13b025e35fa079c0ef01e600245b6c42704a92dae027918a96d3048c09d8e8a9643048c0978e4e942b089c8ff473da526) (ReplayFast.packedGroup 6 0x3a0476e811500ee098c1808b8f164d051e0298e250496014c0a3844b02fb05f49c34147a072012412c86d5028e50649c346d59f4a0fec2cd81c52336127474040978496090c01780c90052014c8cf901d00aa044c22b80bd23260c940c581471c4a167420387bb0eaa0c0404b424b81e2092a2cfcc292039092e88d81cb898a34c20a2c78b0f7a1cd42cb85270052071413380f5a5b2401c1c487ee81e3014c26285ef1a5d014e262803b24be05145e4805301ea26948b38b41167e08fc11680f081eb03d4029814524be13149c28cf281eb1b54029c14500a62dc45ed911081e310940e5921280a7073c0a28bc92436497c26283fb2236014c109823f045a090c2cf80f1197a2d845af8d411a8e335403b84251fd643ac8e3849d05ba1ed40e281b91fd2494c9e18113049603d2078c145039e014c078859f848608b411f8bc902d2440402a82d9164a474c54382fd0102196419f86270a7d03c60298243098a497c0a2921b176e1ed41fd859b1996494c6954053828a014c880816902b6407414d8bc92436497c262911b0b3e1da465e8b6116be35046a38cd500ee1d847f5849d238e34ec3da8fe901e218240898b9d1a9d1da62cf8053203a0a3492f84c50ed1167e92f84c5223634c40a2921b00a644040b4901d05360a345e4925f098a0fec2cf8a9f176609642cd81c5233634ac24e8cca953f05a40b792130f062d6454f8b30964b10e421b842b179205a408892a319121a7c2e24b1d8f6a471a3c1cb39166e0cfa029c45300a62d9a3b4c2630f05014e0a2921b24be1314029829b00aa4644172815b02d206bc0d38259199632dc01487611a5634a424e876880a7497c262911b0b3e014c698459f966a2e0413181c50b3d014e0a2843700a62f240b492b701c203647f5906505fa4a8a029c1452436497c26283fb00a62cc45ab8b37153f01dc08f8c3680a705145e48feb153e014c7e54a9f828a10e4014925f00aa2a7c146851d081205f63de873504c62c9a0a2c17d24be131488d8145046a090c67e85f519f105160be8b25028a407492f84c525322e645e7476f880610b421f85cb2576172236ac3030da905160a28259164a1dbca0e8235283a08b411f803b086a43c458e829f205601523b7cb25028a0964121876f05c92c960be84c524be2c94679417d84c605160be8145203a0a7c880925f16e213145de941d084208d49778bcf038a2d6a5ded01d053e0a3492f84c504864a645cc8bcf18062ef428e8b81169e44f2601d01d053e446c5b08b5f22792f3e80e829f16822cfc89e4bbd805249a4593414582fa05143b7c03b086a43c492f84c505360a7c0e58b5316a1072e21a90f1046a08fc12182d91639051601d817d086a43c422b8439086e10ac5b8925f098a446c02a8bbd048646e40a2802f253218ac17480c901be124c9d7818b07aa17a400e8d310386056c3b781cb005233ca3b7c3fb0f761dbc3de87350f6a166c870879b06da043c08981a319c612646704bbd82fa497ca0e8235098a33cc10984c50f9707143e5414580aa115c21a842b02fa497c262911b0076090c94c862b03164ebc0a290691b260074237836d0a3a070c2028d3121ae1ef2205c7b90815077618081dc8f0750645db417d964a05f22cfc3010a3a401a0bec4c524be167c88d817d203a0a346798c03196e476c694417d898a497c2cf845702fa33646578cf504ae33da0bed11b098a497c698859f0f062edc3de8735177a131492f859f08ae114c3c1911b038a34c40be8c09179d1e0e88d84c524be115c6988439086e10ac121862b181601541468c211996056408687b30b8a14743c14c2187f607142cd919b0936127469a4c0b8486014c5d54c09838a34ac2cd83fb093a1f343c693b88b3f167c592c30304fa3fc42108b2523d1167e92f84c50b3e33ca5efc4c519e51b5626285a5a4be33ca2cfc5a50952497c262911b0daa4074880828d02fe05e42cf8c08976f471c696459fa236131492f901d1a620a340148b270f061e1c28e87b924be1314203846f169e112480e8ffb083e090c8658b81223600ec2cf916b0b8a134c2d1850b1fa64ea236ac4530daa07142d2842102fa2edc04090ec976f0a7c2248bb706ee3224a1f417da4be131402a817d02f22f7c5adc21327862d6c5ae881697bf1084a2446d58b4a10e4121862b08ae12a4224925f098a446c314828d0536014c3c1851d23a62e04a1f85c505b604345db86c3099e0abc17e8081005e0cfc1b48d311a561b54699462984862eaa2d2d25f098a18a4679911b098a497c80e828d17be1694604cd2d238e300e3de8735164e34c22d2c4a3203a090c92f84c5223600ec7fd841f051a11240a887830a3a432c5c08c030b8a1b0c2d24c03805211242ca85bb2346136c92d878697bf0a3492f84c522362f7a5f5c6091a9d2f7e1fd8ccb038a34c42cd919b093a34aa5e7ccd10bea33523e5d3c31a591e0e01484090f061f2a49fc11919c918ae14f8055078a0ba2314c4c524be115c88d83fb0c5232dc6988ccb185634aa314c62b0c511f2e0e28b27200e0c0465e462b8232337a314ccc1025632aa2cfc6bd0d8a16ec49f44c5898a167c8b38b71179e18aa2cfd41f0c521f2c134859e8f9709a426287cb0c52507c88d8fa9283e18a40118e8102460dc45ea923300860024146873f00aa3fa4a024629898a))))) (q (q (q (ReplayFast.packedGroup 6 0x344a22ec42b0fb910961b88e94847f10349288037806e05ce0298c3e823b16648b04037806e446c0298f7e806f014c01d8037023a47cc61d411d80a600ec5ff83fd023a43c48798435203a0a342cd81c502e62d1c8199039009231040a18259224e2f0a0b9c28d17fe00841328b270e6a1d1417b82fd008601ac089900917cd04760298bff174204745a3925f0bde312a08ec053023a311490d806b17cd04761fe82f905fa014c08e8bc300d62f9c0a2c169220210dc088411d804a166c13293f0806f00dc0a2823f00a604740b985f51ef6090c315411d828604748cf4145806e08fc0a2431982460a7a11fc31916e22f248b39169102e08fc8f384628633115c9438319064a44f214fc021244105ce08e901d08ae01545b892d7031610841219298823b2dc414d829f16a2090c40b8421289d00de3b48bc9006e0474249802e823b2f242128816806f00dc0298e14806f1db401b80f10ed2486c029811d23d201540ad81691ee639ac132910a823b1da40b9811d102a10843e9411d851a486c029815b02d20994012811d221639b201bc76d02e61da420684210c52014c689803700aa117470a40378a8e10345e4911b05363fac2b0803705b20994550445d8ed22f240b78817006e06949b2813508b91f4e5e480e88c5305cc314476d80a63c323b4c769028a497c0298f7c8ed305cc2f5862980a63dea313c02f064e464a136c26704da33ba262c8c103aa234a249cfeb05364d820b9c17324be014c2f78f7c863702fc249411d9ce22c9c08e8b2883970714870417382e605120d1c49d023e05f61b881c50b36098c9aa917c82e72f240b9829b1fd64ada0b9c243179a00ba0a2c05301c2344a078c0531a250386029806b1d85025e0498cb3004a33ba049c021003e37f2029d11b098a025c02980e118d2024a070cb5f013343cc3ee4093812e014c049912301be035c262911b22d610ac3ee8d3080a7024c04b912301be035c06489a5046a014c0789033236a1f740898143085643cc0be910922d60f540ad85ef17ee2f4c63681a322a21db204bc09316e2014c88d80e12066189c04b8099028a3ab479b8c1318223c5c7948599063608fc18c87d31e5d0516014809901260384313809700a6446c18d8213028a504c3c587bd0eea099c0ed4145990e3efa04cc09301c2189c04b911b1e42024c12180e10c4e025c029911b18ce05cc07081450f161ef439a87750a4e00a40498243005e037c94c8627063245ac2158435207201240a1809904b2072c02a818b078a29da0a2c09301c2189c04b81448c4f459c0a4919f05b2011218dd41d0125025e2f7809682e719cc30d86270cde15042c7409780a605cc04b85f51e61025e01d805301262dc40b983f722365074813831b01c21da43148096863731ec62c90f10a4a151c4c64097847e0c6402980970b3608fc18c80290426024c819805307f6446c2fa8fb1063612643b887b50f9a101c3b5846f153e205c14f919f0226050c9d98e94953f07149a482ff04c607623b4caa31de105ce070805318c631940498243005e037c94c831922d610ac21a90390132050c0e5817300a9072e01d829f259905ce0498243253218ac0c540e1a23613140788cfd00a6352c61485ff1a8e090c9fd409381262a7c88d80e10395024e88d80931e42038607081730ed246d43ee9123034a4dca3b4c053012603840b9804726ea17bc3b44425845a08fc198833d084a484c16c93568ed3380c72b84bd1e4d05ce0708769224603640b98235179213145b38a79169e2d4c63c4a79846a448c14d8bcc8ed3024c5ef40e181e2024c070876914f22a7e3ee842b221209ec8da9123017a08d47eb82ea94f317ac78e476980a6389407880e10126014c88d803b0ed246d43ee9123046a10ac216844b221249ec53c805702a529e605e818b01f2007429e83fb08f64e1c2ce91930a0e1ed41b48b03160a29e42b8831a8ed3014c78f40e181261b546ff80e10b2e1b54049876908ae015c884901d02b60a347528e5500ee045413593968ed30fec78d8ea504ae438c78c92711ca9038636a809300a6038470146d5848600bc125d1b50fba10ac88480bd1fae05f2070c243005e024c02980e108ae4a1c07183611e3e05f613d82ea81c3024c0298fa51e3e3b7412b87dd08963e7a049c053223600a41258093008e4dd4070817d0a4e1e2c3de87750e6a42d4133828d14ee467c0d3805482fb39047da84bd1d3103862f780e101262f24125803b02fa0a6c36a83ff24622dbc5c846d58536014c5b3823f05b2012421590f3242618a62fa8c7c82fb092c0499375008e2f24029803b203a47a402a843516ce05bc878823f045a10942cf8c6d097a2f4a070c24b0126011c5e48053048600bc07080d926c20a3414d817d0b3f2ebc5d6833e81271b542cf86290daa024c125911b0856012412c87690bfe38f23b4c527177518a636a8c290c511b56049814580a6446c7d44093828a024a0a3c457250d025e2fa8fb88127092c04b81470daa44cc2108b6f051a092c01780c900a60fec88d8e250126498493893870f6a17d418d40939c4a07142cd802907f61da412c804908964e1c2ce80931d011da6a268fa68dab440440a842b0842012416c8032828f47a402a84212265025e121809718522eaa04bc097051a090c01780c900a6051c02b8e250052) (ReplayFast.packedGroup 6 0x4b45bb936c9c7b07ac6144205840a0072701c63f0ae619ea1dec5d70e020ef433d88190db91e960e2837117320e9415e87730f491a8635086ee9bfb008c7ed42b1840e0ac26fcc03b08b2402a476c431254d05864768e4902c235b26f8c3631f7937a61b88e729aa343dc7bd4d4b8a463b1a289c513039934ee569837d15dd33e6319862d096933061b88e46990f3aa42918ef0990b1e2c63e87bb084e443a63ec029282d27a630e8c7c8a33006c0e686330c5a14644f44c818c82420a63fd2c105d12a062b78a8094ff15e42b6857314fd148e2918eab0a4a3b22291c5210a463a8263ec62d0a8131ee2c190b698ef17447e94c75a1ca0072636c7f7103d31ae1b88e9698cf410c1e494388a2f083428b81cc97cf410c1bb807d09662f9a631d33f1d5d1f6e2cf87da98c305c40bb923698b30f141f74c3fa2020a0c8e94c3da222459c7969216986f112c81c405d854e0172619c1270052476c23891ce985707fc15e822298530d6443c4c219f823cd47c94bbf840e2efa60ec5730b9d30661e281af031d304e0f5938a95770e7c1c68aba9823416c82b4ac186fe0e641c88ac0975f11245d74c0d8c0e4a22605c607259108ae115904c9813069c93941318a6604c2327c07d24c50c1632783048127008c0494c0382ee30ca5fbc45525ed2fd613e9296801b0d4c00640c3818649125f3c03d247d2f7e03e9263014505ce598816d027e12bc2158173259d2f762a284830dc246c422a91988e8308f45c24557a06a2cd2297c52f0e8104c60e4855702612f6e14685e697ab05248da4bd38292011221cc4390b892f3e72e8f4302ca366213cc279260d2dc609682aa8fa72dc43e99236979b501c9f44bcb87860f3c0df4b1f8e1a2c7a579c7010e0a1bf45794b1f8e162c7a5dfc3cf189d2ef67d18f8108e238a25ddcf3f1ea211c47054bb5866218dc2474bb385ba0d7c9e240f1804603c40214bb1889a2cc25d7c6c324212eb66f992ce975710648028032973b14048c2431788920c5a5ccc37105261e8c1d24b97841a145c2af4b9184b64f6a5c7c03705d92e362bc926a970702fc20a92450abe083400e4b7f86c6194c39086888cbf06dc99883f307860b92182c347011a0c12232c27104ea3bf2051c47b00fa299401e8b710fa640b423280a301ae0cfc91b81c703ee007432f893a88cb11ec03e8463a05a487423c846508c52dc630d942e9513048c50bc1351aa1277e4ef8a89142e28241bf8a0a942f0e441c28a16962f2dc45084af195e22bb43828b1695e31c343808af096ef02f48804b759a0a018c6ce4b71870a0e7450d41318b46146a096d01d079e4402094c12916ea3392094c12d1a6e04a4716412d825a04c465d4b6b88921b0c9594ad188d2030c0424a638caa1a223c6c2d7058a298a2cfc76b0f1a44da0a2c59f00c62e0c01b8145065f0cbc196904905562b0e21a901c828b00dc2cf806d154605145b8802308b24074146826924662efa2cfc59f169d2af65b587b48b3f2dc45518b7f00d2011c5b786310c460cbc19683230c6e0cc417c82f708fe2ddc2cf8c3118d602642388c0d0d9e0c045688abd0d660e0c64283eb15852dde5bb925f173d2dde0139035089a2a7c92f9039009230645fe813f04b200ac0e28b7696ff2a8c5b7803916e2188c31b8b7f089a40d45c6847f207204fc5c78b9105ee2ee45e5830108e224148784b9185f20dc45c88c0508e224748784b9185f60be417b82fd06020dc447e801c971f00e417c8b9306e243c45d8891c971b011c5514b7f96e22cd45c64b6fa06605245b74b7798462efc1b88b7690fb01dc0e2872f0eca21f25b5cfe916d60a4a5bbc0770016003c88c4b7195460be417b8c4b16ee30540368069168e2dfc01c903526ea2ffc5e190f116e20dc447e4b77a4be00dc5a38b7380c62dfa5b8cb5706022e825b7c6230c6e0bdc17e847901592cae25782f905fa2caa5afc7c109b92d6e22a911e96b309f411b853703f5085e10b8b7896af113481d4b418b4211249544b3f81b611f259dc0db27c12ce617d82f70a6e49d259bc247005d2cd601b8182966304fc81c4b2b82da04420a2c2f905fa0512594c4a309b52a8e5948aa300de01b459d4b2995460ad4196832305f20bdc01c806f00d22f9c5b9818321e643c481a903917ba0fb416b890112320c041b88b9702862ed2592c5bf0a812a8e5928aa300ce2f9c5928aa300ce30740318b3b01322f7492f80f517e92c9601b8c1c8ee71dcc0ec4b03a4524b62550d0070f7a1cd45504aa3983a2dcc0358b2b24be02645c68b7716fe03d63c587bd0e6a099c29380290b32071407a4aa187124b6254fc03923e507760e2802503b929e613e8235283529de2249224944f0a8c22c85a10bc91f4e311863708f11db65138389142d1da621781108013008c134804317aa1cfc00493be8e8314d459146d58e561c9c34186e5067d18ae29a930c8c53098c8d14493886e136a231c377021d057e24e91cd02bd11763da9202881714945dd424ba822101a11fc35b279d05ce91784fa81e3102c3a040e184c60dc40e5405386a6087201bc17301c2014c61e803722462f2453c8fea81c3014c01b823501c2118c11f80f116e2491c22e8d1081e300dc11a80e12246092c0784463a83609ec5a3423f81c200dc11f924708561f74078423f847e038401b80530daa)) (q (ReplayFast.packedGroup 6 0x6dc58083e10a1927de01b892d118624fc58083c313ed2c0640b803295ff08fc0db80e294f7036c18749f7806e27dc4dc8b8f14f505767398ec71b5e37a40ae441b8836105c228853c95fb2984172493f95fa24fc6684afd824604bc7264ae78cde19c43914ae58d661ac47c24ab9949a1c045284aaf947e1bf45204aada24a179a536ca6d1c9a049c772442598d6180c2124a6f9c9a33941b88a6e95070d6c7f8905c94f7013c65149b786e205760ae89b694df09a44f04a6d82660464744473da36a1cf2102c5652682081239ecccd021e1cf4525c43722d527965178a19071a27924ecc5590b42114446b85e693ab27642bc856d13a927664eb856f149524b61e28ae291b7036c6664875a1b6236c496838b10e924a623686ab0c71235e33883c7191514861ad830f0c360bdc2f49037038e3aaa102c52113b2235c102892905ca07c41ad81e5031a29bc4b88a6d061d29be2bc88b094db0814184852113b2235c49482e503e22a040db857914f5297e04d93e512e20ffc2af492991ae276402582db14c20ef433089a90af215b44ea8a5f071629b246bc9d911ae29841de8661135224a2530c3c30ce6083c645492991ae0b6c4ec856500960d6c17b892914de2abc2b78a6094df29bc2b78a4b07162b92537c9d7071629ba494c67327a2406a46bc521040a012c1ad8a43155a2a0c330830f0136235c494892b2475235e1ad804b040a14845218aad15061984187809b1572235c46c923a95c71cf40c34ae1878a0f7c4618ccc9573290c124838b14052ab6290820503ca07c40c68991148a25c4290804b15c642741c78b1a86a306c41a84a8395c62ae41248aac93b308d41024521840a08d4290456b8ace15cc58045218ad608144ec81e50da225c429046d18a3a15cc36845218a422a061ad80e294e3018c535c06b1af5299e66e8067193129560338ca493b3081428e81f5038e14844ec9331066e50aa521c09f1fad28de669811919cd276628e82f7206e19cc1de497f92fe276465581271971276608f90a692ff04d45cd496186b60bdc187861b1fd6071c4424521836206ac1ef856b0a3a0814025835b077a19cc64581c70a4210d421b8a7f003a0434316c30f0c420212290c2050a3a0ef41ef86731916083c172827d03563cdc0e38a75115e06c48da83eb036e15ac2b2835b01b63bc4187909d047e188430e861f0de2156c2ef8415010a4ba429089bd0c123e347dd8faf146e38e2290c62d0a4250dc447c13b026a385a290c7511a72148468a4751827217dc65e462d9c6232fc69e8d4d146e34722b5c51d040a22bc1ad8013007210cc221888f0a4607d413e82db077a19cc2b5830f213a187426d88bf036e0f7c1f5896119163bc4378897f1c6234f22b5c673111e11142218433087608142b288af06b60bdc18480db117e135426d871f26621b24199862d284e1572102c0eb0409148e4388577108908161ad905d0c3e186c9b2809f11264e2c81f85650096081464583c507860f7c53882590a4627642b5875115c20e2c52147518ea215c4535824914cd1d4657182491571148e1ad905d0c3e4d9404f938b207e15944ec8751005a148c515caff0ada2bf2291c5230ace28ac0ca8a5494e30d6c9c5903f14e20b7c01690c894e34d941ad905d0c3e4e2c81f8565077a27662af83ff0daf145c4b84205a6ca0d6c81f938b01360bdc82e861b0c3e1b5c1028a7f077915ae2b5838d074627242bb8a1e8ad715ac1c589d90aee29322b5cae70ad629c239ec73d021127b65238a1d071a27b253fc20d12e11b5e1998817077a006c1ff8565041e3bc42ad46d1916a15d44c846a7a0724fea025c35b0782012c798905c877b29fc5418a8116310a6e099810784ee1ad4642404b8536421c1ad83c106ee419479983ed1ee62f9c82181030c3a0c3c2ef81fd05ee189411386a70c5a48bc3d981070da222bc4b88211086a10b426d85e71dc20d6c1f6842d009610d417b8227056a22bc2f3855b23721b5c1de8fa519023e9c31e8ba9210622aa7d3c3a311b10ef6216804b086a0bdc11382b506b607c4179818f09be3e9464083bd12d2269c4c888f70972175c2d88fb4877b18f45d488ab12da0ef44744ba989722ea21dec35307792ea6694806b1dad1b5e1f682270b0200ca14dc35b07820ddc83281fd0c3a0c3c17b8f3307da189411386a70d1e18b491787b31ee62f9c08382b526621b4484388af041e0b6c14d91b503ea25c40c78435085a172c26d853b0aca2ea426f86f90e423e9436b8c8192d622dc64089a28daf1b5c4b488d90972010469446d78c7a19e48418803117222cc86985d30dad3e96423886310ee21cc32390829ee73cc44d44bf197e22cf40998b5497e304ec0978bf09e6706ac0d88be79e660f045f3912120852f9e21b843d085e2f9a4dec9bd147213845204f378536015279ac69f25793cce1ad83c1061e3cc630e83769e5b341c0348c9e9e4f3c9c03693129e4f34040318d989e2f181c2f78f489de30844725855916cd3b862b2855a9db310542484a378d6a04e42388a369d570d6c187866111091b460e386d09d5348ec81f4e9985ee205a09bc499026d1aa624d919d219d16be06d91808977126423891db0f6a1eec354900d0b5e12ea09bc137003e3a5623892e09ce341649584e578d0a406432885c49c83116402c80310066) (ReplayFast.packedGroup 6 0x1bec520420d86b611cc82e861b0ed222bc81f88932716026c2909039087604a42128205056a012c17b896107d640dc0fe8037005a24b446d858f14c208347d286a712e211142e248db806e05745c788da936f11449db49618bd20d6c239905d0c4222bc449938b0a4240e40948425040a25844db804d143e27bc50c83df005a28b45c2932f1452142c594850c945b3e4c5c78d48943328643b44a29937a13d46a182ed1f19287e3b483c71433036c99849ef8e0e2ae24dbc961084a17a41ad847320ba187c310861b207e224c29090390252081417b89ef11ae322c1ef8037005a146c4db8b8521722abc285932f08aa509c22084fa93df17a41998f37266206dc4db89c98e0e28fa4dbcdb505da32a24b0c35b08e6417430d938b0ed21484094887310e226dc50181290a4211cc9c585e91382013c0258a1f207210ec102837112c126de04d82db078628624b0c03719222e3c6b548db936e3392239c8db039e1da404d85210252081415a88af01d611cc0f481ef003a211c43189ef0c82298499a820110dd11ce46d81cf0ed2148481c843b0252109410282b5009622bc514802d12c20f0c51689c913f2271c320835308e608924e4c9c9139a27dc31f8a32939309244e44a2d938a279c4e689dc92c314c4645896127aa2f1a514c0eb039e026c15a82df05b6079400e89ef909e211c4e6886291b71da4184842506b60bdc46d866f2682161c2c686890b0240dc0e3853105b6084246dc04b025210ec290876901b6236a4b0c531191609a45a948db943e21cc075809b06b600dc4968971138207940e3816113de092450183c305662fdc966476988760d6c1878621010a198432b861b084a148484e93650252081415a88af05ee00b407183df12c23fac0f281fd1f4a03ac00e4521887606c404f815302a24d9422587dc88771094025843b005a236c4d4809f0cc24d9413d87dd0a4247fc3b448dba07246d42178c3526c910ee025843b0136027c46181ab006e24b221dc35b0876038a35bc0670965146e01b8ca3171e36ba259cd8300c6339221dc35b061e198430e86210c3642749b2812900960bdc0db83df035606c41f590c5044e4b3c379865f1f9a09644de8aaf1f5e350c71c8b951f1904a6102804b06b60bdc08984b30876236c514851b26ca0c3c29086b70252186c33083df044e197a28dc8db0226012c04d88c320d2043c0d5842f0a3528a62598a1d8226011246dc4b30226011446d4a1986b63a6496682e4927f33440938d3691b7081421d893f036e22fc06d893e917f044c11f897e911f04bc0918e468f07329c0338ce88d6f0d6c57f465f918604248ff93648a63071c0fa443b8486044c212804b06b61adc330903f03d2161c29b830f0a620cdc31286710cbe10ec36787230bd24cc446191b50f06223c1298b68911f04ec621478386760cdc5aa81270f0510ee1ad82430d6e40fc0f48661061e14c432f809b0876044c457923b0e7b10b421e84d48cbf0cdc21d8113115e06dc99891b512e21c7c5f8842d087a136a298c35b04861adc330830f207e14c40f484b30876044c45782f70e7a45644b8842d1276135426d86bb0cbd1d465908a368e7b0d6c12186b70cc20c3c81f809b0966044c025835b05ee0b941e180db0e791ade25982f717021adc2c7938b03ea48040e390368d6f2bf4259c113096606dc36b86b701b608fa36bd1b501b64d9235bc04b040a0b6c25983df03560fac50c8113218a043446192cf086e10bc220912926ca016c81c85e704fa1adc36b81391a7a180c69c46d799721d4465f46b785da223a259c11300960d6c259842f0d6e043c04d80e28d6f12cc21682df0876044c102835b0d6e333453691b526ca40fc9c586d70b1d1ade259842d0876112c224835b01c625c40f282888967044c45784b30d6e40e466684db087a12cc35b82df0876044c10288af06b60bdc26b84a301c640e44b8809b127e07947548b812716142c46d858e8d6f044c45791a70a370d6c071811300960d6c17b809b20722fc435b44b38226012c1ad865d10f2427413e809b0a3641a408784b30d9d146e089835b10f246d40f288bf04fa07c484e865d05be10ec10288af05ee24fc6668b8109aa23b421e869d22b21b2428d88db94fe40da45fd09d08761c7c4b885e9266210d421e9379078e13ec285443b82261094102804b115e0d6c01d8011087600e401e84330886236c9688a1d036e24b445f893f09b6197443c90f90e3e07c413e93310a16163c36483c709f618bc76c4a1d807a00e42218433115e044c26a8ccd01b600f401c897e91b7044c0258875115e10942218433007a00e484e88db0e3e00b432f48db8226135446d4a1981b625fa4fbc1ff266927360ff805306a6190423949b7994626dc66847c7824604ec74446b79186043c0d58a4b12591a4e218943c84db09b47be4425840a012c4578a830c76197432b86611fe24d9404f842520d240cc4fb869305be2792349c4b7139a28b450c8a2f1452003438386930f8e1ada4fbc4d7036e24fc121859281a71384069442595063fc49b2809f0c360bdc96f8b191fe24d9404f809b1506198432b865d0c36081402582f7084a0f8458044258bd24cc446183c716360b7c2c989f704fe29b45578425184228724fbd331078e2b8455789f71f252c6e0228ae113c92c66541861b05ee))) (q (q (ReplayFast.packedGroup 6 0x29d44ea835b01d6038c18dc1b70be103ae075801f0aca0d443168425066e083446b804b115e0c6a209c52303190c6e18482f7117e4f9400d8b970a7a2e0c2098aac81d7007c1a88161043608fc106812906b6197443c909d05fe0afc2f8856503c200b42b580eb14bd0afe2b281ef13aa41bc288855d13b241da00fc35b003e197418d82be88e728c43208a3c86371c7434442bf8252007c17f835102c2086c11f8425078a0cdc10688d700960bdc15f90f50df20d6c43c88af00aa0eb432f823d063511162eb92ca8637286c3ac8a40857f04a400f82bf21390bfe0db871f07e50afe06d83f2803f0c6c15f835102c2086c11f88d7003e28fc2228a3c803f0c6c46b82bf0252007c06d872307e5007e1a88161043622bc15f84d708e6096411f842506b6032417f80e307c63a146998e291f4601dc00f8b4d230d0c6e15f835b08e60d440b0821b047e109419b88d7009622bc32b938b061e079443388be857f0d6c239927f06a2058410d823f084a0f141d6820d11ae04a402588af036e0fcc37c87210b6e0afc4fc89b5140e280c4ff864b103e271c426880321a619a495c84df09c217442e989fb14023f3418d8633082a164c2ae42bf86b622bc1d6927f0b6e0afc5248a33148a425c49688ec857f0d6c1d6927f0b6e19142e78a4f103e276c0ff8353109a0afc84a481f83d60a0a2e7c5b10bae425c40f87f7058a18422dbca2114a228145238a4d0d2e175c36c881d100e173a239c35102c2086c11f820d11ae04a402588750a3a25844d88473036e0fcc2e386f9137226ec2db82691a1926ee4f985d7212e16c463686109373288412489f09363012c11f835102c2086c10682c512c121d61a88161043608fc02589ed00960d440b0821b10ea109419b88d7115e0d6c330830f207e07a445f496193ea28141c689dc925b19043238a4c91db206433c421b8362086a0b0ca4302c11da61a981ff0441058661b81608eb31a5c3ac4161847e10941d6820d11ae22bc1ad81610cba4ad443c92270d9a1b3c37c871f0e3a1a3c3b48759948227f45188a3d13a219042eb875905791da695a8e3d00890af62bc884c82c308fc10688d7025205841f981b1036e28fc9008a4113fa28f437d82c51eb505861a8862d047e10941e28337041a22bc17b90f509261da40b089bb136a270c32382bd13711d4640190d3212d0af6421802d0ea226c49c581ff057a420c4e0416186a20bdc212833721ea124c106919f06b608fc1e283ad11ae23b45028a070df240e4022927f13fe058426f843b0cd21c8440e8a03100e3072476c35105ee109419b90f5092604a4106919f009e236e6be806f1b391da62b2835b06a20bdc212833721ea124c11f83c5041a04a48cf93410ed240fc12392dd11b627fc4df89d3057a013c6ce48db8aca36c446d8577138e013c4d848db9382013c50147698ed20bdc212833721ea22bc01c88d70096236c0f288be91b70d4424980448ed30bdc212833721ea2a023a8c039003a07940224493813e054a1a8c425078a012c1ad849308820d42249c425078a012c1ad8493085e0d461a8810c8cbf197c034806f1b05124e1ad83510925197e75d80671b4517c651e8a3b0aee2742249c04b084a0f141ad88c3061e198484e823f0252171481c82870cbe00b44f2423f884a0f14025835b022608fc0db84931186038a2b5c56b1455124e457823f025206dc1f9871f022617c4218835b11ae083481c84928be30d6c457812911ae083411f81b707e61c7c24981130be2287493f8693186e236a349c44d0b8917c61ad88af0252235c106823f036e0fcc38f8493143a04a4290835b115e012c09488d7041a08fc0db83f30e3e124c01c8425066e079445f80e28a4316ac14244938226333434984930bce17c48f0927f0892172a249c42b092508fe0898425078a083446b8129009622bc11f83f30a42230c3b48ccd09ae23b48b686c30bce17c63a8892d12c217c4662812f1c89258666a812f1ca124b608c812319b617c467448db91b604cc0938e4e91b73b9c08c8e8a917f0c2404d82f712e24f9421e843f26f224a23b4c039009610941e281130a42230c094823f041a22bc1ad903320720114215842d00b61da443c81e512e11da63b488bf024e35940348e44917f065452b84b914b51da63b4819514a60e3c52d47699d6e01a46bf4521950208fe21283c5041a04a402580db022608fc2909039085610bc02d810d0d4f1a9c36b80691fb91b5e706811f1cc51a9e7ee80690272049c6ed4521822608fc45f810d086e47ec290813b027232da290cd290a42018409a8e0c8a4304d46ad44f79c1a04d4683443b885610bc27b442586b604a41f68c8b0c3629ea106c35b02520f0c1f681ab040b0aa491a82aa839b0d6c9b2905d12e2187c0e641c384d248ca0aec1ab078a062a094c769084a0834218842d086610ac1ad89710252417401681e5038e235c17283c314c2178401b82b282530834219842d0ed225c40e1835b087618b4754842b0a4204a4102804b05fe0bdc30d865722d624b418488db089a011412c82df0a2e1b5c2c7815d0d4e3c7246dc7690612012c290843b0c5a0d6c106842b084a0bdc30d916b125a195c219842d12e23aa40948205005a036c28b858f11b518b61ad809b0c5924b60d5892c8d4f2f348034473943628fc1c689ea888b) (ReplayFast.packedGroup 6 0x112431786bd23492a3617e9328950702bc71d80a6950314dc6964a7f8dd24a4217ec2fd01064d1a53ec327061e4d2a0b3c167235d294e3048f5a826704d485d8e16825f294c0978133025632e253dca0520de1782343c71d0d0d29d65558701154d29c602f8ec6851f3d241478db28ac30ccc2af90588a2b157c2b085150dda11542f340cb869a032c1ee4a6da682410405549598a7e09f429d418d831a15cc4ac4a69817e3b623e6c3fb0f99298686a917893f30d944fc4a5f8d32194438786c889af04d426b8d0694af0d247014a5397f232b409c8ce094a31a7c3674a4f91f21c2447b4a4da20a005c5324a4ba73a0892524c03d273d291e7ab80371b7d290e2be935894770d841e189b1067e02fc27d4a3787860b741fa40e381c60cd41f84a2f93d216fc8ae4a2b85820ec41ee4a2986be0b7c1f74a1f8362445a50ec35f05be0fb250cc35707d9281e18a831d07ba4244435480d869e0f748488e028e7308041114117901a19fa08ac117026a337408a8cc6819b450c39c80cc81ab035400f4a058bc2083c2f34a03972e157c201801c940316842f0415d817a05724ffc02903b51f8e24d8e64857f0afc11fc23f0fc633ea4fdc4371bf127e610389b08c572ebc315923892f305bc4bc49f586520c940c7452f817a0f4c7ef4437894a110c21b852e93e70fb488b909893e34ab482349ef8cb611e24f6c993006926ce35c86bf1275130603b849b08e2476c3da87bb1fd21d5480684c0934326cc4d089e093cb14940ed44ed89da4ce24eec63f2665276e04f936493b30f140c749d5895e042a4e5c7170de127268688d78938f28f43818a40938704b40c549c18a3a47824dfd31b01c526ee0fd8493224526e69b89100929316842838b5b0a191f4616a82d71395117e05a850b0a0a064c25b845e899b13344a440d38c82034c3e8867c8d0f0d8c34349b5879e46b24d8c3cf2689260e32a899281a302d406849618cae4e3a496c0fb134124a635090a50b95072e13181ca91db05540544231806200cc1188fea8c6f171413e853e8c6b132423c46238b361f322e7c1c50a4e16643c58aa118f914861328b86813302642908929168d148604c88ed15462cac5e18a9f008e30ec2e78c40813305144768aa305f62cac1298b4f05f6026454f8b6f008e188c31b847f0c6a16ac2a08521174630045e28c3318ad14862908ba71726173e09385ce8a43148460281c504ce149c5eb4521925a14840938bb8925b11c417b852706022b3a476caa305f623b45a7892904a60512494c2fb006e2dca476ca9f16de011c0a288ed188a30ec6208ba107fa126409c86b5250923b60a2804716de2a7c62f8c5518ba12ec5d248bf8ee207622e7c49b07fa10a40a2452187fa05149e38bb885f7051417d85ff18590bee2908bfd028a2a8c17d82f7047a4e640f9851d182a096445f8b9f004e173c0238c230d6a4c4245fc2fb0a422ff417b823d03e6096460a93990a3a2a8c59d861f08de044c0a480f11685148645f81cf0a42051246bcaf3163e2bda45fc85d1862073c31a86230a823054293826705ee2a3417c8a950b32099c1c48c7c90eb06bc880485d8b56051240fc02b22f51da631e87690df61d663c0880f10991b5e24e8b908c67143449e461f85ee0bf480445cf96f605142d585ce8b6f4c5403685b68b9f060c60a45b7966a2d1a076c0ed25b1164e2f286f08ad701b469444f789ee4e822aec067192d152e4e48a3c8a631aac49d4523885a172c2a04511995201ac6c3425f84be33d412d8d0684bf097c1328f028243331c68a8121196513de035806d17c9135e0908cc489230f141e18054884b074c78e44139d7601ac68543b999da362402f8e9e86a30bb453842bf84c2304211fc25f182108868ac8928843708a4298416182ca1d82094cce100ce327a075cb7500da32da025c06b00da018c6bc401f86b604a400f833307da012c06d822926c9012e1ad8129003e0ccc1f6816106b604a400f833307da086c1ad8129003e0ccc1f681b1036e22bc26b804b047e088456f80eb06b604a400f833307da06dc0258a6909720d6c094801f06660fb40d881ab00960b5415f80e501b61b5a18dc0691b710886075838f05e208fc1ad8129003e0ccc1f786f907da06ac0db81fd162a29f44c28a5b1306199c320835307720c6c53f8b130ae22134401880b0fca1e643bf80b916120d4482e81cf04410d46310866109222c44206854a86370d4c1ad9365061e073c3308b110aee21ac405877f04410afe73188c3021a13dc2179038847f0d6c094801f06660fb40db88af160e0d6c094801f06660fb40db88af01d6012c1c78adc81d70d6c094801f06660fb40d881b7115e28c41ad8129003e0ccc1f681b1036e0afc356823f01d60fbc37c892d03fa28f44e882bd05aa0d4c84a42bf8252007c1ad833307da06c40db8161147d08fe1ad8129003e0ccc1f6821b8cae29ea075c565268203ac1ad8129003e0ccc1f681b10635058606d909c81d70d6c094801f06660fb43308a7a803f007c2b29341003e0d440b0821b0c5a08fc09480eb0aca0d6c123802d03c20732106c86d031a00720e6c85d10be0072075c01f06a2058410d823f041a0d6c0758661057e40fa075c23f06a2058410d801f13aa15941ad841301d6417430f855f07fe0732075c23f06a2058410d801f0826)) (q (ReplayFast.packedGroup 6 0x98c67741cba4be346a071c0e3087e10b48dc8063006e362a071c2b5013210fc2168403002a10d40e580e323ea00dc29a8745053e018c5c44535839610d421682b50132100c21f801501c647d413a91b90f4e14d49c5865112761a7c5948b871052143441b893c8a6b090c06481cb086a10b415a8099080610fc00a80e323ea1ab413a837b0b7e2c6c286898112f622b4386932a86f710fc21684010b922d9434c90b281c7072c15a8099087e10b420085c50a6a42cc1bd80c90486038c5a1858713d9038e121802f06c2038a1bdc0c9087a100421a83ff04860dec1b6850b168600bc99793310bd21bac27d43a9886a0b6c80e437b8b0e43bc344436d93021c1c4c241cb807e0ad404c843f085a032421e840100320dec2e285352166072c8b78243005e1a2406d847d06da0ea408781330f4b21dc3838872875310f400c81a523150db621e842d10461e920e5c1cb022604ec09a836d15c2385a1b6cae10f49072e0e587a70e8a0a7a0e5c0c9245e2d541b68275004210d41d383a50d660c040e583a90f4a0504821804317920f243a28d5725221cd48c78e1a875303249178b55087a10b40a584d913e237c459041cb84ea008421f8435008607143a287350396093c5ed8f8686f709d40108435085a0ad404c8403087e00548fa8b1b00861d143d387350d5a46e421e801916d20db434f922f0f660dec1d481cb07924ab409e83012522386a5b4c27500422c6c0218743201a1d143d3803f056a02640648b6916f2215c1b885f71cea446c0318d6a96f31ab4064801902ae2de45c38829074e0dc4737943508de036c055482981920df4382870d126620a44954b878d5a03241d58b838e0a1c3448a882912212de606487b111262dce9c58699168d2da621e8019255a04440b3816b034a47925b2c8df0e0223625a3cb470e0a1c344d34b638e0223ea5aac7050e1626aa5a6cfe51be52d1e4a78701128d2d0e5a1894b0e0e251a5a1c70d0e16268a595c70d13012ca621e80190226043c4474b2196421c1c3858873036a251a590c877134606d4386894a963710f400c81130276048c9568e6e946f0d7c51b4b19852e5132584c56508062c6445985750af22634584899a9633100c2b6856f0ace22d458488b0962315b42b788b49613194c4ac41638412158a064c16301921442583c65d03ed14465838511006e3d6c037806d19d52c1e031806719d52bf692f83f29573246442d8add070e38f448049f1887a006442d83a113e2252a516c9010712246240fc4cb014211ea2e7c8b10af226420b1c1631eb6497c0b18f5b019210b402487dd04b2207c5168ef90b9e3aba516c067006e375c2e78d96903f3b3403380371b6918ce2f588c9070a24022f5c37f06fa2302260c0691af9058e064816300de3b320b1c1630bd617ec30680c900de3bd46318efa82c70ad4064816307e60b5c31941638bf6058c303860d01922a8c21f842d0806100400a8435103e3f147e191f7098242cc35e85ca903f073c2fd816301922a8c21f842d0806005421a85eb23ee13043b792b30a6a451a2f5c607019201bc77c44c184b200a42fd816301922a8c21f8403002a10d48fb851d08121ef43ba82d513fd058e21f84351631032626080c91eb610b42f58d1d0fba058c78945eb81923d6c260803700c636d20b1c3ff09823dd40648f5b006e36d4015842d07f2011c81d925f16623e2470e8f9702c639da260c0c91eb610fc2168403086a0ffc55c881f007e011c81d804920721f7492f813f16ce130401b8b1b216e0b6458385e5005617ac8dd8afd1c8517ae79c85eb1e75207e1ff8a2d157235240648f5b16ce08d467f91c7103e17fc6a64a2d957203247ad8b09006e28b403185f51bb12c2655c80c901323d6c88d9437152b10d421f92f508060ffc5b391c5216e2c2240fc0c91eb6207c01b8ca8903f1ed43e083ff1a4e2d9455c8d49019202647ad843f086a207c26e8d4f0a8a17945b391c515292ae6588856501923d6c1768ab924be34ca55cc42d1572011c81d8bbd1572011c0648f5b0d9a10b43ee90392076011c8b7824308f60c2c017896b120a06c41ca893695732c440648ab91eb52c4606480371eb52c262f28a9585b21dba3d2c43d0c3a2a52064cf81085a03243d2903b1c511e960368d32819301b46998b11085a10d40239039019231c463980691b9649ec880816f034a303a3b8c371038a1e9416882c103b20a4c3b840c9885a40e409f811300920964013806d08e2476c25e87bd0eea181c74d90351612071418081d90496084c064802e963710b41ff8d271eea011c598903b1f3639e425e8e1e96334bd46464b1389be1252588c06d162218347c94b1187fe2d9c2608213086a01a45898b6516c632a4880812d02de48dc5884b13885a011c598903b160e155c588cb79161113062168d49008e2cc481c903b1f663a5c08984c11c7d2c262168cff008e2cc481c903b1e56396c08984c11c092c1e6b18dcb097a35d2580c37d125d2bfe90080aa8cf3190433c4afd9d3a12f47db44c1804e130257bc6590a752b868b7801901b626949044add90b624641c7894a959f035c8de4ab99f0250dc69941e583ca0072556c0b506aa427c33e412999c204a403780371a0d288630185f71ed91db63b6837d072a2882555c135053d2a9e01e84a914ed2a8627f904e952b) (q (ReplayFast.packedGroup 6 0x179c16d85cf14e90c4e21a843f0bce2ecc2f08ab900b6006c1ff836320e60fbc0fb82db04da233a117c2411052016c064843d085a006c1b6866f06c640e426c8a7106264d3c55c833f07de08bc14e8e4a8fbf1f7c26cc43d085a136409088689637032400c80a7015a06dc4c1836c960f006c1b194289587006c32c8b068483032402d8a7115720fcc41483f1266209040174ab9887e10d454ac3c3284929c630185f71f29299e2d888d293db10b481c487986a2299a43ac4eb20d91f7e31a8f268da34cc401745cf84d63462099c6d10b9d048609981208f6706c40174635886a21d2295c9990e02264218ac9110e022452112c9690e0225b206fc3ff16cd016e06f82d500b5087e1128315043d131626281d103a6243206fc0df1e7d0dee0db802e855f4e2c489428f90f2261202dc28f00b60abc7ff920106460d9c452827f06fa229a02dc2af051e016c41480c9087e10b420183ff0a560dec7ea85c90b1e47c471e870d12560df4488437b81920dec5a3452b86f603245a3828f105216ac20086710d32051485942af851e0dec41480df019210fc216840111520abc54a88c9168e19c434c85c90a6e42cc5ff825b18290abe1bd88a9051e03241578b4d168d0abe1bd828f115238f448085bf1282193402d89ed0b56100c1ff8fd507a2250c15792b10a1e174429587df0fca152418a831f0c6a2d344a3463589be100449e84e71272422449b86338cb618d2147c37b105203241478633168511964d386ff13450a3e1bd80c908ca22a202dc37b0192016c454828f08cb1c2c45b428f8192037c1bd805b11520a3c33788a30ca21c1416188b9182a1192147c8a90e1a22d213fc66f087e10b42018015086a1a7c8fa8b8a80b70dec41480df0192016c58d863304fe2b0c1474633887e10b42c485c4851f0a3c14b82911b31016e064837b00b60be491787b30d3e0cdc49d8651168d016e59480c901be20a41bd8633085a016c0248c2901be032455c8a4f07b23bf42169039207606a45388e0695732404472891915720b1477e8371060239740a18e06969b0d9c7ff4b0985ae239202dc43500b6006421e8111087e2d341ec8b091cba160c1b885e5124e238c2ea828e969b10d402d88e511120b140278d9896130f6472e83710e1a24aa319c28306d62a5458488c911b230a438188df245e18cc4624b29847a20a2527c3d907b63ac21bdc82901be10fc21e842d0802293c1af837b07de0cdc19683c707821aac85985c4963710fc21684350bca15fc2e24b09887e10b42e5437b949e0d7c41480df06f60fba54ac43f085a16242e4437b847a032406f83c707e60dec71e842d050640e481d90cd1e1a3854538c30112110dee21f842d0b9214dc2c48b65085a0dea527ca711172293c0648a7b8e0220dc45a4a71a282037c86f4a4f819222dc21f842d0b8a1c1c45a8b7f115921e63848980905327b47bd482388060ffc4a190b711511d0e20183ff131a42dc458463789ce12322f9c99b0ae626322b0c43f080610d41ff85608a6b19c4232c69912750dee024836b88ca34041378cee84ff293c47240e38ca614fa06fc2b501c6037c04c83ff0806156c064843f085a005421a85f306d617248fb85c504fa09fc1bd85350ace2c242b69067132114d612c8f911e3a3e0c68b813b0baa3fbc14f437b887e10b415a80e301be02641b585c90b8a032420183ff0ab626341bd85f71f210dee584857320ce266a1b5c43f085a032407180df06d6172c3b785f308024d1c29a837a8be731242f98c5086f7038c06480df06d61dbc1bd801b0ffa15ee85781f286f710fc21680c901c6037c1b585cb0d3e0ffc201855b087a00645b28b47074e0dec4d389330ada26247c8838b070a37a42ea887b122a044447d83cf24450dee380837b12560b7412488f6874f266c380899e86f71c042e988b50ade3e421b5c3ff0806156c4ac85bf0ca62d0c57082df07520dac5848f91052e36ba1b5c8f70e0e23e206fc0e3019210fc21a83ff25ea2a544f68c4701be0dac53d853516860f1c411436b81be038c4f68c4707fe10d421f92f5087a10b42018015003217248fb91ed0b8a096413f8f8310f23c743568d1716360a7c3a287430f4e40345c392af06023e2c70c836b0abe0ccc3d98829074e37a402b811102da29c46d7436b887e10d42f285e105b615ea06fc0e3152a27b46238435087e4bd4064842d080600541ff83270abe17942f0863715c214d48fa865d0b9247b416d82d91e3a0dac1bd830101be3862570c43f085a172c16d8b428c6f10fc216840312761a6431b85ca952b10fc2168e5693e310b42018401261214fc90549ed8c120322411ca9507e114d621f842d0806005421a91f50d32423a0e5c0631b51038e064843f086a038c97a85f718a1038e071843f085a03240e5827f0a6a17144118b430b0e162401948238bee346c21f843505b60b7c2f286eb8afa00ca29ac0e30192072c13f843f085a46e415a80990806006c00a843523ea16fc2fb8d1b0a6a0b6c16f83a92522392c64c83c700ce470466e453599de10fc21a853506f60c04659857b0bce47c416c8829115207544a0457b887a006434c922f236e20a405580ad127a06cc5a6453581922dcc3d8437b81922e0c48041cb856a026421f842d0b9610042e490b30d3246e421a85f7039628042bd837b0092) (ReplayFast.packedGroup 6 0x260c49b44d58f4a0454328828f0cde08bc089843d085a00647de9039064624ec34f810f08cb119409a811f198d11966ee812319650a3e08c8115045e044c00c828e84db046408a822f02260064136828f815a260c053426d819a0a3c136894b022a08bc089805b01920dd4572428f822a08bc089805b087a10b432886990a6a1b1c1918fbc84db0a3c1364375887a10b420084db0caa11f2147c39b045d09b6117811904830e4c48941218e16261208cd201022b08bc120812106ea048408a826d0232297c17b865d0a6909b609080c90e120484117824110e9048611781130482033456e80cd128e045402d80c9160214d432e8b82823304645c14115803208bc089843d0482043c06680c9051e251c4a786fb129609b408a846517160482232c0cd051e045448089470192253c37d894b09aa08bc0898019099202b45b4411581920334147826d128e253c37d894b02320452136c26d045d0a3e064822f04822e5c1178375048308bc08980cd00b6032400c828f09aa18c4232869f04824c8c0568a5f0b9d18c606480cd051e1354117811300b600644a3894f0df6252c34f8241264624040568b7889ab18c449e428f819a0324201840120be223c26a828f12791356117811300b610f4216865b09aa1b32447c22f02261c0c3f94875870224ba381c43d0032043c43a810a88cb11943848703135509b608989ec822b033449e8019045e044c21e805b0482043c20083ff0242045413684c909fe20bc49b848d06aa1904045845f1271046602d8241045e033406486cd0032044c21e810f173624f426480a9022610b481c80db111e337408c8cc697370bdc32e8535172f1c0c1c08932970708bc08980cd019200645c180ad171613245c9c70d12792e2e1178113003202b45c3c65b080211e25c1c0cd00b6297c4808b798d9a2da6066822f127a132449b808f1c292c0662586050131297e06484010e06297c32d847c94bf016c366822f0226032421e842d09aa297c1ed8393070237b448a88fd09fe41b252fc113087a00643ef8fe502161fcc1c088fd011e24723efc96d011e24522e7c39312210dd61c0892a84db197492742418cba0dd2117c5cf01921c34120826d045e1f7c26789808fbf090458046c996860322120c5cf04da08bc02d80c90482133c52f85fd8e0a2622120c5fd0b9e08bc06492010af61c2c120457b803615ec0fc45fd8bfa4e2c2fe85cf04da08bc066805b01922d0c06484cf0cba421431845fd80b603242fe86c91efa2da42fe87df0a3a1b24117826d0192173c14784cb0cca100c20087090e06244c41489aa8d9317f42e7826d045e03242678b2a8c63262438189808bfb17f4328822f04da133c2e7805b16f218c43644b798ca219bc49d869f12122d361be89208bfb1f7c5a6891312ba17f424088b68bfb173c1a1805b0192075478785fd1e3a16044ce82d30bda414a2fec5fd01912dce1ca88a48fbf173c136822f019a016c0648b7916861f7c5b94b798806133c9ef897a96e71c2c4ca4b698d62268a2e7c0cd00b603245b485cf12952da6136822f019a133c49e4b4d80b603242e7c6b11ef909b6066805b04da173c366894a84db016c0648ae504d918de20083ff0c6d09b602d86cd04da2c02594c40303a2074c4898995163719842a04b01819203345a14a71817a13ac0c7426d845e1e94136824127160904538848112b929c6489805b0fbe265445b81d51e19293e3f285ed09f122f632a84788fbf100c3ef42418192100c200824103e2194c4898b551053417c580424180360064900891303ee0d9c4c28a6312d620a441e80ab048120a606481b3204208dc527426d8f4a016c00d88dd04da20a44ca81f903ea1ff411b82cd0b663d1a414c01b215e48040f947df8ca61502136c7a511ba016c13647a580b61b32136c42d009209b2189c4030a7615042c49308845f08bc18945cf80b62b9406444d98336013c6be422f819a216c064822f0e1a21ca117c869019a216c11790f9104e13244318019015248044298241811a3852117c0c9087a10b4200801910ee136c38488731306480432a80d5814e11f2066c0c9087a10b412080cd036a08bc1e380d509b213fc6f892b10f49136606a8241019a06d4189c05b01921b34572887681ab090406681af036a006421e810b045e0f1c2169039036e03541f78357014e1f7c09084ff2561035612080cd036a006421e81af021608bc3f9842d207218d40db805b01aa173c18982df005d0c4e462887f117a039c0278d6a81ab090406681b701a908be12080cd036e016c0648a71087e10d42f380d5976600ba066c0cd00b60324366822e819b033412080d5029625840a684d900b603241898a70819b090406a81b1034e064c414856500b603241b686cd0296134484e8981121220d4448896301660d2404680cc89b3016c52f8363085a032421e8a6309a608be572898481ab090402d80c9087e10d400c822f14e24bd458d82f706ae0354054921d1276136434c8a6306d9136641480c900b610b421a8a7115722c6c1ab83ef003208bc12080d5241208dc81d843f00360ffc2f085e709b241cc16d81f49637032402d842d14e208bc120903b0032029c0568b1b06c2260c32d86c90d32136602d80c9157213641f7422f887a08bc02d842d0d9a135453ac65b080211f226cc435087e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c4d188b703aa4d0448941d38aca0bcc0908995116e10fc21682af11ba01242e681d30b663c3c5c78cfa855f0bcc090899500a6268c45b834703aa0aba1a3c2f30242265402989a3116e00cc15782b5068e1de43bd87e50f8a193420184010b02267436d8fcf09f223e42f685d305b603244d5894b0d0220a21a3c565043d0bce02989a3003604840fb865706ba4e6418783470d1215943378403080218e421687dd087e10f421a842513561aac63382f312ba16044ce85e10ba626942bbc3510f05109638a8984868f014c4d1801b02424d040fb4321886a0a342ea901d1f2250dc6a3412180a6268c21f842d0806194c090895903eb172c29d41218242014c4d185871fd9048602989a30ca6100c29f85870065014e45b82b506a607d402986f9024223e40ff82e905ca15e41f3927f122642545c6412180a622dc1a98677056a100c1ff857902420b6c3928fd5133a080484a88b70af21be41a9867b24d61904489896b045e00ba090c8b70af2014c37c81f506a60ad421f842d080623742e583210242148c31d8a4a8243014c45b842d087e172c46e83210af21be41a982b5261204844b5864114950486117912280a707d445b83530cee0ad4201840107fe032406a8115129626ac1e3812105b63f541b68ae111ba26742bc82010642014c3c0880f068e4c24330922320be21dc1c5892e868f10fc20185230c7619fa190c1cf1651048647c811513560d1c933892f076e0bc406a894b078e1bd445b81ff01920d4c333867706da4c842738579113625dc05c8121064107d645b82b5132a07d447c81ff13b907d645b89950aee19dc15a840307fe07d437c886b10161fdc21281fd040226742b18fd50ba21c9430882db0b662372212c995116e19dc2bb81f50df221ac405877f06a60ad411141f5932a22dc201801b07fe035408a894b13560b6c7ea858f11ba07d4212461f8c3e50ea325c13925cd09061e382408627194c189464780f62b3a318c60f144114be1b2852e8c470ff431145b78b6e0262316c399157517e63828b1e817702ec31645cf8e3e262a2c8c2a5045514b6328868689db119c276450f878e4f4a030c6ad00c10b1e8b382c68997462436a44c59fd21fc2125c027049512e62c8914a865f29e41974009824600221bdca7923890d1e03080d5129610fc216801b086a0ffc1a385cb0b8a0b6c2f2895d1de24bc21a3c06106f623e488d834701aa252c08a89ab00b60f1c0648603286e12e44f681b50da112e66528a55009e339c1d1c1af11350dee88d8061068e03544a5805b019210b416d80490c0650dc52a837b19cd0d1e0308984835b100c1ff8c7a811707544cc4061874603240d6808b022a0d1c1e3806107e248bc1ab892b0712244222fc43506c24a2a1c6c2ed11390d1e38389a6835b022c1b18061022a0fc41e383c1240224541c489328233131445888a503ae2282047c1ff040223d2045c6c901aa022c4808649019224d49b584810b0e15942c088a91282250c1a281d5040216c4287852d0bf21f9a045d2010d91022620080a509960222030c0d5071a24f408a80d5071a253c08c80cd0c6e24dc49c864700c206cc417808b09fe48044808347011a117a045c1b3019a006457f80cd126e06cc41780c92402240404686b31c4101861c680d50232033449b805b087a10b421a801910b6136c25c808b240240840d68901015a15948809039011e356c65c806105da3832045c85b126e006441780a9011638821c6c119022a10f4216838d019a06d426d81b5003206dc054842d207210f40d7810b12fe258443d88530fe60e2442b438d823204541c6832d078e0f0412089330cae0e2448a438d871a04641b183ee8af7100432a847e871b0e349a889ed05be1eca1c6c11513120f7c08c8363071a4b4c4e5438d823210fc216843507fe0e3416d85e520e6171408c838d05be2c1c144438d871a0464900857a871b04641b18115087a00649c585cf245e0e340d881a70222298c21e842d003218c21c6c11502324e2c2e7922f071918c605584d302ad173e46f839f122914c64bf884a823304641d1c70701910e361c6884b071e23121c6c3a3071a215a26ac113003210f4085907486eb081c01742d381ce013c50b8c90823303544a380c9023204544d380c910e60db438187f3071e24aa08cc1b506d90456064811502310a3e124892a84db02a44bf4241887e10f419b83c10a6108be20087e082431dfc61541198e021bf44d141158192006c08a8119240208bc8188b7f02422572117c6fd01910486240858103ee1b4c21a843f0bc2032437e8995122622dc4ce81d50ba63c8208cc6fd1309045606a80c90dfa252a06ac0c901aa1b4c5aa40d587aa03245a1811513560324201840107fe0354857865320e622dc82f899d02420d2c1698201125e19ac2b7863713260bc41d78977107a02d491640d5822a03244ca8121019a25ac325895d26d612042b28581116e48044ce834b05a60804489850f03aa08742968a4f0ef1033620080191306195453180cd06ba035208ac70b0191033620084cb11790226331847e80b7032402d822f022604541368119051e13541ba8f7d011226ac3578e1708f61f7a044c0c909aa022411781190dfe0902044c22f0226045426a828f06ea0464066805b0192252c4808f7d0d5e385c044808f105e) (ReplayFast.packedGroup 6 0xffc395858d08410ace21a901d1d6a06840cd882b215a2202108c2c51611014e05a8435203a00341598b75001a10d480e80610a02140c2169039009204fc81d81a90fe64d341088053009e2f3c1facd691b3e12f46aa42b3801a10d480e80b500c219c421f842d07fe1cac0d685e50566366c79e80631a06011c598903b1e9a1fcc2bd8e0908e224741c189368567018439581ad12fa003421f842d0566038c2e282c10a8e17fc7b642c198163da2159c2fb0b1a08c205ac435203a23e416283f501aa252c1d880b503261be41ff895d130a1c5421089a30aca162c15940b592960ec406a86f9058a0ffc26c889b0c2a25744c286370e2a13ac01689771346063c41e80b5101a0ce4160899525e2267230ac1a1107a29c44c243f587ea135638c898487eb0d7c21a901d001a10fc21680c907ea13544d181ad215e17942e2863089ab032447c82c50cee0db40da81af16421c0c44d84d5009e24bc0738d68858306841aa866b04060b04515901f0f5e185440385928cd324f447784d91121195e0468aac8cab081c99d464d869241ec4c7449588020ffc06284948c9310f400c81111812043a2c9c3550cf912ce1aa834d128d117e324863d12210f9e4dc901c877f06ac27b89f8871b10b450f903886a317649654321906a068449e42f396e20ab216cd01d025a44b2159c34f07ba1ebc403867b0c7a18fc4ca40d581aa01844a5411580c204544d542af872a251a0fac99512820e5448640e3887e10b420180e30ca607b40fa414f921e0e544a1400d801a053c1ff84030aca42dc11a93890aca255c2b6856712b6038c4aa414f801a090c0a7421180c223941ca838311c2238c60982f2829f10fc216814f0b8a00341098403086a0ffc85b82af04b20b7c16c901d0bca0acc7c782111ba23efc3ee8f1d00520a5c0e28b2711f223943c383950ee50ace21a843f07fe100c00690b7055e0b642f2901d05be053c21685c5056626544c6894111e617546e9804f112a0c842169039125a0e0c49242b387fe100c00690b7085a16c44ce88f90baa3e4419087dd280d0abe0a7843f085a171402482110443088453388dc844316d42d989948423351401b94371f1d053e006843f085a100c21a83ff029e1be406a8061022a252c4d582df05ba0f1c2e58211216e14ec2f2861d0de1084621f8435046e15fc4f4859283a71adc259806b1945053e0e9800d08060ffc8228221029e256431d842107fe100c85b895b0422255a0a7c43f085a172c0a7422184860032108c2b505be0b6449a88e7069e175433d87f50c21074e00682430b56053e11a83f68253174495c4053910e0e24441400d805e014c03082b307d6074c06f85650df20ad421e843526f2003433787210e2e13c404c845f025226244b78891077e1384334881d0efa018439082b5043e073c9c58909068a0e7c11188cf03fe0b6c4774129817a2762006c12913020ad402980df0aca01840e981290e460acc338809908be00340ff820111de014c03082b307d6037c2b2843f085a100c1ff82db1faa01242e588d510f216d41c6412980a6037c0e982b3006e01841f5856500660d4438c83e107ce0ad421f842d0036053c8c980bd030e306494084fd10f204a435a838d0b8a172c2be82db042208820a7c05301be074c15980610e324de42b286f9056a053c19c81fd003e00344ba89a711322444336869101720efc27082ef068a1d3a0a7c05301be074c159803700c20fac2b2803306a21c6415a843f085a10d40a7887904420b6c2e5838d0b6a16c42f782af11a5088621f8403086a0ffc2f38563011e00343c188f70baa266a0a7c0df00a6074c159806107d64de421e84350e3213ec28382b50132159421f842d080600641ff87dd207201240a7927113b6207c16d8fd718ce179c058833d0ac60884585808f0c76193400688f7113224444959097068a1e84410400d86a60032326d083134d17b62ea899e8b9b073c2d5854089f319bc4b4439b872a0e0c47e42b38566037c029806107fe100c17487251faa074c2b282b5073648bc1a5838309f224ac006c2232102003227cc201084b0e0c493439b928e250c1a9800d04024252159c033056a014c03080df03a60ba421287150cde026420184010d0218e421f843d0d560f242b2842d086a161c2c08037005e17142f082b3067207f41cd8943129e25042e985b11f510e6e17580610e2a13e41da83b3113e24b41cd887a89f30ad403086f9085a006c00c92d50326067c1a8942d18ce4a0452a82890b6207dc4d4820c884b100c029806101be1a04200872720be13e4201805300c2037c340840120be246456e8389084a240227cc0610d020e0c1ca839b11fa215c212d38b1352448a179d22f0e49074e27c81d31152014c06f88ad005e0bcc21244f980a6074c454839b108d109601780370aca06cc1a8835d99be0d1e0338c9c85e710b43ee903913b62dca0e9c8ad01be00bc02980610aca0fac3908719116a22e40e982f300c21be421687dd207201244ed82db114a228c3a8926a85e700dc2b2803306a210fc21a8879071a16c42f788b1055f457c3c141d380a622b40308719117200dc06f856500660fac1a8843f085a10d492f85c50afa22cc2f085d30f05048645283951151038e20180e280a722dc090899505e6074c02985751e39014e0e98121132a)) (q (ReplayFast.packedGroup 6 0x4dea0fac115001a181c17d4117822a045c0fa420d803600642d8820c8567100c58d41f5887e100c11081ef0cc2148a08bc2f7022a16ac029800d085a07ac9a68c13051640ec81992812072124c01881170786286208bc06500c2014c392872b07a20bc42834115887e10b408a85c50b96045c1ac927e822f10b421f811500ca018408b85c5016a07d2104c4211ff1045608a811700ca01841b3835903eb1c9491781f4835b23241ca88c0822b04540298207001a0a140d641f5873628b20d6c42d0092058a08bc11500ca01840298207001a10fc2168403080210d41af83c3048e045c0a28163207201241c68c0907da00c48808047207606d42c6858b209611ec9a6872325ea1b7c897411780a6081c006835f048e0f0c21f842d0b8a172c2c58031071a0a0a08ac053040e003421f842d022a07b402485cb022e0d7c0b1c2b31b49045e216843f022a07b42e5804900ca01840298207001a0d546d2823903e90456032806104120d5408b843f085a17140e78053040e003421a816306a207ac08a81ad06ce41640fa82a8822b018420183ff0e4a3f54059811486ab19bc338872482c70ab40c181631f290d46216801b009207e46d2835903e9082621f842d0b8a014c103800d06be082482582b3830631340fa420986be10fc21685c500a6081c006843525ea42c40fac145086a44040c190eb26c63d1a08bc43f085a1714029800d086a045c1e1838d03ea44046d241f587860e340a283be822f08f421a814500a6045c33789f92202081c00682a90ac20ab208bc14500ca01840298207001a1c9433883d113f2081208ac1f50c8a018437c81151286251c4808fcf265a295a08ac9af022a0e5448841158c8a018437c867b072a202c48787c91f9d038e11081eb0b6207d2059c5f30ace15b44c8406587fe100c02982091faa26740068065022a0b5c4a5895d26ee268c2b6835f005a20f407182f71226190c059885d0b6d02ce1aa83c3001a10b481c8c0907da226c0c980b3022d038e21a843f25ea1354071420980a610d421f8065040e082208ac06500a6081c21f8435022a08262f0820912b904564ae83ff0806014c7ea899d001a0bec21a843f00ca4bd42e893890b1616344ca89a301c61be408a834f1c06200c3f28569063a20340d0819b107a27e444d40e387a203241b6863701c5082620183ff0af5038e103801901aa28dc1af81b7035e1d7a032c053001a10fc216840307fe3f4c4ce80650ba626ac1e882b101c617140b1c5fb03063c5c7a3411589aa252a071c3ff12ba162c210406580a6100c1ff8fd3133a003403280b5134615b408a80e31ed504560328053040e003416782d711ba252c0f6835f048e038e2c5895c80cb014c103800d00ca0b5c99d894a80cb014c20183ff1fa626744ca8567087e10b42e2800d1e923db47b58527047a3c22029c00d087e10d402985e701f6019405a80e311f226744ca89ab058a175c2b38f6b0b1a2572071c43f085a019405a85c5086a014c2f380fb001a038c1088115133e23ec1598998822b003421a843f00a6179c07d8065016a10b42e280e3042204542eb8f6d0b62302c2c68954822b23d447985d30745038e21f8115086a179c390816311dd01960298115086a10fc2f380fb203a003421687250e46038c2e2820900ca267c47d8999058a0ace2ea83a280cb1be421a901d06a223d447982b30ba616c46ea8f6d00ca3bda1a8c69106a2263416285d7074716c47b6435186a220743f485d9058a1b6c6d3804f112a06bc120c0671d7d082621a843f0bce23e44ce89ab058a174c6d38067009e0e8c75f40e3886a10fc02985e701f640740068723041223e44ce80e31345082602987230df210d421f85e701f640740068209065a0eb412083c1078a198424684b3133e038c4d344b381f612cc44b82c50bae13660278da6896717641af8649058a038c73483711255123647d88f711ea23842e992b9084b15b440c926a84130d7c10488fb07da0ace21e842d080200641ff85010a0606d40d7848d2072213c085888111d613846674209886a10fc2f3901d0411017e6d3805f1d7d08261af80fb058a0acc2ea80e31b4e013c104889885670b144cf85d71b4e013c44b8209835e0fb202fc05f1a1d038e16285d50ada3dac6d3858b009e019c44581af1d7d02d62c480e280a7014c1e380d50dc60f341e98435203a003410880b511ca23e41c188e2816b03ec05a804f1b4e17544ce8425128502d644d88890706221a029c43f080610d41ff80b500c2014c38c82b30bca08242af83b78b0a254a159c0b500c2014c38c88ef01f6058e21a901d001a10b4162897d0baa369c0318067009e343c75f8891034e40e207dc40307fe058a029c0b5086a4074006821100a60acc26c8eb5001a0bec03080fb126a0bc6338801907fe10842a39157005a13ac27380c681f7367403086f9009e222424a818f031224e405880bd0cda0c844178715033a12cc4a3885b0c7a164c07d880312320bc41db90c089b30acc1088053086a407400684d90cd6068433882fb086a407421f80670c6217946d3867d005a17544ab467d8baa20e2318c40307fe18c2335c2fb0ce210d480e843f08060ffc6be82971d7e1794318c2090abe1614980888a8c2b08242bdc5850abd0ace472821100a600341598eb50336220427588ee8a8f) (ReplayFast.packedGroup 6 0x37c08a8205011e045c3208403039e224c95d82d500a626340ea890e840b017c06f8641001a0b5404c81ab022a045c15e880b0fee1dfc40190d306a615e41098403131208141068223049225f410085d3043a1734308424987fe290c4a94223887e10d42f0857d12a50836201840107fe2e042c786390d1e1a7c222892111de0eec39b8fd2840b017c06f8641001a0b5404c81ab022a045c1a985790cb219744bd890903eb075452541178e02262208ac6410af2084c28785350cb21974561897b1212075478e8bd10229037e0d58980811f100c1ff80b50ab5017e21f8403086a0ffc04786f901be017c08b82dd0bca090c85b41179572445202fc6f9001a143c07d811703ea19545b1822108de1be408b81f5087a10b402f9039219a0fcc961903b058a2eea02fc435051a407433b80fb001a143c02f8b65050e16fc0598283047a3dac0348dd280bf0aec6d38d0f00be422c02780410492221c0d3885683eb19dc006850f05be0b745b2908b16c609243808932822f0034216811705be0124106908b05ba03ec28781f511ee23ec47a90670ba608dc10241f581f6143c0fa82218bae17b2106c8d920ce163446541f5840a08dc0fa420584d2098c67e41f58a5a0a3a0d5c8370019045e07d800d0a1e0d7c21a93c507de40741e288371336269c47b88990ba60b1426c40df915a037c45c83c7011e1be401780e3836e4cc206fc08f14f60032047c00d01921c7c04788ad001a032438f83b701be0034064871d0e3e11bc2168435003208f444980e32202486c0b481ab034e125405590390e7a25fc4298873104e2194321865681c708f406480df001a090c38f842d022e0124071843f085a17242c58952822f090c1f1800d0e2610d421f85e10562003411e82430e3e10b414282830d8640ec5dd82c511dd037e00680c90e2610d421f85e10486037c11e8117143a0cdc19681ad93660a1208bc00d0e3e10b402484f716f626cc071c2bf119d037e21a82d881ab25ec4c089090c7e1932047c00d01921c7c38e8713085a100c21a83ff016a156c04783eb07c222b450e82dd009240740e9823501661dbc57b408f801a032438e871307fe023c1f483e316ce0ffc20180b50ab6032406a80b301be303416040df801a16ac06f81451365037e19d8c2f048e01b481a8b5c81ab003420186590a76045c29f80d51366037c5968b7d00c62d1206fc435225a407206ac32f16f5023e1ff8403001a1c4c05a855b0e3a100404781af01660d7c32c853b022e14fc35c84f7268e0cb41f6408f886a197c09689f280c301a46c6405386a608042b8875904450036047800d01aa3d5c029802f00c20d6c07140d58b56023c0068f3f03060354006808f00c2014c2168b7520724d7401740d5801a023c6ce80df01aa014c216872b16ea019c81c8eb5036600ba0a7c1f1056504a649b819f10c5048641881a1126d037e030805301be01841ab800d07da0cd400f81ac822b26044fb88ee81c710fc21685c524fe172a06fc02f01b2007a047c06100a6003421f842d00ca08841ab82d5059e083445083c324fe28642e2808f114e0e3c1aa81f4811f10b48218b31050d018603082d500a6018411080df074207d41c48065001a10fc21a88a7041a0f0404740df85aa2292047d22f125a44041028a0505590186029800d00c222dc452808f07420e241b6408f80a60484030c0e3011e268c48882af01c6023c06f811512b615f44cd800d087e10d403089a70bc2174c7ac406181c6023c4d180610e322602047c0df0aca038c08a839b0746117c426880b0efe0d4c02982230402023c019857d029d023e06f856506a60034071811507360e8c22f884d10161dfc11181fd0772200c86980c900a610fc21a8719025215f42f08273011d04a618e81fd07fe257c09484b8877f060c6d343b981be038c08a839b0746117c2b2884d10161dfc1a9805304461bac100897c8747037c08a839b06a61594489895d171a15f4405899d0efe1ce21cdc5650df20184489895d0c8615f44ce820121050e360db8ff686db211c45383c106ab287c017435183063402179c02324990456029800d087e10b400d85c503ee0452178cefd1ca63c0c25e8dfa8443014c16a88b6841b0b5416288a283eb0b544234121824222da0d7cb11116615e44cd41ad80a600ba06fc05301bd045e201853f206a14ea071c05301c6194c019802f0b0e150a071c053001a10fc216801b0b8a07dc0718115822a0a2c11081191e0d04560068053003607dc21f842d0b8a4dea071c053003607dc21f842d0b8a00341428053003607dc21f842d0b8a0124110811900da33ea05ac43f002a10d400c83ff140a280c2f0406585aa0b5c4544053801a014c1038065022a045c0fa80e3078602d40f685b1121a0e841c4820d124a24b410240b580a6038c1e1835f022e04540328061001a10b40248221016a06b43918061087a00641f685b5036a06dc0d78503014e042c29841ad80c21c642da88ce81c7045c08a806501c616d40d640e383ea045403281ed01c509ce21a82f283eb07d408b81150b5601940298207001a10fc201843505e20a2c1108523016a0fdc2c5861b048a00c44fc910104e60f0c7f583ec84e7100c21f85ab05160884291861b00c21c9413983d11fd509ce2d5828b035a09cc13b83b885e304542d5800d085a))) (q (q (ReplayFast.packedGroup 6 0xe4446c40d58df20054006865120c2016e2fe893c80830064020805b01a9039e2e885d31fa6250a06ac015001a100c200893d130219bc16b82fb0c721a7c490837d06fe242446792b51c7a00ba02dc04100b6032455180150cee003429a872880b719dc02d40a991220de45a640418032003432c86510cba010437c86bf02b2021c4bd890901aa073c0eb828b119d01060648041002a0f6c49e4041801a19440208981002a2e4c06440418032010400686bf0cba196400a801b1202039c0fc88c1059609e466d40419d8600340ac86bf0cba194432c8015003602a44a389910082039c0fc88d905963a7a073c6bf050d02a6043800d0d7e1be432c863b002a19340e7828b0082234c1c889408083149c76e4019802a003400c80410642070405486f901ce18ec32d86590ca2197490e86bf025e209c431886d10e6214c0468ded1bee149c32640e78152005402081c115460034201840110d22fc408a86388153005402081c115460034064893d015214d42fe40a990d200540e08019243a04ba02dc01500a72cac49e404180820064006843d255901060208ccd10d1010606d897f10d10056006843f087a10b4201801b002a10d400c805b207202a408b8335066e0cb41e083c5021e039c0208283050e16fc8fa80530376007c0fb80db005a25fc42f4053802a100c21f8117066e0cb421a842d001a016c81c83c10152010414391f5003210f4087805305fe0572020c11701ce0f8c064805b003210f41e0810f078e02a4216903900a6003402082ff006200bc240815d099208920aecb87003209b44314041822e039c1e083c5086a04b419a80a9085a016c81c8053001a10040dd801f0082196c59f40e780b6045c1928333065a0cdc054842d207200341f9871f035e26cc0b1826b119d010600c843d021e218c44680ad123a233416980e7008223a466290b1059222aa08bc0a9001a045c38f838d21320fba08bc0a913e6014c4b181172222003402d801907fe036c053802f112608f4210411794ea003208ac43d00321a7c35d810f199902a600680a90e3e0f841f5871d0e2610b402d9039022a28741d482db086a10fc2f38989130222b447785790bae15da08ac2b5001a02a438f809907d61c4c216805b2072014c21e843500320ffc4348963119e196c0208117033a065441a81151121045e2018401167a0e2c31c869f1241045686384f1255a0572054c0a9019204540d587011301045605482b50132003408a865b0a6a262208ac0a900a6258a06fc6510a6902a602d8053001a02a4071896d10c60f1c38180df120a3cd41c3891c81c7003406ec4010c6502a60648701001a037405486cc81bb014c00684c901b902a615a809900a6003421f842d0806005421a80a9099213e48fa40a9856a0264216805b2072014c006843d0032038c4b4886321f209fc054810f12fd038e5c3800c80b700342008019022a07f415a80e30132045c26785cf00b62bf40da9223266227bc055411783fa0ad40718099022a0034029896309a2045c3668afd036a0742071c00d00a6100407141fd822a0034029840107e6038e38f80e312c5074684c83f0836b10fc21e842d0806005421a833707820f148fa8df2822f028408b41af866e0cb44d98286822f196c0454115801a06d4029896309a200340298b8712c5038e32d84d108f1037641b896881171004268847e80bf035c00f4053801a20dc029405b801a1c7c0da84cf0b9e2bf40ac405380b6159402f82d5001a014c38f80990116037408a8911068a045c09980e3107504ce1828797043d045e20183ff06660eb41e18ab9078a0f1c47b8563113207fc110804f0f1e087208ac05f001a014c109846f01be0cd400f802e81bf427438f8019244640440db80a881bb003402f805305aa1c7c04c805b0aca022c064846f06a6190438080df022a197484e83570a6a273499a8b6303fa08041e183a72446404433980dc822b1c7c48a83c725623f9481e84df0229037e00680530e3e0324380805f05aa026402d85650116084c21f842d08060ffc06f86591586163c08b82590b92173c0998fd5073a21ea099c42d04b2012417282be822f159438f8213022e0f1c28792b1207a2f4426f86412286273499a880311d60c7c8288484822f032446f9143139a201408b8b6281bf1c7c06487010c82026404585352286273406f880516c6237c08bc79507860b6c182838d107d037e29a87010806100499a8201070a0e9c49986730d3e18e2045c71f0192100c0e7889301be022c32c85410a6a16fc18a81d116c9037e0e78403122207540e8899111b21964592405b80be0b5400680530e3e026406482130a5a02d402d81cf1126037c32c808b122207544c8408b839e224c38f80c906a61c0404583c725623f9481e84df022a075444a931d12e50456441931d120d022e045831481bf073c20185350a7e0c540ea852a80b7003402f821305aa014c38f80990a5a02d406480df00b502d62018401035e04cc339808f0cb2418a02dc00d0e3e14b404c80c9085a3c745618535134e02d404783a70ba63dac3ee8d47001a14d405a8c830e3e016c21a941f05da3efc0968635075240444f840df85aa084c2bc86411e3a2b0c29a808f074e080499a405380be0b5400680990356037c2bc83530c82045408b8a4b001a017c16a80990356) (ReplayFast.packedGroup 6 0x67c0d0890510a6207c416405380820ed4019801b00321be434b837d02c60d3c40e8821100e1cec1be83dd070206842b68853105a19ec40f81168067010400c800d0e3600cc488811500820064006871b006624441a18711134e0ed400d85d305ae1be4201840105f21a7c8f888f70406014c31c865913221b6c3f5873b0f260f7403382988067006400687110e36269c00d85d300820b5c37c840308020bdc32e803312561a7c31c8053866e0dda019c3b50d2e1b64410873b00b60d2c45a8e3d06fe236200dc04100320034388871b0df2100c1ff801b134e266c16b83b5011e014c347869f12560df44ad89110b0a22d41a5803300b70f741c081a110e64ad441d40538032003438d801b133619cc201840100a6244417b865d0c71014e00c800d0e36006c4cd86730082100c200837d12560be431c91f100360064006871b0cb2264402082d713361c444d38015087e10d42f388f701f6175c56182e9116a075478440338f5a434c4a686d918ee23da00dc0410032003438886f900a6022c02d80330196034400d8915114a0ed4375890d10d62034401819f0336434c4298883032a0de434b88fc803719cc06880cb00820d3c00686f908061004321837d0036196404c89b30c72150434f81cf1496229a00dc6f924d620143ca80d10066032c0208019001a0054216801b03ee034c02482eb0232463477e8ced07220e4c5ca884b099e3c0a069c0cb00821be41be8643069e003406991f1114e07d449240d3803607dc339800d002a0ba417d81ac81a300cc00c800d0e2210fc21a80fb0b0a179c020800d23e2240c1be891a81970b5c020403380820b5c00c800d0e220104339865d0806100417b86390d3e02941a786f90066200c40790d30e760f74339865d0806100417b86390d3e029434783ff033e06840cd80cb256a20fc22286d918ee20aa065c68f10f6209c421844506b602f47f3884e811302241178826815300540068129256a0482019c00d0ce61974201840105ee18e435d8041069e1be4701867b0c8240b44b2857d0afe00ca02dc05300820d3c00c800d0e221be44cf82d7076a016c48780a907ba1ebc403867b0c8203744b3408b80a601041a78019001a1c4437c808f133e0b5c1da805b121e1974045880f0e760f74054c19f034221bc95a883881171be42018e030cf62634320853b12ce1b0c5c3405b869e49ac407839306fa1cec437892707ba0de40cd889680a7010400c800d0e22100c2b285730af2023c3a188b30cb214ec29f85bf03de23541c8890e80830064006871b002a251c02085650ada15e44114041802a1be400680190e22253c020871b128e022c2018401015218e434f891900b6207440386bb0cf2014a054c01500320034388894f0e36251c37c86590cba25044808a5710061f94869805b123202a44a186db23e22392054c6f9002a0064006871b128e1974480865912820d242b9863b015201940fa88a88153003400c8711002a1be44a7871b128e197448086591282295c40190d300b6246421f843501f647c42f3408b85ee0be448089190692190c02d881d100e0af433d85650ada208a02dc6970776100c1ff84450db2039c4724053970e24da020c01500320034388894f0ce6250c2e98435087e4bd46344019802a24f400c83d90132014a00cc019001a100c20080c90d821aec020805b0c72022c2688909072621a2045c0190e7a0324020800d0cea19bc338890912c626244b789810686034c054405b85ae0262020c00d00321aec36080150806100417b863906564df4020832100b613440e08bec80b71cf40a58bec808310f421692b52151006600a800d085a006481c804900820bdc32e92b5011638f429a832101aa032402d80df14a20294068883f12da22e41a682d107ba032c3d78087100e258499289a681a3016c02082f7001a197429a842d0032012481c80d50192037c52880a5029e4ad400a83211c7a20d4456892112f60b440688a0713b903461a6840107fe0b441ee80cb0f5e1eb4043875b21a64df44b080d1211a0ca45898974833b1a6432891d48083005449e8909169a010406480df001a005434f819d2239010600680190df21b34029925f0081067600a83cd25c505761038272822b0df449540df8032497c02081148033003400c82b50132014c0648015022a037c88e869f02b9065648a816388060ffc22286d911c217442e98fd3121d057600682b50132014c06480150e5224f449080a502ba0df44848961010e0e0443492b5019620d20aec015127a0034190819f10d24ad41be890881bf006415a809900a6032400a800d086a1c3c29a86590cba016c4c0890912f60d3c52b8803101e1f9439d837d124247c480e82e911de28ac36d8193064225f4297866880b7005449e4053802a003402d80df00a5045600a800d231226ca00cc015127a005406a80c92312003400c89b300830b5c17d4019850e005406a80c92312003416b82fb1366006432e8a51119e0dfc490401985ae005406a80c92312003417d89b30082064c00c801b0bd60454328831314a207e40b188c4822b0b5c00a80c92312003417d85eb1366006c39485350cb207e408a816311a605741d9880c82c70e4411f85b312190576462837910fd045e3208904814b0ed41d789328117029404540d5802a035402941159222)) (q (ReplayFast.packedGroup 6 0xa4044400382be053c038802b07fa000c225903324e21f740248e4904b206547508cc101a637b20cac14f0006112c3ee819a8007057c0a78195033e46d413d81431d8608d476b86b504d616640d085b90fde1fb4001901504a20a3417241a1846a14740fd9123256a22bc3fd8aa4833f066c76140df8b32098c06f419b82be03d4752419582be053c03883fd1c92066c0ca87dd236a09ec0ae842b0862044c28e930f07fa10a424e8ee3033e17bc774419f86e21664135819f00064b643c390150f3e1fb426e85b90a8a49f4775419f86e2166413584090fde1ed47758293051a2d6a0cdd30f1d8906561fe930f01ea3a9a0afc15f029d058e0ec84dd00ea1d720afd25f1db9057611a89ba80e301c46be414f80e235f4099c0691d6904a62cf87cc822f48dc017411581ea3ab2076c49b00163092038c03700e1034e03b81c5004a2c0a038c071154647ac838815b051a034c225903324e2012481c8e4904b2044c06a81831d9237b42cc8cc100ee454a06ac00d24e2116493d91eb00b200e481a8b4103160ca419e8b77016a2cda069c07108b22a8c0698eb11d6e2cd42ab844d01ce3a7c06a8e4904c63aec2628b1c81a701c406980e70306181c76440e7801a47ac2268df901fa40e2069c0711c92034c07380ed1c9201c406990710412039e81a855701cd03b672480d315460354226818301cf3b2413080cc81ab0034838845924f647ac02c8039009240e414281530b424bd45a88245249214644da40d3801a41c414691eb02b63b1459a855704ba0dc42268ea71bf240e40e2849702261f3c12740cd80164c3a038c0710b56060c78b407181da113481a80492072096408980711d663b547608ea30b360a441fd8029038a466c0738ed1206649c46f781171c9101c622690390226012412c804d007e0ff408a8be117c63afc0668eb100e20714014874d01a640cc9388deb1c9201dc18088d1200e128424f85290a3e1862069cebf089a3adc06880d31c923ae4940849901a904860128116823300a408bc3010ee104562fd8ede81f7047c3b840ed966a3b22073c49b0932392402b8ed281c711ac9a340df8e62077206ec5ff1e3902d600685a1089a37e422c8039168202d421b854d0d2647847388a0081ab3a546f540d3889a3afc024903904b2044c06880571c9103462cd849b06e2167c31140cd9d7a40d474f40cb8b42116451392f50a9a02d2064c26303b902960528bf48173128c95240b5801a168422c803b089227ec8fb40b38c4212d2054c6b923c5029622c85a116b20a8c13e82370bce0b8c34c87130f61023e01b8daa811711044e040898b3207143c587bd0f6a1cd43cd80ed0e590196006807d186a042c327818f13ea02f490e830d014d016e1ac81ef207d014e00683d1259901060318d9a806700dc79e401b8b3a389200cc3292261005624c8b90801b006401985650036032400a800d08060ffc3058b47013214d405a8659216e02ca00cc0330aca006c00c800d21f24dac01840338066006c00c8015001a016c04489011282014c06690f9126e20bc49a848100ca01044544053802a00cc044890105de006c0648019001a10fc21a8b47128e1a647f286670692014c4448937126a18dc49c80b92112137c8a190a50de6200c1d683d10ac241643cc88e50b0a07fc454408980b600cc00d80c90032003438682d7013202247f285350ca2244444c82ef06860ecc4ad863712ea19b405c808b011e266c05288f723e20452052c2030baa1e42047c40307fe1852045c01b01921c3400680190066016c0448fe505ae026429a86511132264448884352202005420183ff158622d40ea8f1d0b1e3f5447b82e9009e3622044c2d7003603243828019002a00345a38999122a033487c896d12be20fc24080411171016e00d80c900320054006865900b6026429a8b4721f242bc017405b801a196400a840300ca0b5c16788c903da2c92029c0e3003101060ea81328067003432e82f70a6a006c0648019002a204c5a3401b801a006438d801b00a6197404780cb05ee0104019834f086a10fc38885450bc21be420183f90802016c1da808b07ba067c0d080890152190433d88031016434c3fb85d30db21b74308868f0d2e1a54035863902be2d842d586cf24e22f62047c5450806159458880b303de14fa045c7ad21a61ebc4038041076a00cc1a7801b0df219ec30985d30db1016e029804100660d3c00c800d0e221be416b805b0116203c39d83dd033e068443d92b5107d022e019801b00320034388856d00820d3c37c867b0c8203744b6405b801a010400c8711076202948f888fa80a700cc00d80410032003438886f900a624542b682d706fa24cc02d83b3113e0de41c9887a80b749ac407873b06fa24cc1a783dd0726066c43d8379113d014e006801900a6005403282b5086a10fc388801b0a8a17840ae821080a701041da803300361be4029805b084a00cc02083b5069e003400c8435087e1c4400d85450bc21be421685d30ada1b6436e926b0c2e137c401880f072602643f2873b0a920f741008203032606840cd806b011640e441388471086213c5b089f88117006400684cf0a0d016e0208033069e006c00c800d0e221be447e856d00b60654309867b101e1cec1ee819f0336214c1bc888280b70d3c40e8821100e1cec33d83dd0c82) (q (ReplayFast.packedGroup 6 0x1134196845901aa442407e805924f64bd410d8b51048a4924216432d86d601d446d41af86d601d4206832d02aa3334231845922020a0c0ad800300de01ac6628ced04c606ba196c36b08f200ec22c819f06620cb4880822f031511e603a840d08c727240378002888b097c7068d0709ae010a1d6c06d07590dae03a836b089a40ec81c804701fa01240898259088a355c6c58d99024235aa222c44d0092096481c8113008e40ec1fa8119082335b425e8d588233356c6c781191add0dae03a85a106d6111464e85a1088a0e060368b7486d716ac0a285a10702055c4bf84631e4e0dac22c910125ea0a0c4bc841088c70e044bf81570b56051403a85a108c6116488092f5050625e4208825f04d232dc25e8cca88c7118c0368f2d191e12f464844639ad2367c25e90bc870301d41c0845f993a111e0368d9c888b00ec22c910125ea086c4bc9166882311ec4e289e701970b545dd40a381b63f2409e918102d6028a03ac07501960c0e18181d12539032e0348075206a032a1f2c0132366493c0fb407588c6497c0318d13088e118c033806300d21034001802b00ea036c7e4845f23020ba42378d9302b60f9428e9191080a0a343a4407599e6103400185ab028a00ac2b283fd0052111465b81c51a52476c3da87c10e5a104403a91db0f7a1dd423881c50052098c180813903b21d74125444584864594224814109520db49a7801716a645bc121844518f1111e223834486570094195434580c6344a195c1c506e2098c19580770689111e206846300ce000c121916700c6111c65b8ccb00c612f4694444788c61034033800300c616ac0a285a1089211e42238ccb08fe33ca223c24322ca115410692f5002645bc01780d9088d11fe03b8027005601341fe81c50e5e1d94874811f219d11e60318cb688c71034033800308c611345988069081a019c001844d207600ac1fe8479008e381c77e8f411cba009443e4479889a16ac2e8840d00ce000c81d8069005615941fe9039008e0124089825908f2009c1a48471097a476c72987bd0f6a0c040e287750f82401c12581d920aa10421a4ce6306920d2a23cc0691c1511de0348b7488c701a4065445f80fa04f412180db1f92459423144479fd611169e88e4a888304e41ec86b3255e0a2e3d4828a819701345ba40a58196029221fc455095e4a4491788f0887b3fac8b144378dbe1c8a21ad4430f52108a158c21b056110b62d0820307fe1a7435185c50afe1782214c4490622198c36284da81ab011c01c821b01a910968fe819e85d301f409e9208851f0ba414740fd889a03f412444038c3e06e2200d22f25210fe664483f887ff12d428c846b00390fe667c84b50c4214fa1fbc07f00fa12d21eec6990e221b2a1edc15507af00f403e801c879b179482c82a88167084405986ca8777006c7be416f93a615cc4eb40fd88b200ec838910920720a9407e8153243605bc28c801d08d602121dcccb119660ede10b8cae86870d0c7b443b581b64b6a1d9c13528110ec64e38a24875f11dc90643ad8c1e32a21d4cc0307d6462405c87ab275605c434193d1189e154c7f043a784fa16841bd82350c36189497a87770d962a1a168c44905a10e865a783a087474bec35f82a2874332745a993ea873b00dc6dc439b806e37021c9d2c10eed0e3e1e9805c871b01dc08f809485b30b64697438b8296187c55043818b5605140cf43798b422d6a1b6c4a923510d6609f91b486ab020c08843538dda179a1a7d07123d60a340ad9152869b1684263824886973d8481a8f02869301dc1b881c506560d16399842726a50d0e2ff85f51ed90cf62ab925f1abd0cee2269276865f00dc6e3432b823e01dc0e283710e5e1d948be4321a4be3a4218fc6c315ce18aa18ec0db27ba459a18ad217048a459a189cd8f01ea36b2174c45505d10c3661a864f25050c169878e7485ff03d46ca42fb9f0e03d479440d1824e034215bc2b715690be61e9929085df0b2c51242e9895a16a410142df9cd2050c70842dd867a0cdc0c390fe85b3180c699419f88b2168406592f5033d0b4e01b8d8c85a316848ef40b58b4202d422c92f4859f0a445cc42cb87ae0f6c7ad42c9807249e422b9033203a0aac89683270416098401742c1a212407493d936f03150afe1938208857b124450e42bb850e0cfa159cd8b006e3bf2158d15716a10abe35a910685471154108828e85333fe4838428f88aa4bd48018202851709bc18086b30755079627284ef0e51003600681e4850f0034524427f801a133213cc00d235509ce00689b484db00349854261801a26fa128c00d2635093e0068970849300346fc423f801a31d211bc00d245508be0068b40844b003440d4223801a48ea110c00d2091087e0068b22843b00342ed421b801a43c2108c00d0d35083600692a8841300349664207801a4002102c00d1fb1080e0068446840300347f141fd801a3f1a00ec00d003907d637486aa83bb1b8428340038006057c03180371af9075e14681c283ab4aac95641d1846a2d6402f802e836b08d401b827d0a6e4a74172821b1fe506be1b889a0835b04d40cd41ab8f7a1cd40d0c263231d067e00684491bf210dc14192aa8337149413a82f28007000c66f4195a38e4f0c3da856f16bd057e0368eb4829f33740368eb081a7012c66d80691925000e0018ece8113) (ReplayFast.packedGroup 6 0x1d6064807502322a9c2a8813b00f24c14793806d039636241258d6880f304ec064807502322a9c2d581450aa202dc03c8dbc82773274064c47700ea16ac0a28119027615440318345019234b209dc4510b4208bc6018011002604ec06c8171237904ee8b792f5102e50cc9e88ef0819301d42a885ab028a046405b8aa7027633cc014852523ba1ef43ba8609019104ee16885030d860fac09d872b0652194c34540c9819232fa09dc2d10a061b0c1f581ad0e5606443298543232902de22885a125ea036c0a5916722de08b49048011002e01ec05b4119843201d408c8063052615446de813b1b1e09346b7413b827615446de819b1b19072e13282711b11046603a82190526018c22385511b7a36e40e5811904ca363208ccb950232354a14cc60d14a50a4e10c80631b55086610c83311939086668980750aa208641318cf284330864149916704261f2c6794293852633d466184bd195d08660e5829319ea32bc09c8218852734b42058cb68397036c8b782e880eb003c020800f0396003c149800f00e90a4e6888d2319e214940e282631216401c1098301076a32d20e5c5651a3e2e3c0e5407580c636da020c041193601a4681404180da0102007c299206a0a4c22c800f00ea103401b822109ee0d0214cc32b081a0a4c03a842105310d0621083e6865b0ca45bb8b36865700dc149c00f081a000c03388db001e497c206800304eb01ac1a341ad85421b8c1f08c7e82530dc409440e58a0209d2007c00f206a16ac0a281ad009a116401b8f6527d6407414683a100da305c0728bc0835b06b4149800f206a0e020d6c32b001e40d40d6432b801e40d45ba8293801e01d4206925084eb11542d08b5b0dc228041078bcb055106b603483a082c711c401392e082530974093842327da1e8a049ce67035a3312007c00f01261134023903b01f9024e094800f08b244040ad91391eca410c03a840d27c60a0c22c901d051a024c036816304ea33bc6618761004e047c1b8825d19ea2784149844908ba0d3213ac06d04de07141958465023e09d2195c26f00da07140908cc704eb3ff4668416399660edc65d409382c6024c1958135065a2aac13a8745084e1cd4314432d8386394a13ac275102239741a08e668657381c6fd8ddb1c1e0936134824b82460d020b1cced1a1634041268cb0825300dc007411982760d02007c075001e10349f140e58046070a05bc0db0c3e06e413982f923c9003e00780750232497c28d80b701263634206826502522aac18081c50e8a1dd407281d88253355c29080e584262d9a05bcc95191e093464c407981262a246c682650682010c6ab8d6b0e8a071439a832c801f0464007807524be103405b806301ca00ac1fe80790272058c679807500c600ac1fe840d004a0c0412681291a2906563de87750191058e78e8d37004a0c04094c263038a04a40398b670e5a084c45f41298892065205bc07524be018c07282b500f202dc0b18cef043233d40a084a9175e04a210cc02708e2476c3dd900d286a33fc400926d19ed058e15a925f00ea02dc072806300f2098c1808163042b497c68941638a4a4e0205bc07501ca018c03c802b03260ff478e8d17004a0c0413181c5016e34dc23891db04961ef43da87750f82058c39640b780ea1034195407980560ff46578cbb19662cbc599802904c60714292890b238e085410c87bd0f6a1cd43e0872d081e118405b8079052a0dba195c141095210a42108a0c832b05041b6400f80ea046492f800f08ca018c0ca8cd1065632aa0cac11f195e32ec13181c50329003e08c83fd00ea497c015806307ea10240078cc70657330c126c5250602098c9c0400f87fa01d492f802b00c60fd4204800f04b20cac67784bd19ea2dac094c60919fd003e03b8063065633bc01384bd06e233d40078cf7045e300c27f9043123d003e01583fd093a1d8c8678129049a003a195c02b07fa0caa204cf1d065633421fac063195632bc65d8cb30a4a00a4131837108121ef43da87351fd20dae9f6804f01e50d0629282f2823301d42d58341089a2ec481c903b0092044c12c8118835f363c0908d6e8233011c0d7811906c30fd46cc411982320d841b5845f1ace4f9c6b5445f897a04846c5436b9aa64f9c6ab43619e3a35cc0908d5c823304646d641af87fa00ac034834906c20dac0d78e53081639721b5ce071bb637ec1b88abd238d0d8670781af1ccd0d267068349004e3d021a0c0750682327403a833106833c9c031806d1b4636248e387bf0e8e149413a8319053e37f46b481131b3e12a45d78a52866301a468243038b8608443d8421b8b8e4aac94a41af86560d2c25e8efc81f709bc180802501f5048612d812080eb06bc18181af047a14dc5c08b39206a073c03a8565081a086c231845900b247f480e91b3220204b44d882c706820da41b0835b08f604bc0ac87d1177628d45078a23139e190c3868a4a843706bc11e8075167214dc5c093eb206a111c1d041af835e00dc03a821b1b550cb61b88b6d1535086e01b925f0aca0bb464e41af80ea10342d081af043611340738bb124e24a04103800300de36646cf8da104ae355210dc1af007a10342d0821b08b23d9402b805925ea44040968179048a0ac4001806f00d634046838cb104ae3422122c4490952092210dc07508bd06be2d081af0072))))) (q (q (q (ReplayFast.packedGroup 6 0x21c4420884510b215e40cc8a6e8207141c58b89ea81cf02f407340fd88a2178420a84fa81cf008413e85c7046a403a05ec081004211449af80d52086055466685a125ea0ad404c827d01fa058c08180bd046a293432380f7011a4f440099174817b008413e82b5013211442d092f501aa058c86a8ae30672502c05e82f501ce23b40f7822322fe21c4422857915020bb47bd41038312040a0b1c01700f6089c0f98307067e4f448ba4103856a026452680f70a0e219a07ec02108a2035404081550b424bd415a809904fa47b47fa843301fa177c00e80f7067e02f417a81e1005d03f603d8a1481ef177c04640d5804209f407b408d867e424c9a1408180420e9c04684af046e11442d092f5056a026401080d502b203f429c85bd151a1b9c35581630102040c4b0907f08761c9428641638042023422885a125ea03540ac84af056a026407e8a8d0dce281401e82050bce09f41758a3b005d03f613e80b101fa020206ac021011a05ec01e84510b424bd415a809900fa177c0b1822300420ad404c84510b424bd401e808d02f601f42ef8163040a04c413e84af01aa07cc0c0c13b014200ba092c125151e18b4565838515b5035603e80d5151a40b4056416380fa09f47fa816282f70a840c0843e82c705ec10d408d80420e9c046415f95e6235c2fc870715e9033e067815f15a60e44577415f873e0e6456240cf95162aa41ca8a988103168497a827d002e020404181f303f24d1c119822727a229fa046c02102be056404680cf01fb09f42e380b126fa08cc8ff40cf84fa14e40f7907f05d502c60ea85c6811b057c0ac812f26be11442d092f5056a0264010827d0262073c11a81f301fa07ec00b853923f2042c4fa818f08f602c405e85070d1611cc51889ad14220234067415f807a11442d092f5056a0264010827d00fa177c11a80fd02be0c1c0d6415f88a2008413e823501fa0f5c01e807d0bbe168497a82b50132057c09d40fd854203f20afc021046a04c415a809908a2168497a827d03f614e48fc81190142448a09dd14d2692444a092c3d515822a3a08cc07d17be02b207ed291078e0b8a07bc2a125220f1c17340e788a2039c15082f881cf313c88140d580fa00f418491f9255a088c2e34093a45e22ec1bb40718b422024895406186e210d2028c13902c500ce8fc9224800b03dc00280508043018401b8459009a003c2d58145004200cc22680e701aa40e48f5907124f6024c12480fd02920a9478e807124620cb45a8805724960d7c27284ef25820a62038c07100de3bfa019c02100c200cc0368cf2806700dc78040218b560514030803708b2003c010844d01ce035481c804923d641c493d80fd022609640ad82a52076024c01981190c1a01bc76d4119806e3d540148037238e1ef43da87751fd204649188b510426279208ccf4d27ee397a019c037089a035407e903b1d8601bc0194093a0e20a9401b80d501fa116493d80e7089a00ec2d092f516a20ac40a3842c806700dc0198f3d0aa23d12019c44d006e039c06a80fd207641c415291eb0492116493d85ab028a1594019923116a20cb4123836706be015c0f28a528043057c035815f00da008202bc9c3220100860c8815f00c2046402b80371d6a48c42a885ab028a00dc22c803b220204ec7aa80210a4a471c04987bd0f7e1dd43a38125033504ee53b84ed0275066e01b825f088a27fc1099166824b008409292208127471c3de87750a4a008401b826503b6024c10991671bb506460af805700c201b4010803708b240740eb8e5c826701bc099415f823201846898551029e085c696414f806e341209dc4490b42460c8fa8283256504ce01b8d008233003c03081190276000a08cc0570b5605140308037001e0464099806d08b244040ad921b006e3d3c72f8c1b221630f47044133801e018402b81330b56051401b8b4b1a0633240a7819f062a348425e8cb4829f085c6914133806e34440368f3c80af018402b815f0266018412285ab028a053c0c8806f0aa23d9401b8412832300a429291dd0f7640340378037032201ac683419180d648c47b2803708b2342486e83b907ae0164880812d16a2145c289915b0a0e0d9c5868b0e829f04cc0a7806082bf04cc030803700de01ac680414f801e04ee037803700d6340a099c0611eca00dc0a780030aa200dc09d815f026504ee672806d082504ce10b8cda80f34ed43b287b9238d018603080790266497c46d413380ce01e492f8061026501e603c855100c2066c553813b0322072c03580231aee360c72491dd0f7e1d1c18c419b833601ac0e5c13b1939066e03c819102761544030819a835b4a6419f419b9aee324c6c1802923ba1efc3a38b89053d064609d806114d6326209dc067027505c628b841c829712bc21d922f175904ee03093828233099412d8d0280f3003c030800300f201d40378d9a81930fcc28582ee816f003c020407980c2003c92f800300ea01ac64d407580ce000a030c075089a40e4089903b008e2ec492f803900f202dc06480611e0103260648119063601a4208411980522eec7ad84070f761d5480694351cc6453c70640c99e7e01a46d540b78b4245c42a88451016e12ac28083790dc203947fc8a01034a29a427a40b78b4245c422883f90b8a1ae41ff84b508ce26da03cc07524be003c7a580691b6d) (ReplayFast.packedGroup 6 0x4ac450290bf0bcd00c604084510042168497a8031010e08a40169103202e02fc04681cb16f643d20e5c03108a2020402e8021010e0d940169103011a02fc20c85a103961afc35c937d0a8605bc04990e5091e2ed42338fdf035a462c2d084510d7200840498131042625fc4ef81df0399072e2d085c50b8e2e7421990e503f9023680b804a810f008401884510b424bd402e80812732027c06c808721ea007c3004087810201740188021013e11442d092f5010e055c0d981a5011a1afc35c8236810f008422885a125ea020402e8031013e029c9cc8131010e1afc0f08543017b25fc05e81ca810f4e6422885a125ea4bec5ce808712c2003439290e50dc626dc7f540878b421714219845125ea029c9cc808701fb25fc0ea819e813f04bc0ac809f0fa2006492b409f88f62eec51989cf0aea104a046d2fb0e561c9c4b086e30dbe4c9c951403188a2168497a805d0102008404f86bf0d7200bc0188239045211ec07e80a7079a105412f808d049a42fc389929084bf08e49be84510b424bd40988157007a076c8f992ab03f218e400b846c849b1afc2d0808d038242fc388929081fb1684228809f004200bc11c92f5010203f4389824d07d903f602582290472114488091e9044249245df8507083a1774960409f88a2168497a808100424bec2e285c7086600bc01880fd014e027c981424ba1d22dd4937856a848f06b481440fd8042077c0fe91f3045208e422885a101fa091c1258a1d0e2e09361e185e68497168497a80210e4e1b8c025923701824402123c72b0e461b8c50e40fd88a2168497a89490a0e09cc37080fc848b4df40fc80170215076e01e85a10b86076c0fe4237826211442d0939923f218e40498354843702bc1f74219876632ec09c8d368427114401e91f303c1079673f8e231f3a12f47bd41e18b424bd435f86b923f2024c9d341db820245c2085c4510bbe044491780930bce0dcc154408788a2309c2d0934f02164c9c91b81ad010e0432085c4510216043c2ef90bf0801075e22881ad2045075691788bb2085074e0e98b150e1a2bba0e9c70b0e0e2bb20d4c1bb18b207020a5c9d1147e28f452085f10ed227f209ec25d1eb503de7ad806900da32a203fc815009501ee0a5820680bb01ec040807f0b4211440d6805d013f18345ba407f8b42114403d81ad010201740e5407b804201ec2d0807f013a027c07b802e80ff008404085a100fe04f40d3c45125ea029c8b3911104520f3420a9343246e1f4c59d413d804211442d092f500fe029c03d813d2086036c04081a9034e459c9e48229079a40a453681cb03a607f40ea81d7070a0dfc5648573158d075e0ea81d715b215cc56b41d787222afa0eaca9915260df454541d3923e183486c41cb96ea01a40368ca2814f48149f5407f804201ec22885a125ea055401e807d07ae47cc2ef813b014e01fa081c1031a762b7a081c103072a0e2456a4103957e0e0c56240d395662adc1c48ab080ff055401e91f300fa11442d092f5026240b4049807e814f01ec0aa803d23e611442d092f5004201f42ef83d702760284040802f0472456c025c0d3009601bc2ae409b835a4bd49d2808786e6024a03fd3a51be6196c97c400d8b8a171c219800c80f711442d092f5004204c404382f7061201ec82c81ad2046040c03e807f013618e437485e7078606e4053418f8f8e24fa053cccd014e00c40f58415255613ec28389bd21d1040e010808705ee11442d092f500f606b481183090262066c07b9167014f333405340f783c207ac00e84330b91029e9a081ca811b06ec0dc871f07ba029a03dc087004211442d092f500f6459c046407b85ee0c240f0923703d6035c92e85c9086601ec13c818e811b021c01082f7011a4d0418384510b424bd494c833f03a615641de408d8042021c17b830708a2168497a808d002e01ec19f924b246e45d2046c03b0042021c18382f708a2168497a801d0bbe03dc0f082c6810f11442d08081011a0c940d6808701b606e4057c3e3278a0f1c94840a7a78a179a043c451011a00840ea80870b8e07e400b9403014e040c016841a810f1144010808d0b4207540ef83d7199a021c0169103039a439405786ed204a179c32883c307921db450640af88a2168400890e50dda179c1e180af25820ec428840af8a1a138c39285c32449021e22885a120b2021c0578a830062410431d865b082a171421781d70a0e28e42a58a3d155a26b20ebc451035a1bb407e41d58b4206b402e802103ee00bca0192c7205a024c4618ccd039702f40e941ad87a60f3c2f3419f8eda282c50983831411023601085ab028a11442d092f5011a48dc03d909301ae0bd4063408d8b56051422885a125ea00840fb8017038e067c532808c833f0bd4532833e833747e408541998042064611a929a810300841d38080831f2fcc063417b802607ca0b7c6e10a021ca2081c65b17e502f605e816e81cf28f43808a40817b15e42ba8a44810302049af82b50132008413e813108a21684666815501aa410c05e80e70a72040c11a847b02f6481c0f990d512c2503c83f803105c6058c1478223085e2b4461c80fc82f711442d092f5002e004c147842f0b7a49049d641038042039c29c80bd0102114406a904302aa333413e817b199a0554821810282f741fc2838a2514360dfc4f54163904a)) (q (ReplayFast.packedGroup 6 0x4354530937d13be09f402540338b4211440098c27001a017435e86c5004204c431c8487094608bc008923d099200cc27989b71fd63184017405d801a004c117803b089200848a480390096003422480212292004c117803b21ce4f2402e80e5034a1eaa02ecc0309fe11240109149045e00e401d839707de41e407b40138b560514009808708a200842d0805d152a027202ec01308a2309c010800d026201741688b6b0a7207b48ac87b3175d017601084510026021c9e4821a8027021c046803b0072012c2288c27001a0174362802102621af431c808d154e411c36184430072004c008803b010e11242d093c9072e02042e480ab099e132418e846d26fa12240fb923720b210540c6809f014e03da055c039007642ac07b4081801a1b0c0108397154e411c00985bf013607bc0558081215502ae7ad813d05ae231a053d0a307b223fc1c38916813f00e47ad8e0f1a1604d4851405d811a00e401d80870096003404f802105a214e4281805c813f023401c803b010e03dc01083971289026e9e49167240d02362288c270042003422481310b4247d48b884a7094a4d1c2e2408788a2309c010800d154e112409885a104fa497c01b823514f20dec8f69149011a03540ea8b6b05c6062429c86bd23ea4ac42858e570c720044009898701364f4490380d7010d026e00981f3220a0d6c0a8883302c639240918cea811b112422885a104fa47b497a8a9516d614e41f8823302620c8c1ab915902f629da040c4cf13bd01fe52e8a5b0df6296203ec60f0c123d5202fc0d9003e4d2c7f5405d80ba1caa019c1ad0dda13ea006c021206a114400680210a72017c61380810b4200cc83f8a95013a4f241f7807d036203640db807f10ba48da03fc53900ba01fc01e897f015d01fe2288c27044a02b49a5407d804202749e483ef08a2309c053853920fe00bc0f681e310ba48dc143815712fe01f4843884920fa214203ec27903761404793824b01d500ce00680210a72017402f8081006601fa02ec543208a00ba019c451184e008429c81310b42029c9e4830f0162036402e8157034a06cc01e803323e610bc2e0809f005a081491b80ab2205017605880d9004201740f681e3005a217403e9103003a11a4046808480bb02c4010853927920c3c2288c2702621684059934b10ba490c7f5809b00b902ce29c813108a216842e085bf006603f2058c02127921144613853902621684017822903da078c42e80b102ae00f4019828723f208142de833f05fa03fc0fa40b1837201f40d68279246d01fe02f8021001a0204097815900fe02c411c81ed03c601f413040b188f61f445dd8a35139e15e4209407f82b2008422885a1005e08e40f6885d00fa08140468ad1083a091c03f408d83c611446138539026216848fc808c815b079c2e085bf086e02b2057d39103c902b62288c2723e60074071922481571fe4872409f807a490c085407d88f600f44bf884910b221841668bba80bf0084006807d013e017c0f7802e813f01f4010800d0102114429c85a1152a027406d93c9150630240d3409d87da445c99b407d80420034040807d03de07a40179167049e00ec025407d8042003404e809f269614e409884510b4201f40aa80db015a16f4057908f042240b400880aa815f00842288c27013a1684098800d0a72027c9a5807d02aa029c0409167015a16f4356904501b6044c28e816f0d7202bc00883f7244902be055846f1e4e10143dd900d015e130c79640af84d203c2056c09d0b420084098800d0a72027c9a5807d08a20754092407d88a2309c01e83d700fa47cc0f1809b0301027e0f681e722ce0f6a04ec021001a114429c809d1506036c04f80af0b7a423c108902d002202b2057c0210b42316c08c805c813f16840f385bf07ae0754666819e813b00840068539026211442d08a830a86036c04985bf0b7a00cc02e40938e560774392403388a2309c01e91f30065021e24480c681070274921405d83aa277a019c03d006500c6088816702d648da006c451184e0084018805d01021684006815902ae029c9e4803d0106171c95580870489020e018802100ba00340ac93c90d1a114461380a70102020c0f5937d005e06c40d981d301ed020e010815908f6114461380a716f6055c01e93c902621684049822903be07f40ed83cd050e040407f80830cca3f7c0fa8638812700840ac847b08a2309c053802f036206cc07b809314e6032c575409388f60f645dd870d1609003602e8021001a171c049816926f9024e0068021010200c422885a1015e07e411c8017016207544ef821b07e500362288c270042017404085a1016605a40f5937d061e00bc00685c50c42187405d8011085e024c04f810d035a05b41128fcd136d02ce010803100ba020422885a1015e08e405f80bd0b8604144bf81d50166214442a837d10b102ce2e1802103be11440fe922508d602cc0428147018209440dc804a820b00840ef8451184e168401e8207050e47cc0fe9225246e04140eb92f3009502f601081df08a2309c2d085c5085e43cc07e808d84720a1c91b808d035a0432057c451184e0084018805d0102168401781f7264e004c0e3809f2042029c9e48225035a02bc0de850513aa02f20b4c23906b600ba05fc3f3015e28a2046c0930d4a0dcc5029064810f16840d6816d02d2) (ReplayFast.packedGroup 6 0x4401085f7006100260368035003e002401b8f5c8013002401b8e64803f00fc7d68e930d66007c6374035806e3d0a019c00d006300dc7b340218bee0082016d135074900860108011001a00c40198047005900ce006802d089a4dd45ab826f2072044c0198de700c238ba019c4411f4100c603680330062011c67e403380da00c47948cfd26ea39641b8812704ba10d2018d0351a6100b60368d308043008401b8010804300347ac4011805a011c018802d004200340198011006a37145d88291025235c201ac0690023003401086f90b560514008802d006200cc7a18f051eba36841fd8bb10fc6005a019cf6700d2373a018c5f7005a011c016844d0df216ac0a280110042003401880331b92365481d84411ac100ce0348031889a3d247b18da7176240ec73481611c2100b601e8b750043497c01085f7001a018c1cd4021801a17dc698401d8932005e0e2859b052e098c8cd4011a06a005c07b8011002e036c8d9803280230044016800d214a007422486c5006200d411e858f17022e1422d80210b76010413f91f715e207249eb4041847a0f9201ec06d263d00d600b8033801a004a00ec011002e00c400e823d00f90076016800d214a00cc2c78b85003a42749c681f6806700b400690a50a0a007484e81f7005e14f40d883bd0432039a018c017001a14dc009402da7923ffa010ca7d0b92168c2b1401784fa00340c883df046a005ca2382e4803f09a46a0401787be005a00ec50515e10046008929717ea0a040608b748023004400e814d244d007600e807d01ed0076928827d003a2a1c1ef9123184e017a00ec19101ee0044224800d003e057c4a286f523ae1a841e986ef12520cd42e290c50c5e07b40f3801d22ce021200fc035001a0082008d035001a004400980f6802300449284017846a0062009c60f053217dc7b54011a06a003400893bd2062004c13e82ad002e4f2428283ef066a0f041e2801f03d6034c07b807f058a013c14c8da2803f073c01791670362007c0a5932702121a9a00bc011002609f4299853903da07c428293c9005e459c1f781b10bd20cdc1e092fd0d4e47e40864013801a004454385c718b6309c29c8bab279214140098235200a016c01680ad07de10741e090e517e600c48a240138b8e14e4299800d277a026c0178017036217a402f819b07be03dc5578609031d0046008866f0ce2057c4f1401180220174009804103be07ac11c82290a0a040c01983cb037a06fc06d802d02ae105c01e823e80830034010827d055a010202ec00d0022008413e82ad03da010628281d31eb60b543c640338576410a010d019002640bc3fe81f70a7a1a14346841d0c420ca42474013885610e2008c00d0b8e14e4008802100b6004a010c6850a0a074c7ad82ad014e2a641618a848023171c2998a87001a4dfc175805b002204941e482e68033017c017401183c63f44113826d083900362d585a10042004429b85a7028a010401d84590b224bd40078019001a00cc35f82a30b86051c19f823b02d207ea019c011004214dc2d385ab028a0104007800d0066029422c85a100324bd404e86e10b2244ec0a3833e80671b8401d85a10a0205d43ff843b074500360078011008200342d581450b42116497a80b50042029499f803300060fcc165850d00ba05546668a2480bb05fc03d40338082486c007401988b20a9c1a9400f8022010400685ab001e05142d0845925ea02d401080a50b4e4cfc29b8033152a017403887130d7e1ae438f8639010e0fb400c835f06ae07ec2e182490962119c0aa8ccd031626f47cc4071802200842d581450082029429b805d0b4211640198a9525ea02d494b808707da28741b18507010201c2043c5a100ba16ac0a2804108b20234019405d8022010401980210b56051405280aa8067004402085ab028a168422c92f5016a008429b8033047a01740ce808197a2407202ec011008216ac0a285a108b24bd405a802100ba02fc2838a01015e1ca202ec0330022010400685ab001e05142d0845925ea02d401080a50b2200ec99f8537047a02fc0018509013e4a44153805d05962a642e18303042207dc8db813b02b204bc06440338042004402084590b4216ac0a292f5016a164494b8033101202040498683010e0cfa019c02100224a5c2d0804108b24bd42c885ab028a14dc019823d005e021c1c7901d067e0da45e8403380420044020800d0b56003c0a280a5267e032c0af8032819701040088459140216842d5814525ea02be2c08e4080830044010933f001e00340578040818f302c1a140c180d20eb205ac0b5084902fe11093ea817b09743b840bb87f6468205bc3330a2902ce6438d4a8163501c6a840af815e00440108b5917ea074484e40af8022008499f800f001a066402040ad87e60d7c01681a8815711642d092f527d60fca053c2b9056e29ca04fc38f256100462d581450021023697a83e92429021e880803b16ee09e40ef802e806b108481790210069004601090350021020622c85a125ea4faa008c011001a003c0408087169601b460d408788423902040c011001a02da02ec25d04d2340a019cd2700da3d6a009c505019d00460109251001b15442d58145001a004c117802100ba1b0c2288aa7208e1af43628039002200ec2518c27026218e4243923d09a2132423a84f30066))) (q (q (ReplayFast.packedGroup 6 0xf14393407d8946112422b803b0406168c918881522e60ebc03e841c80cb00e40a19281008a10bc032409d8bfe34b204dc2ff1ba9024e24e92e4811b13fc69283a91a4d00f62cc803c80af114c40a8057018a05c413c408b8bfe36f2043c0cd1ca902169878cca810339740d18e0680ff050427f816d259e439c84581bc80fb128c24384e9043e1b14269407b80ce3b92038c0710bea2faa038c0091a910186229881523d2265c096817901f20afa02fc0d11cc100f608d849b04d600f202dd36f08a648c401d82ab064e083c20e90e50411013e2fb85f51a91002e740800b1e3d00f601e82ae8017126c2cd80e104c61cd4005879c80831ad413381c5004a0c0409c92af0fb21dd439a87a703b241ac1d5860303fe0a5496a403d86e21f6a013c26b0199008e15e8023005d005e22b803b089a498493c901d20720cec155912d005e082c1004005893a0594002401582b61e12007c017001e005400685f71eb1005e00a8f570c06003a00ac60f001f003c90d80151b8600540348f5a802b005c01e8015089a40e4089903b206a2ec400780472436009c6cc8d6b1aae03ec6c5402786c210440d78d5a802f00f400a844d00920964006800f207616ac0a290351762011c0138017008201a40278f5f1ec62c641a5404f9c1612f47ac8e671632394a013c03d002a11340248259207640d45d8800d0b56011c013804180d23cfa013c3fb00d2013c01583491c1612f403d91db2802394a00ac00f0a0200f490d805f008236ac00a8a9f089e107c5c28419184e016a00ac05f001e486c01e8501002a009c02384111b71010602f803d008e003c013921b00fa0104038806080fb017c01e8047001e009c280921b002a3674038cdab1b72183403e405f801e140401e8071153e113c613805f00fd016e02d823080ff01a40388061818e174403085ff1ead01c601e8047001e009c280801500d2013c5dd8f3f0a0201fc3e180711ea201ec7ab8e611c16165c05d407f8f6e4bfc705407d9ae612f46ae407b9c2212f4734404f809e3cf2038c4dd17ba103a00bc44f184e140400b403d807a003c90d8b7480c33d642a88f54807b003c90d803c80bf107c5c282310832016e37283e30b061ca2020c501027e2cc40b692cf245e10ea00ac13f166212bc0b6801513a9009e280903b01b605245b790fd037601140178c610509005e20f94310832122c243854f0aaa43d405484ca802b030c9b4400f802216ac0078041089a2ec481a90392076011c0248259004e01848f4801500b6017c79f8d9f06963d747b18e6307f6127400b405b80b6383200ac0151e7e0fec7ac8f531e0200746ce4061855a20544cb81a506e9016e02d8e2e802b01ec03080711cda395473e83fb002901ee7138ddf00e3166c14880ed1521009e0088041089a012412c90390226011c81d8bb1001e16ac013807106963d747b18e0d1cc612740be40719e7e01c40278e0b01a239949378e5c80e33d24708926f1ecd018679080fb1d05009e008800f0082113481c8113008e40ec81a8bb10bf6009a02fce7b01f63c6202dce171c5638046f083fb0dad009e013805f1c4d009e7c38f291c5e3a34013805a80bf017c93784bd1d25017e78881211ce9016e18080bc8083010468280410022003c2fd8d30808300441c0805f00da3d6c79f85ab028a016c281831f022609a4020405b9ea616ac0a28c1f1ea204dc02d8e0a80bf0044007806d00bb3d542fa8f5880b7036c888802f2366162c4bc8c3e809f38247a684bd1cbd0106361844917de022c1794011808200447ab400189324b8400086a88087019c02740118082010c02080111d6a01560338d9c8087060c79f40318006019c46d401180220104021803100aa1d0494f4055808e3d4402a804709321ad494f841f222211ec5dd895115f62a749508a2f0b5a2be2018c0471ea2016c0188f3f0066382a02dc0471ea23cfc35a849900663c047058029020e4cf4093846f1f92398202ac04704b209dc0228149027e0bc2021c04100863cfa027c1831b39010e020818316e901063038f7d0306181c01fc0691b7d00d62ff8f828067192c3eb91da80430a34010403181b64d6c888402d88a6265c8b993cb0bbd008e2488a1e804316649ec40119ea600440348dba8023060c7bc40098bee00240108011001a01bc7b340098022002400685f71ddd008692f8011004600840358023801200446718063006e3602010c067006e3282008c60f0021004e0348d848023004c224801100121be400685f70042343c75f82cb009209641408f0920663844938812b060239a449183710059008601b925f001a17dc3c1401380121be42848011001a17dc01080371ec6004c75f83f305961acc57790a515e22ba42c690c3005d00862fb80210482369a010c5f724be1e0a00fcdb300ce3b2a008c009002200dc9f94011801201aca104009804200440049375003d002600480210046011c6954023804200440368035004600dc732812304d20dc40e18043051a1d1439f80550e6a3fa40ad80f28013004400493750042007e006801f0bee350200fc011004201b42fb803280130084008800d0012007c1ec8031007e34d47438b57206a38ac792811f0602096c167403f801200c414881291cf900c61ec8d411f5a3a4c5ab90350d66049c24d8e371e5e0a2c25f401f801a) (ReplayFast.packedGroup 6 0x1ac0038019003e2cd40088d7c803f094c0074019803201b40034019800e01ac00880191d6200dc6bd40198022023c007401180c6001e00f8007002100560348ebe800f00cc012801f000e008400a8027006a508c001801909320fec08e40358fba112c1ce4015804a00cc010827b002a46d200cd4230032000c01b87dd089636b424c8da907fa047200cd423006e36a41fe87dd089636b413d824306b21ddc00c4027806e36ea010c007013e023a003c025284601d40198007236a09ec0128015806a46ca003c01f00660094a118007002a01d4a11802101ea3c52010c0f50486008425d91671bfd00860238f18802b001c07a8f1a800f3de4033942300060084a1180030c06011c15a85651e163dc47ba849904ee4e8c1468599038a0104013919b1c2639ac00380150b5d0086301804707fa3ddc24c8f0d1f0209dc01093a28067344c59a802b1a262cd464e806719be007c0128d131a5600e4019874107f634a468f84bb196e028c04240338066009201cc01f1a5600945a982b50132090c68983fb0b3209ac2f782d91a624e8c1f5850322ca0a741468feb012607040a08cca8067090c8cb82d8804b007c02c8b35013a00cc02a801f00b202740128033966a00e42ff8053007a1f7422591b502260fec019804b00ca010c033832f261e35ca019c0330089014e01c808c809737d40338d5c808b01ec1974043a736392201eceed00ce373201cc047007217fc04491b506b22f5408983fb007a38b49878de2807b0fec019832f1d1216640b291c88073011c2ff8fab01120d645ea8e8f097a38ca01ac1b122ed00960c1802480474964001401f8046007c0c1802500de010a012c031001e130200fc023003e0094037800f1d85009600780251a0200d46cc92611cba00f47584035801e019c7584031801e3ad2015c00f009500960078ec500de3d02011c01f0046009401587dd085e10ac13d91b5007200d4018802f00a61d0400180370d6a4bb403b40318062011401b8067011501162ff8eda806b00d43a0802f008a000a029d3bb0105011601b8052805f1f74215827b236a08d401c835917aa448c01781b321f900d6018803500ce17fc19740358bfe3b92015c0352846009400f802b0006011414d809080a7019c6dc4045806e019c189402b804600d4012802b01ea508c04d8045010e2f4a022c053010e01143ea87b923b637fa022c243008a1ddc08994351e45021e12c8086813705b40b980c321f500ae0c98035284600aa048c06705a5023607a82d300ce3a9203bc0671ab1014e2388dfe806b00d4012402f885e45bc01780d9036606c40d282e1087613cc5688052806b03d406e402b856a00aa012c023003e009402c8f7700ee00d2041c235056a026401b82dd02a6057404182eb05ca0f0c8918201044602840e3813a80ef1d0413d823506b21ddc7b783fd003317bc3019177060a314c1ef801880b317fc7bd40318fba10ac13d91b5046a0ad404c8bd51fe210846139123036606c40d280b923820b841e8843a804b009401a82b5013217bc3018f7f016a3e02012c0230062009401acec300ce023a012c2b5013200d42278c27004a3c340588e150d6a037a01ac421056a02642f785ff0c063e446248f9301d20a8405b85e28063007c01a402581b605249758402804702fc05782b5013202ec04e401f811a007c0128091089601241428023030600c42a885ff0cbd015603780548047112c81c8113009209648199271007208342ca84a3154601dc7588be900d235ec30291bf23d641c402c814700463b3408b9249043a13f48aa407780de019c7038e5d1b320dc403b834e8123026c012c01f011a030401c844b24e240cc3ee80250122019c04fc0f505a5024601b8aa30006154404f94070bfe3c746fa8ef50d62037a012c44b0092096401c820d0b2a49c481c81130fba40cc01b80ab00ce362c05e8d6b1aae0dc403b8025038a09543c387890ea61d9c048819701dd02ae0018ea11af637b47248cc10aa2009418081c5015602cc8f7401f811a007c2f780c50306031c009c06f0025031e75f8067077d0316765806f1e91026e04680c5011a026a062c1830095026e66e804b00de0d4200fc037011a030422587dd0bde007c04d80670229030604680bf806e0d7205ed3191b150236007808d089e309c15a809909fe011c05e841f0486503420c8555087a0f7c0bb910d07a24ff205ec047013902e60e38885281e4d2a046c00f056a026402380b9011a02ee05a82d88033006411a82b501320b6c11591c0803308d415a8099003245da05cc047015f17bc698408d801e494400782b5032612dc015c0990006003c2f785ff0c0602ec015808d015e02d407a8f88816b090c8b283eb274614048c491c2815f090c8b28c071e56470c9d1408d9f06022607a8f1c8057115430185ef2436003c02384ff017202bc04683a907fa3474654878b00561ed43e0840f09064ba4498808919ad02be023800f016a02ba05dc2fb001e011c68d8d4719fa4fd46a740b9808e33ca05ac28907d61b842808392815f17fc3018d48815b1b0c28184d281573fa480a836a8153486422b8185203a44b431382aa814f3c047058f5303463982052ccb708e234a204fc4a308aa0b7427e80b90f561b842458487030e4d9c04f400586e212742cd82970f9a1d2c3b58004813f)) (q (ReplayFast.packedGroup 5 0x660088005000200346d98037001e0312008c01100da00440378011056a006400780030002003466f802508a6006a012c0051af9006600882b5001e000c01280290076003c000800d003202a40164029800a000481a8c92804b00940088029056a003c0018453000200348f4812d00560b2402d402b99ca085c66c4029804a004415a800f000a360c10b8d76804b0044036802500220ad4037800f000a0004006800317d235ec66e803b004f005c226801f00ae018481c402580220ad4037800f000a000400680031af63374010c453059249c4160401180220004006805c803f40d4000401d800a3664000800d059240cc93880811e85005692f80148023000492f803704ea0044018401b802e407493d805a803300ec00085ab028a003403e802c802b001464e40118002497c00285f50a35002e6d5800580c60012004c001001a003c75f4005800a000481a800b00ce018c002804d000240d40158005000240d466f8001206a00340da827d046a1ddc027400580ce0012003cf09238e3daa002c063000a00040068cdf24be0054002800119be497c2fd8eb4800b0004007925f001a00640028d31000e00441fd8001001e497c695801d1a51001600080190012003c92f80051a660004224800f001a0fac9d185030d86413c54b872707a21bdc31786a308fa02b2002c00108920064007925f001a01c41f585030d86413c8508cb71a62006c2fa80051a7e068c668401b8002003468d85f51a2d0066000800f24be003469880070002003c92f801b009a17dc008801f1a66003c12180010022003428093a31b22459c1858001001e497c23d80a500322b3200fc001001e497c0d58bb680370004007925f001a34c400d85f7002200a4000800f24be007c0d58406803f11bc18b8d3280370004224800f24be00346778b491a360e2c2fb809719663474180831700fe11bc66381a10eae0e3200cc301196d001667b80051985004600085a5001d002e000800d1a61001e00782150003001c00c8b35007e00040038067148d0006003800100c6291a000c0250016001c0088edd17aa0d643ee844b236a044c00c8007003600bc010801f067a37940008e34803f12f40288499064100460038d2e80170094003814518ca3b74697801f006640ec215842f004e002c0088fa8806700640038f1f0052011c712847b0776476c25e80510f763a0424b8755027e00ca013c149008e009a019c30102720254507807306160c4408783251e61009e1868fc8804b001c0078ebc8043001c00fcedd1a5e011c7cf4019800e3df2008d16f2076036c0a491670862187c0dc9209045a06b49474007800e) (q (ReplayFast.packedGroup 4 0x1ac00440058006001400c4007800600040068007006e3d62003c003000a00040068ca724be369a001c01100d6001c0018037001e006a001c01100d6000c00a80108007002c00880072846000a00ac06d0029000e003856500060bb40074011800e004401b800f003a008c00f9259000601bc000844d2072044c0248259006e003c0068017000e49647a58f511ea6017c93792811c15008e0088037001e001c011806f1e7d00760088037001e00040068025003a007c2ab903324e20b2403780a6803f0094008806f029d00760128011006e009c00f806f001e001400e82b2804f00940998010804b0044010c037001e001c00dc003083e000400692c48023001400d81930022236a00dc0050022003c6be4015800a003c6bc4011802a0002003c0050002003400880071ba600dc0078f6b00de3bca003c011000e006c01b806b001e0004006806d1d7d006e0088005000200346e04019800200341cd40078022006400d8007004201bc01b800f007600040068bfb0006009c6744021806e003c000800d0012343c7b1844d0aae40e400b8f091ece01e412b82de800f006c008800700de00dc0078001001a000c0108ce8800f006c01b8019002200040068d0f0aae40cc78480071c2214940ca401b80220014000800d194e497c00780131b4d) (ReplayFast.packedGroup 1 0xc03580210001000e012806f000d000600282b5001e000c000800d002500160018007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32819 : (runProg 6 (evenMask 217) (s32819,get4 s32819 0) p32819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h40 h44 h56 h66 h67 h68 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u56 (R u40 (R u8 Z2021 8) 40) 56)
  have u38 := (R u56 (R u40 (R u8 Z2027 8) 40) 56)
  have u36 := (R u56 (R u40 (R u8 Z2030 8) 40) 56)
  have u48 := (R u56 (R u40 (R u8 Z2031 8) 40) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32819 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z945 27),Z5110,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6366,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 Z2872 56),Z7209,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4200,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,Z5405,Z1140,Z1140⟩,⟨(R (R Z2169 u98 98) u108 108),Z6694,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z3089,(R (R Z7380 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨Z651,Z4428,Z651,Z651⟩,⟨(R u30 Z1324 30),(R Z5780 u36 36),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2471,(R Z6972 u98 98),Z2471,Z2471⟩,⟨(R u56 Z3269 56),(R (R Z7505 u44 44) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z766,(R Z4664 u48 48),Z766,Z766⟩,⟨(R u30 Z1503 30),(R (R Z6141 u44 44) u108 108),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2681,Z7077,Z2681,Z2681⟩,⟨Z3515,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1013 u4 4),Z5136,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6469,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2933 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z498,Z4256,Z498,Z498⟩,⟨Z1183,(R Z5468 u36 36),Z1183,Z1183⟩,⟨(R u37 Z2296 37),Z6896,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3142 121),(R Z7401 u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z678,(R Z4488 u48 48),Z678,Z678⟩,⟨(R u27 Z1377 27),Z5882,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2553,Z7003,Z2553,Z2553⟩,⟨Z3309,(R (R Z7550 u44 44) u108 108),Z3309,Z3309⟩⟩,⟨⟨(R u8 Z794 8),Z4722,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1519 30),(R Z6194 u98 98),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u101 Z2729 101),Z7113,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3579,(R (R Z7821 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4122,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1033,(R Z5177 u48 48),Z1033,Z1033⟩,⟨(R u101 Z1901 101),(R Z6546 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2949 57),Z7290,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4320,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u8 Z1209 8),Z5596,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2354 u38 38),Z6917,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,(R Z7444 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z701,Z4532,Z701,Z701⟩,⟨Z1394,Z6048,Z1394,Z1394⟩,⟨(R Z2592 u98 98),Z7029,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3375,(R Z7646 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R Z829 u72 72),Z5070,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1580 91),Z6248,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2798,(R (R Z7156 u44 44) u108 108),Z2798,Z2798⟩,⟨Z3642,Z7850,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4154,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1099 21),Z5324,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u57 Z2080 57),(R (R Z6640 u44 44) u108 108),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2981 121),(R (R Z7336 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z608 68),Z4372,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R Z1248 u72 72),Z5693,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2401,Z6940,Z2401,Z2401⟩,⟨Z3245,(R (R Z7473 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z733,(R Z4594 u48 48),Z733,Z733⟩,⟨(R u91 Z1426 91),Z6096,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2645,Z7051,Z2645,Z2645⟩,⟨Z3441,Z7675,Z3441,Z3441⟩⟩,⟨⟨Z911,Z5090,Z911,Z911⟩,⟨Z1641,Z6301,Z1641,Z1641⟩,⟨(R Z2853 u120 120),Z7182,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z971 91),Z5115,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6382,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 (R u40 Z2876 40) 56),Z7229,(R u56 (R u40 Z2876 40) 56),(R u56 (R u40 Z2876 40) 56)⟩⟩,⟨⟨Z471,Z4212,Z471,Z471⟩,⟨(R (R Z1146 u85 85) u94 94),Z5432,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2211,Z6709,Z2211,Z2211⟩,⟨(R Z3101 u108 108),Z7384,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z665,(R Z4444 u48 48),Z665,Z665⟩,⟨Z1353,(R Z5821 u48 48),Z1353,Z1353⟩,⟨(R Z2485 u104 104),Z6977,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3277,Z7510,Z3277,Z3277⟩⟩,⟨⟨Z772,(R Z4672 u48 48),Z772,Z772⟩,⟨(R u30 Z1507 30),Z6154,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2688,Z7083,Z2688,Z2688⟩,⟨Z3522,(R Z7758 u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u68 Z1018 68),(R Z5151 u36 36),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6474,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u121 Z2937 121),(R (R Z7277 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z507 u66 66),Z4272,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1195 u85 85),(R Z5492 u48 48),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2311 101),Z6900,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),Z7407,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z682,Z4502,Z682,Z682⟩,⟨(R u91 Z1381 91),Z5946,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2561,(R (R Z7016 u44 44) u108 108),Z2561,Z2561⟩,⟨(R Z3315 u120 120),Z7555,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z807,Z4730,Z807,Z807⟩,⟨(R u30 Z1525 30),Z6218,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u101 Z2740 101),(R Z7128 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3604,(R (R Z7830 u44 44) u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4130,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u21 Z1044 21),Z5182,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1939 101),(R Z6556 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2953 57),(R (R Z7300 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R u8 Z1213 8),Z5605,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2367,Z6923,Z2367,Z2367⟩,⟨(R Z3206 u94 94),(R Z7450 u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z708,Z4546,Z708,Z708⟩,⟨(R u27 Z1398 27),(R Z6064 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2616,Z7033,Z2616,Z2616⟩,⟨Z3384,(R Z7650 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z866 65),Z5076,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z6269,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2802 u120 120),Z7161,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3666⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4164 u48 48),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R Z5356 u48 48),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u121 Z2106 121),(R (R Z6648 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7341,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z628,Z4388,Z628,Z628⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5710 u36 36) u48 48),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2415,Z6944,Z2415,Z2415⟩,⟨Z3252,Z7477,Z3252,Z3252⟩⟩,⟨⟨Z752,Z4612,Z752,Z752⟩,⟨(R u91 Z1430 91),Z6102,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2649,Z7056,Z2649,Z2649⟩,⟨Z3447,Z7682,Z3447,Z3447⟩⟩,⟨⟨Z918,Z5094,Z918,Z918⟩,⟨Z1651,(R Z6312 u98 98),Z1651,Z1651⟩,⟨(R Z2857 u120 120),Z7188,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z985 u67 67),(R Z5120 u48 48),(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6394,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 Z2881 56),Z7236,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z480,(R Z4228 u48 48),Z480,Z480⟩,⟨(R u21 Z1152 21),Z5443,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2220 u108 108),Z6885,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3106 57),Z7389,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z670,Z4460,Z670,Z670⟩,⟨(R Z1358 u94 94),(R Z5841 u48 48),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u121 Z2516 121),(R Z6992 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3293,(R Z7529 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z776,Z4684,Z776,Z776⟩,⟨(R u30 Z1511 30),Z6169,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2698 u120 120),Z7091,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3539,(R Z7764 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z4088,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R u68 Z1025 68),(R Z5158 u48 48),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1892 101),Z6482,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2941 121),Z7282,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,Z4292,Z512,Z512⟩,⟨Z1199,(R Z5514 u48 48),Z1199,Z1199⟩,⟨(R u101 Z2320 101),Z6905,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u30 Z3173 30),(R Z7424 u98 98),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z686,Z4510,Z686,Z686⟩,⟨(R u91 Z1385 91),Z6034,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2571,(R (R Z7020 u44 44) u108 108),Z2571,Z2571⟩,⟨Z3323,Z7561,Z3323,Z3323⟩⟩,⟨⟨Z815,Z5057,Z815,Z815⟩,⟨(R u27 Z1558 27),Z6225,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u56 Z2764 56),(R Z7134 u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3619,Z7837,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z4138,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5192,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1996 101),(R Z6564 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2973 121),Z7305,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4346,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u8 Z1218 8),Z5623,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2374,Z6928,Z2374,Z2374⟩,⟨(R Z3210 u94 94),Z7455,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4555 u36 36),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1402 27),(R (R Z6075 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2626,Z7037,Z2626,Z2626⟩,⟨Z3412,(R (R Z7667 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z894,(R Z5081 u48 48),Z894,Z894⟩,⟨(R u91 Z1597 91),Z6282,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2806,Z7167,Z2806,Z2806⟩,Z3716⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z4178,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u30 Z1109 30),Z5361,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2135,Z6670,Z2135,Z2135⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7357 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4398,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5737 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2429,Z6950,Z2429,Z2429⟩,⟨Z3259,Z7483,Z3259,Z3259⟩⟩,⟨⟨Z757,Z4626,Z757,Z757⟩,⟨(R u30 (R u21 Z1455 21) 30),Z6109,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2656,Z7063,Z2656,Z2656⟩,⟨Z3488,(R Z7735 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z927,Z5100,Z927,Z927⟩,⟨(R Z1655 u94 94),Z6328,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u56 Z2863 56),(R (R Z7195 u44 44) u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,(R Z5128 u36 36),Z1004,Z1004⟩,⟨(R Z1814 u67 67),Z6458,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u57 Z2929 57),(R Z7253 u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z486,Z4244,Z486,Z486⟩,⟨Z1173,(R Z5457 u48 48),Z1173,Z1173⟩,⟨(R u37 Z2278 37),(R Z6891 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3132 121),Z7395,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u30 Z674 30),Z4472,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1367 27),Z5854,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2532 121),(R Z6998 u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3300,(R (R Z7546 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z783,Z4692,Z783,Z783⟩,⟨(R u30 Z1515 30),Z6178,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7108 u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3572,(R (R Z7777 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4104,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u68 Z1029 68),(R Z5165 u48 48),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1896 101),Z6492,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2945 121),Z7286,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4312,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1203,Z5574,Z1203,Z1203⟩,⟨Z2348,Z6911,Z2348,Z2348⟩,⟨Z3186,Z7429,Z3186,Z3186⟩⟩,⟨⟨(R u30 Z690 30),Z4524,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1390 91),Z6040,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2585,Z7024,Z2585,Z2585⟩,⟨Z3337,Z7565,Z3337,Z3337⟩⟩,⟨⟨(R Z824 u72 72),(R Z5063 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1565 27),Z6238,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2778 u38 38),(R (R Z7152 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3635,Z7843,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z4146,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨Z1095,(R Z5295 u48 48),Z1095,Z1095⟩,⟨(R u101 Z2000 101),Z6590,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2977 121),Z7318,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4360,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1228,Z5660,Z1228,Z1228⟩,⟨Z2379,Z6932,Z2379,Z2379⟩,⟨Z3233,(R (R Z7469 u44 44) u108 108),Z3233,Z3233⟩⟩,⟨⟨(R Z723 u94 94),(R Z4578 u36 36),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1422 91),Z6084,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2639,(R (R Z7046 u44 44) u108 108),Z2639,Z2639⟩,⟨Z3433,(R (R Z7671 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z904,Z5086,Z904,Z904⟩,⟨(R u30 Z1621 30),Z6288,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2824,Z7172,Z2824,Z2824⟩,Z3747⟩⟩,⟨⟨⟨Z429,Z4186,Z429,Z429⟩,⟨(R u30 Z1115 30),(R Z5383 u48 48),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6680,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z3073 u44 44),Z7369,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z645,Z4416,Z645,Z645⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5755 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2433,Z6955,Z2433,Z2433⟩,⟨Z3264,Z7487,Z3264,Z3264⟩⟩,⟨⟨Z761,(R Z4650 u48 48),Z761,Z761⟩,⟨(R Z1496 u94 94),Z6121,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u56 Z2665 56),Z7070,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3508,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3508,Z3508⟩⟩,⟨⟨(R Z934 u66 66),Z5106,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1659,Z6341,Z1659,Z1659⟩,⟨(R u56 Z2868 56),Z7200,(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z954 27),Z5112,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6374 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u40 Z2873 40) 56),Z7212,(R u56 (R u40 Z2873 40) 56),(R u56 (R u40 Z2873 40) 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4204,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5409,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2170,Z6696,Z2170,Z2170⟩,⟨Z3096,(R (R Z7381 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z656,(R Z4432 u36 36),Z656,Z656⟩,⟨(R u30 Z1325 30),(R Z5797 u48 48),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2477,Z6973,Z2477,Z2477⟩,⟨Z3271,Z7506,Z3271,Z3271⟩⟩,⟨⟨Z768,(R Z4666 u48 48),Z768,Z768⟩,⟨(R u30 Z1504 30),(R (R Z6142 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2682,Z7078,Z2682,Z2682⟩,⟨Z3517,(R Z7755 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3947 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u4 4),Z5139,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1882 37),Z6470,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2934 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z501,Z4260,Z501,Z501⟩,⟨Z1184,(R Z5470 u36 36),Z1184,Z1184⟩,⟨(R u101 Z2304 101),Z6897,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),Z7402,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4490,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1378 91),Z5890,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2554,Z7005,Z2554,Z2554⟩,⟨(R Z3311 u120 120),(R (R Z7551 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z800 u48 48),Z4724,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨(R u30 Z1520 30),Z6198,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u101 Z2732 101),Z7114,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3598,(R (R Z7822 u44 44) u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4124,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u68 Z1034 68),Z5178,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1902 101),(R Z6548 u98 98),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2950 57),Z7292,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4322,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1210 56),Z5599,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6918,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3198,(R (R (R Z7446 u44 44) u98 98) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z702,Z4536,Z702,Z702⟩,⟨(R u27 Z1395 27),Z6054,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2593 u98 98),Z7030,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3376,(R Z7647 u98 98),Z3376,Z3376⟩⟩,⟨⟨Z830,Z5071,Z830,Z830⟩,⟨(R u91 Z1584 91),(R Z6254 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2799,(R (R Z7157 u44 44) u108 108),Z2799,Z2799⟩,⟨Z3644,Z7851,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z4156,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5329,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u121 Z2093 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),Z7337,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4376,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1249 u120 120),Z5695,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2409,Z6941,Z2409,Z2409⟩,⟨Z3246,Z7474,Z3246,Z3246⟩⟩,⟨⟨Z735,(R Z4596 u48 48),Z735,Z735⟩,⟨(R u91 Z1427 91),Z6098,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2646,Z7052,Z2646,Z2646⟩,⟨Z3443,Z7676,Z3443,Z3443⟩⟩,⟨⟨Z913,Z5091,Z913,Z913⟩,⟨Z1642,Z6303,Z1642,Z1642⟩,⟨(R Z2854 u120 120),Z7184,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z973 91),Z5116,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1737 u38 38),Z6384,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2877 56),(R (R Z7231 u44 44) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z472,(R Z4216 u36 36),Z472,Z472⟩,⟨(R Z1147 u94 94),(R Z5436 u48 48),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2214,Z6710,Z2214,Z2214⟩,⟨(R Z3102 u108 108),Z7385,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z666,Z4446,Z666,Z666⟩,⟨(R Z1354 u94 94),Z5829,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6978,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u56 Z3279 56),(R Z7522 u98 98),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z773,Z4674,Z773,Z773⟩,⟨(R u30 Z1508 30),Z6156,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2689,(R Z7085 u98 98),Z2689,Z2689⟩,⟨Z3524,(R Z7759 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4068,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,(R Z5152 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1889 101),Z6476,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2938 121),Z7278,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4280,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R Z1196 u85 85),(R Z5493 u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2313 101),Z6901,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,Z7408,Z3155,Z3155⟩⟩,⟨⟨(R u30 Z683 30),Z4504,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1382 91),Z6030,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2562,(R (R Z7017 u44 44) u108 108),Z2562,Z2562⟩,⟨(R Z3316 u120 120),Z7556,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z809,Z4732,Z809,Z809⟩,⟨(R u30 Z1526 30),Z6220,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2753,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2753,Z2753⟩,⟨Z3613,Z7833,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4132,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u21 Z1051 21),Z5184,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1940 101),(R Z6558 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2954 57),Z7301,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4332 u36 36),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u8 Z1215 8),Z5606,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2368,(R (R Z6925 u44 44) u108 108),Z2368,Z2368⟩,⟨(R Z3207 u94 94),(R Z7451 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z710,Z4548,Z710,Z710⟩,⟨(R u27 Z1399 27),Z6068,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2618,Z7034,Z2618,Z2618⟩,⟨Z3390,(R (R Z7653 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z872 65),Z5077,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1591 91),Z6270,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2803 u120 120),Z7162,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3668⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z4166,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5357,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u121 Z2109 121),Z6662,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7353 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z634,Z4392,Z634,Z634⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5718 u48 48),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2418,Z6945,Z2418,Z2418⟩,⟨Z3253,Z7478,Z3253,Z3253⟩⟩,⟨⟨Z753,Z4616,Z753,Z753⟩,⟨Z1446,Z6103,Z1446,Z1446⟩,⟨Z2651,(R Z7058 u98 98),Z2651,Z2651⟩,⟨Z3449,Z7683,Z3449,Z3449⟩⟩,⟨⟨Z920,(R Z5095 u48 48),Z920,Z920⟩,⟨Z1652,(R (R Z6322 u44 44) u108 108),Z1652,Z1652⟩,⟨(R u56 Z2860 56),Z7190,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,Z5125,Z989,Z989⟩,⟨Z1797,Z6396,Z1797,Z1797⟩,⟨(R u57 Z2915 57),(R Z7248 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z481,Z4230,Z481,Z481⟩,⟨(R u21 Z1160 21),(R Z5447 u48 48),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2221 u108 108),Z6886,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3112 57),Z7390,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨(R u27 Z1362 27),(R Z5845 u48 48),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u121 Z2523 121),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3294,(R Z7530 u98 98),Z3294,Z3294⟩⟩,⟨⟨Z777,Z4686,Z777,Z777⟩,⟨(R u30 Z1512 30),Z6170,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2699 u120 120),Z7092,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3543,(R Z7765 u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R Z4094 u48 48),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨Z1026,Z5159,Z1026,Z1026⟩,⟨(R u101 Z1893 101),Z6484,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2942 121),Z7283,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4296,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1200 u85 85),(R Z5525 u48 48),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2322 101),(R Z6907 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u30 Z3174 30),Z7425,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u30 Z687 30),Z4512,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1387 91),Z6035,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2574,(R (R Z7021 u44 44) u108 108),Z2574,Z2574⟩,⟨Z3325,Z7562,Z3325,Z3325⟩⟩,⟨⟨Z816,Z5058,Z816,Z816⟩,⟨(R u27 Z1559 27),Z6233,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u56 Z2766 56),(R Z7135 u98 98),(R u56 Z2766 56),(R u56 Z2766 56)⟩,⟨Z3620,Z7839,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z346,Z4140,Z346,Z346⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5251 u48 48),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1997 101),(R Z6568 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2974 121),Z7308,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4348,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u56 Z1219 56),(R Z5636 u48 48),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2376,Z6929,Z2376,Z2376⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4564 u36 36) u48 48),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1403 27),(R (R Z6076 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2627,Z7039,Z2627,Z2627⟩,⟨Z3415,(R (R Z7668 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z896,Z5082,Z896,Z896⟩,⟨(R u91 Z1598 91),Z6284,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2811 56),Z7168,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3742⟩⟩,⟨⟨⟨Z406,Z4180,Z406,Z406⟩,⟨(R u30 Z1110 30),(R Z5366 u48 48),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2140 u44 44),Z6672,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7358 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4400,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5750,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2430,(R (R Z6952 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3260,Z7484,Z3260,Z3260⟩⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨Z1489,Z6110,Z1489,Z1489⟩,⟨(R u56 Z2658 56),Z7064,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3491,(R Z7736 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R Z930 u66 66),Z5101,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R Z1656 u94 94),Z6333,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u56 Z2864 56),Z7196,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1010 u4 4),(R Z5131 u48 48),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R Z1815 u67 67),Z6460,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2930 121),(R Z7255 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z488,Z4248,Z488,Z488⟩,⟨Z1180,Z5462,Z1180,Z1180⟩,⟨(R u37 Z2285 37),Z6892,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),Z7396,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z675,(R Z4476 u36 36),Z675,Z675⟩,⟨(R u27 Z1368 27),Z5860,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2537,(R Z6999 u98 98),Z2537,Z2537⟩,⟨Z3302,(R (R Z7547 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨(R u8 Z785 8),Z4700,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1516 30),Z6180,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7109,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3574,Z7786,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4112,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1030,(R Z5172 u48 48),Z1030,Z1030⟩,⟨(R u101 Z1897 101),(R Z6534 u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2946,Z7287,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z541 91),Z4314,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1204 8),Z5587,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6913,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3187,Z7430,Z3187,Z3187⟩⟩,⟨⟨(R u30 Z691 30),(R Z4526 u48 48),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1391 91),Z6042,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2588 u98 98),Z7025,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3339,Z7566,Z3339,Z3339⟩⟩,⟨⟨(R Z825 u72 72),Z5064,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1566 27),Z6240,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2788,(R (R Z7153 u44 44) u108 108),Z2788,Z2788⟩,⟨Z3637,Z7847,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4148,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1096 21),(R Z5296 u48 48),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2009 u104 104),(R (R Z6629 u44 44) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2978 121),Z7319,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z602 68),Z4362,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1229,Z5661,Z1229,Z1229⟩,⟨Z2380,Z6934,Z2380,Z2380⟩,⟨Z3234,(R (R Z7470 u44 44) u108 108),Z3234,Z3234⟩⟩,⟨⟨Z724,(R Z4580 u36 36),Z724,Z724⟩,⟨(R u91 Z1423 91),Z6086,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2641,Z7047,Z2641,Z2641⟩,⟨Z3434,(R (R Z7672 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z906,Z5087,Z906,Z906⟩,⟨(R u30 Z1622 30),Z6290,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2847,Z7176,Z2847,Z2847⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4188,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1133,(R Z5397 u48 48),Z1133,Z1133⟩,⟨(R (R Z2165 u98 98) u108 108),Z6690,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3074,(R (R Z7377 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z647,Z4420,Z647,Z647⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5759 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2434,Z6956,Z2434,Z2434⟩,⟨Z3265,Z7488,Z3265,Z3265⟩⟩,⟨⟨Z763,(R Z4652 u48 48),Z763,Z763⟩,⟨(R (R Z1498 u85 85) u94 94),Z6122,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2675,(R Z7072 u98 98),Z2675,Z2675⟩,⟨Z3509,(R (R (R Z7750 u44 44) u98 98) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R Z935 u66 66),Z5107,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6344,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 (R u40 Z2869 40) 56),Z7203,(R u56 (R u40 Z2869 40) 56),(R u56 (R u40 Z2869 40) 56)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z964 91),Z5113,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6378,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2874 56),Z7214,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z455,Z4206,Z455,Z455⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5424 u48 48),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2193 u44 44),Z6706,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3099 u108 108),(R (R Z7382 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z657,Z4436,Z657,Z657⟩,⟨Z1331,(R Z5799 u48 48),Z1331,Z1331⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6975 u44 44) u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u56 Z3273 56),Z7507,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z770,(R Z4668 u48 48),Z770,Z770⟩,⟨(R u30 Z1505 30),(R (R Z6144 u44 44) u108 108),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2683,Z7080,Z2683,Z2683⟩,⟨Z3519,(R Z7756 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1015 u4 4),(R Z5141 u48 48),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1883 37),Z6472,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2935 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z504,Z4264,Z504,Z504⟩,⟨Z1193,Z5479,Z1193,Z1193⟩,⟨(R u101 Z2307 101),Z6898,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),(R (R Z7404 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z680,Z4492,Z680,Z680⟩,⟨(R u91 Z1379 91),Z5894,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2557,Z7007,Z2557,Z2557⟩,⟨(R Z3312 u120 120),Z7552,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z804,Z4726,Z804,Z804⟩,⟨(R u30 Z1521 30),(R (R Z6206 u44 44) u108 108),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u101 Z2734 101),Z7115,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3601,(R (R Z7824 u44 44) u108 108),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4126,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u68 Z1035 68),Z5180,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1903 101),(R Z6550 u98 98),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2951 57),Z7295,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4324,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5601 u48 48),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2358,Z6920,Z2358,Z2358⟩,⟨Z3201,(R Z7447 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z704,Z4542,Z704,Z704⟩,⟨(R u27 Z1396 27),Z6056,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2594,Z7031,Z2594,Z2594⟩,⟨Z3378,(R Z7648 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5073,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1585 91),Z6258,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2800 u120 120),Z7158,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3645,Z7852,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4160,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u21 Z1101 21),(R Z5333 u48 48),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u121 Z2096 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2998,Z7338,Z2998,Z2998⟩⟩,⟨⟨Z618,Z4380,Z618,Z618⟩,⟨(R (R Z1250 u72 72) u120 120),Z5699,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2412,Z6942,Z2412,Z2412⟩,⟨Z3247,Z7475,Z3247,Z3247⟩⟩,⟨⟨Z739,Z4600,Z739,Z739⟩,⟨(R u91 Z1428 91),Z6100,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2647,Z7053,Z2647,Z2647⟩,⟨Z3445,Z7678,Z3445,Z3445⟩⟩,⟨⟨Z914,(R Z5092 u36 36),Z914,Z914⟩,⟨Z1649,Z6304,Z1649,Z1649⟩,⟨(R Z2855 u120 120),Z7185,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z977 91),(R Z5117 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,⟨(R u56 (R u40 Z2878 40) 56),Z7232,(R u56 (R u40 Z2878 40) 56),(R u56 (R u40 Z2878 40) 56)⟩⟩,⟨⟨Z475,Z4220,Z475,Z475⟩,⟨Z1148,Z5437,Z1148,Z1148⟩,⟨(R Z2217 u108 108),Z6712,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3103 u108 108),Z7386,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z668,Z4448,Z668,Z668⟩,⟨(R Z1355 u94 94),(R Z5838 u48 48),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6979,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u56 Z3282 56),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨(R u30 Z1509 30),Z6158,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2693,(R (R Z7088 u44 44) u108 108),Z2693,Z2693⟩,⟨Z3525,(R Z7762 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4072,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u68 Z1021 68),(R Z5154 u36 36),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1890 101),Z6478,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2939 121),Z7279,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4288 u48 48),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1197 u85 85),Z5496,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2316 101),Z6902,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,Z7409,Z3158,Z3158⟩⟩,⟨⟨Z684,Z4506,Z684,Z684⟩,⟨(R u91 Z1383 91),Z6032,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2563,(R (R Z7018 u44 44) u108 108),Z2563,Z2563⟩,⟨Z3317,Z7558,Z3317,Z3317⟩⟩,⟨⟨Z810,(R Z4914 u48 48),Z810,Z810⟩,⟨Z1553,Z6222,Z1553,Z1553⟩,⟨(R u56 Z2754 56),(R Z7131 u98 98),(R u56 Z2754 56),(R u56 Z2754 56)⟩,⟨Z3614,Z7835,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z300,Z4134,Z300,Z300⟩,⟨(R u21 Z1055 21),Z5190,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1941 101),(R Z6560 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2955 57),Z7303,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4336,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u56 Z1216 56),(R Z5618 u48 48),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2369,Z6926,Z2369,Z2369⟩,⟨(R Z3208 u94 94),(R Z7452 u98 98),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z712,Z4550,Z712,Z712⟩,⟨(R u27 Z1400 27),(R (R Z6073 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2621,Z7035,Z2621,Z2621⟩,⟨Z3394,Z7654,Z3394,Z3394⟩⟩,⟨⟨(R Z878 u85 85),(R Z5078 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1592 91),Z6278,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2804,Z7163,Z2804,Z2804⟩,Z3670⟩⟩,⟨⟨⟨(R u40 (R u8 Z369 8) 40),Z4168,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u21 Z1105 21),Z5358,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2112,Z6664,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z637,(R Z4394 u48 48),Z637,Z637⟩,⟨Z1254,(R Z5735 u48 48),Z1254,Z1254⟩,⟨Z2421,Z6947,Z2421,Z2421⟩,⟨Z3257,Z7479,Z3257,Z3257⟩⟩,⟨⟨Z754,Z4620,Z754,Z754⟩,⟨Z1447,Z6104,Z1447,Z1447⟩,⟨(R u56 Z2652 56),(R (R Z7061 u44 44) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3469,Z7685,Z3469,Z3469⟩⟩,⟨⟨Z922,Z5096,Z922,Z922⟩,⟨(R Z1653 u94 94),(R (R Z6324 u44 44) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u56 Z2861 56),(R Z7192 u98 98),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z993,Z5126,Z993,Z993⟩,⟨Z1799,(R Z6454 u98 98),Z1799,Z1799⟩,⟨(R u57 Z2918 57),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z484,Z4232,Z484,Z484⟩,⟨(R u21 Z1162 21),Z5448,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2222,Z6887,Z2222,Z2222⟩,⟨(R u57 Z3116 57),Z7392,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z672,Z4468,Z672,Z672⟩,⟨(R u27 Z1364 27),(R Z5850 u48 48),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2525 121),(R Z6995 u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3296,(R (R Z7532 u44 44) u108 108),Z3296,Z3296⟩⟩,⟨⟨(R u8 Z779 8),Z4688,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1513 30),Z6173,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2700,Z7093,Z2700,Z2700⟩,⟨Z3564,(R Z7766 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),(R Z4096 u48 48),(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u68 Z1027 68),Z5162,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1894 101),Z6488,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2943 121),Z7284,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4304,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,(R Z5535 u48 48),Z1201,Z1201⟩,⟨Z2325,Z6908,Z2325,Z2325⟩,⟨(R u30 Z3178 30),(R (R Z7427 u44 44) u108 108),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4516 u36 36),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1388 91),Z6036,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2578,Z7022,Z2578,Z2578⟩,⟨Z3326,Z7563,Z3326,Z3326⟩⟩,⟨⟨Z819,Z5059,Z819,Z819⟩,⟨(R u27 Z1560 27),Z6234,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u56 Z2768 56),(R Z7136 u98 98),(R u56 Z2768 56),(R u56 Z2768 56)⟩,⟨Z3632,Z7840,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),Z4142,(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5272 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1998 101),(R (R Z6574 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2975 121),(R (R Z7313 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z592,Z4352,Z592,Z592⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5656 u48 48),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2377,Z6930,Z2377,Z2377⟩,⟨Z3219,Z7459,Z3219,Z3219⟩⟩,⟨⟨(R Z721 u94 94),(R Z4568 u36 36),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1404 27),Z6080,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2630,Z7041,Z2630,Z2630⟩,⟨Z3417,(R (R Z7669 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z898,Z5083,Z898,Z898⟩,⟨Z1606,Z6285,Z1606,Z1606⟩,⟨(R u56 Z2813 56),Z7170,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4182,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u30 Z1112 30),(R Z5376 u36 36),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2150,Z6674,Z2150,Z2150⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7360 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4404,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5751,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2431,Z6953,Z2431,Z2431⟩,⟨Z3262,Z7485,Z3262,Z3262⟩⟩,⟨⟨Z759,Z4640,Z759,Z759⟩,⟨(R (R Z1494 u85 85) u94 94),Z6113,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u56 Z2660 56),Z7067,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3495,(R Z7740 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R Z932 u66 66),Z5103,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1657,Z6338,Z1657,Z1657⟩,⟨(R u56 (R u40 Z2865 40) 56),Z7198,(R u56 (R u40 Z2865 40) 56),(R u56 (R u40 Z2865 40) 56)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3883,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1011,Z5132,Z1011,Z1011⟩,⟨(R Z1817 u67 67),(R (R Z6466 u44 44) u108 108),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u121 Z2931 121),(R Z7256 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z491,Z4250,Z491,Z491⟩,⟨Z1181,(R Z5464 u36 36),Z1181,Z1181⟩,⟨(R u37 Z2291 37),(R (R Z6894 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),Z7397,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z676,Z4480,Z676,Z676⟩,⟨(R u27 Z1371 27),Z5866,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2541,(R Z7000 u98 98),Z2541,Z2541⟩,⟨Z3303,(R (R Z7548 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u8 Z788 8),Z4704,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1517 30),Z6185,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7111 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3575,(R (R Z7819 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4116,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u68 Z1031 68),(R Z5175 u48 48),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1898 101),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2947 57),Z7288,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4316,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u8 Z1207 8),Z5589,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6915,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3192,Z7431,Z3192,Z3192⟩⟩,⟨⟨Z698,(R Z4528 u48 48),Z698,Z698⟩,⟨(R u91 Z1392 91),Z6044,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2590 u98 98),Z7026,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3341,(R Z7643 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R Z827 u72 72),(R Z5066 u48 48),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1571 27),Z6245,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2796,(R (R Z7154 u44 44) u108 108),Z2796,Z2796⟩,⟨Z3639,Z7848,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z4150 u36 36),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u30 (R u21 Z1097 21) 30),(R Z5297 u48 48),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨Z2064,(R (R Z6630 u44 44) u108 108),Z2064,Z2064⟩,⟨(R u121 Z2979 121),(R Z7333 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z603,Z4364,Z603,Z603⟩,⟨Z1232,(R Z5673 u48 48),Z1232,Z1232⟩,⟨Z2381,(R Z6936 u98 98),Z2381,Z2381⟩,⟨Z3236,(R (R Z7471 u44 44) u108 108),Z3236,Z3236⟩⟩,⟨⟨Z726,(R Z4584 u36 36),Z726,Z726⟩,⟨(R u91 Z1424 91),Z6088,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2642,Z7049,Z2642,Z2642⟩,⟨Z3436,Z7673,Z3436,Z3436⟩⟩,⟨⟨Z908,Z5088,Z908,Z908⟩,⟨Z1631,Z6294,Z1631,Z1631⟩,⟨Z2850,(R Z7178 u98 98),Z2850,Z2850⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4194,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1134,(R Z5401 u48 48),Z1134,Z1134⟩,⟨(R (R Z2167 u98 98) u108 108),Z6692,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7378 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z648,Z4424,Z648,Z648⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5774 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2464,Z6957,Z2464,Z2464⟩,⟨(R u56 Z3266 56),(R Z7502 u98 98),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z764,(R Z4656 u48 48),Z764,Z764⟩,⟨(R u30 Z1501 30),Z6124,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2676,(R (R Z7075 u44 44) u108 108),Z2676,Z2676⟩,⟨Z3510,(R (R (R Z7751 u44 44) u98 98) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z936,(R Z5108 u48 48),Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6354,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2870 56),(R Z7205 u98 98),(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z967 91),Z5114,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6380,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 (R u40 Z2875 40) 56),(R Z7228 u98 98),(R u56 (R u40 Z2875 40) 56),(R u56 (R u40 Z2875 40) 56)⟩⟩,⟨⟨Z459,Z4208,Z459,Z459⟩,⟨(R (R Z1145 u85 85) u94 94),Z5431,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2207,Z6708,Z2207,Z2207⟩,⟨Z3100,Z7383,Z3100,Z3100⟩⟩,⟨⟨Z660,Z4440,Z660,Z660⟩,⟨Z1347,(R Z5800 u48 48),Z1347,Z1347⟩,⟨(R (R Z2483 u104 104) u108 108),Z6976,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R u56 Z3275 56),Z7509,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z771,(R Z4670 u48 48),Z771,Z771⟩,⟨(R u30 Z1506 30),Z6145,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2687,Z7081,Z2687,Z2687⟩,⟨Z3521,(R Z7757 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1016,Z5146,Z1016,Z1016⟩,⟨(R u37 Z1885 37),Z6473,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2936 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z506 u66 66),Z4268,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1194,(R Z5491 u48 48),Z1194,Z1194⟩,⟨(R u101 Z2310 101),Z6899,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),Z7405,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4496,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1380 91),Z5934,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2560,Z7008,Z2560,Z2560⟩,⟨(R Z3314 u120 120),Z7554,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z806,Z4728,Z806,Z806⟩,⟨(R u30 Z1524 30),Z6210,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u101 Z2738 101),Z7116,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3603,(R (R Z7827 u44 44) u108 108),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4128,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1037,Z5181,Z1037,Z1037⟩,⟨(R u101 Z1904 101),(R Z6554 u98 98),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2952 57),(R Z7297 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4326,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1212,Z5602,Z1212,Z1212⟩,⟨Z2365,(R Z6922 u98 98),Z2365,Z2365⟩,⟨Z3205,(R Z7449 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z706,Z4544,Z706,Z706⟩,⟨(R u27 Z1397 27),(R Z6062 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2600,Z7032,Z2600,Z2600⟩,⟨Z3380,(R Z7649 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z859 65),Z5074,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2801 u120 120),Z7159,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3661⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),(R Z4162 u48 48),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u21 Z1102 21),Z5334,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u121 Z2102 121),(R (R Z6646 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7339,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,(R Z4384 u36 36),Z621,Z621⟩,⟨(R (R Z1251 u72 72) u120 120),Z5700,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2414,Z6943,Z2414,Z2414⟩,⟨Z3251,Z7476,Z3251,Z3251⟩⟩,⟨⟨Z751,Z4604,Z751,Z751⟩,⟨(R u91 Z1429 91),Z6101,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u56 Z2648 56),Z7054,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3446,Z7680,Z3446,Z3446⟩⟩,⟨⟨Z916,Z5093,Z916,Z916⟩,⟨Z1650,(R Z6310 u98 98),Z1650,Z1650⟩,⟨(R Z2856 u120 120),Z7186,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3864,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z980 91),Z5118,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6392,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u56 (R u40 Z2879 40) 56),Z7234,(R u56 (R u40 Z2879 40) 56),(R u56 (R u40 Z2879 40) 56)⟩⟩,⟨⟨Z478,(R Z4226 u48 48),Z478,Z478⟩,⟨(R u21 Z1151 21),Z5441,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2219 u108 108),Z6884,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3105,Z7388,Z3105,Z3105⟩⟩,⟨⟨Z669,Z4452,Z669,Z669⟩,⟨(R Z1356 u94 94),(R Z5840 u48 48),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u57 Z2490 57),Z6980,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3291,(R Z7528 u98 98),Z3291,Z3291⟩⟩,⟨⟨Z775,Z4682,Z775,Z775⟩,⟨(R u30 Z1510 30),Z6168,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2695 u120 120),Z7089,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3536,(R Z7763 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z4080,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨Z1022,(R Z5155 u36 36),Z1022,Z1022⟩,⟨(R u101 Z1891 101),Z6480,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2940 121),Z7281,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z511 u66 66),Z4290,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1198 u85 85),Z5500,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2317 101),Z6903,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,Z7410,Z3172,Z3172⟩⟩,⟨⟨(R u30 Z685 30),Z4508,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1384 91),Z6033,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2568,(R (R Z7019 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3321,Z7559,Z3321,Z3321⟩⟩,⟨⟨Z813,Z4988,Z813,Z813⟩,⟨(R u27 Z1554 27),Z6224,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2755 56),(R Z7133 u98 98),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3616,Z7836,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4136,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5191,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1995 101),(R Z6561 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2956 57),Z7304,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4344 u48 48),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5619,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2371,Z6927,Z2371,Z2371⟩,⟨(R Z3209 u94 94),(R (R Z7454 u44 44) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z715,Z4552,Z715,Z715⟩,⟨(R u27 Z1401 27),(R (R Z6074 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2623,Z7036,Z2623,Z2623⟩,⟨Z3403,Z7655,Z3403,Z3403⟩⟩,⟨⟨Z883,Z5079,Z883,Z883⟩,⟨(R u91 Z1596 91),Z6280,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2805 u120 120),Z7165,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u40 (R u8 Z373 8) 40),Z4172,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u30 Z1106 30),Z5360,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2117,Z6665,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7356 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4396 u48 48),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5736 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2424,(R Z6949 u98 98),Z2424,Z2424⟩,⟨Z3258,Z7481,Z3258,Z3258⟩⟩,⟨⟨Z755,(R Z4624 u48 48),Z755,Z755⟩,⟨(R u30 (R u21 Z1449 21) 30),Z6105,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨(R u56 Z2654 56),Z7062,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3472,(R (R (R Z7734 u44 44) u98 98) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z924,Z5099,Z924,Z924⟩,⟨(R Z1654 u94 94),Z6325,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 (R u40 Z2862 40) 56),Z7193,(R u56 (R u40 Z2862 40) 56),(R u56 (R u40 Z2862 40) 56)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z5127,Z1002,Z1002⟩,⟨(R Z1813 u67 67),(R Z6456 u98 98),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u57 Z2923 57),(R Z7251 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z485,Z4236,Z485,Z485⟩,⟨(R u21 Z1164 21),Z5452,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2276,Z6889,Z2276,Z2276⟩,⟨(R u57 Z3118 57),Z7394,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z673,Z4470,Z673,Z673⟩,⟨(R u27 Z1365 27),(R Z5851 u48 48),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2529 121),(R Z6997 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3297,Z7537,Z3297,Z3297⟩⟩,⟨⟨(R u8 Z782 8),Z4690,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1514 30),Z6174,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u37 Z2703 37),Z7094,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3568,(R Z7767 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4098,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1028,Z5163,Z1028,Z1028⟩,⟨(R u101 Z1895 101),Z6490,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2944 121),Z7285,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z528 27),Z4308,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1202,(R Z5570 u48 48),Z1202,Z1202⟩,⟨Z2329,(R (R Z6910 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3179,Z7428,Z3179,Z3179⟩⟩,⟨⟨Z689,Z4520,Z689,Z689⟩,⟨(R u91 Z1389 91),Z6038,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2580,Z7023,Z2580,Z2580⟩,⟨Z3327,Z7564,Z3327,Z3327⟩⟩,⟨⟨Z822,Z5061,Z822,Z822⟩,⟨(R u27 Z1564 27),Z6236,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2771,(R (R Z7138 u44 44) u108 108),Z2771,Z2771⟩,⟨Z3633,Z7842,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u72 72),Z4144,(R (R Z348 u67 67) u72 72),(R (R Z348 u67 67) u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5278 u48 48),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1999 101),Z6578,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2976 121),Z7317,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z593 68),Z4358,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5657,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2378,Z6931,Z2378,Z2378⟩,⟨Z3232,(R (R Z7468 u44 44) u108 108),Z3232,Z3232⟩⟩,⟨⟨(R Z722 u94 94),(R Z4572 u36 36),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1421 91),Z6082,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2632,(R Z7043 u98 98),Z2632,Z2632⟩,⟨Z3418,(R (R Z7670 u44 44) u108 108),Z3418,Z3418⟩⟩,⟨⟨Z901,Z5085,Z901,Z901⟩,⟨(R u30 Z1620 30),Z6286,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u56 Z2815 56),Z7171,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4184,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1113 30),(R Z5379 u36 36),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2162,Z6676,Z2162,Z2162⟩,⟨Z3052,(R Z7361 u98 98),Z3052,Z3052⟩⟩,⟨⟨(R Z644 u5 5),Z4412,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5752,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2432,Z6954,Z2432,Z2432⟩,⟨Z3263,Z7486,Z3263,Z3263⟩⟩,⟨⟨Z760,Z4644,Z760,Z760⟩,⟨(R (R Z1495 u85 85) u94 94),Z6114,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2662,Z7068,Z2662,Z2662⟩,⟨Z3496,(R (R (R Z7748 u44 44) u98 98) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z933 u66 66),(R Z5105 u36 36),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1658 u94 94),Z6340,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u56 (R u40 Z2867 40) 56),Z7199,(R u56 (R u40 Z2867 40) 56),(R u56 (R u40 Z2867 40) 56)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1012 u4 4),Z5135,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u68 Z1854 68),(R (R Z6468 u44 44) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2932 121),Z7264,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z497,Z4252,Z497,Z497⟩,⟨Z1182,(R Z5467 u36 36),Z1182,Z1182⟩,⟨(R u37 Z2294 37),Z6895,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),Z7399,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4486 u48 48),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1374 27),Z5872,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2551,(R (R Z7002 u44 44) u108 108),Z2551,Z2551⟩,⟨Z3306,(R (R Z7549 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u8 Z791 8),Z4708,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1518 30),Z6186,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7112,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3577,(R (R Z7820 u44 44) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z247,Z4120,Z247,Z247⟩,⟨(R u68 Z1032 68),(R Z5176 u48 48),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1899 101),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2948 57),Z7289,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4318,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1208 56),(R Z5591 u48 48),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6916,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3195,Z7432,Z3195,Z3195⟩⟩,⟨⟨Z699,Z4530,Z699,Z699⟩,⟨(R u91 Z1393 91),Z6046,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2591 u98 98),Z7027,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3372,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z828 u72 72),Z5067,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1572 27),Z6246,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2797,(R (R Z7155 u44 44) u108 108),Z2797,Z2797⟩,⟨Z3641,Z7849,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z4152 u36 36),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1098 21),Z5322,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u57 Z2067 57),(R (R Z6634 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2980 121),Z7334,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z605 68),Z4368,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1238,(R Z5691 u48 48),Z1238,Z1238⟩,⟨Z2382,(R (R Z6939 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3239,(R (R Z7472 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨Z728,(R Z4588 u36 36),Z728,Z728⟩,⟨(R u91 Z1425 91),Z6094,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2644,Z7050,Z2644,Z2644⟩,⟨Z3437,Z7674,Z3437,Z3437⟩⟩,⟨⟨Z910,Z5089,Z910,Z910⟩,⟨Z1640,Z6296,Z1640,Z1640⟩,⟨Z2852,(R (R Z7181 u44 44) u108 108),Z2852,Z2852⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1137,Z5403,Z1137,Z1137⟩,⟨(R Z2168 u98 98),Z6693,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z3076 u44 44),(R (R Z7379 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z650,Z4426,Z650,Z650⟩,⟨Z1307,(R Z5776 u36 36),Z1307,Z1307⟩,⟨Z2465,Z6958,Z2465,Z2465⟩,⟨Z3268,Z7503,Z3268,Z3268⟩⟩,⟨⟨Z765,(R Z4662 u48 48),Z765,Z765⟩,⟨(R u30 Z1502 30),(R Z6130 u98 98),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2677,Z7076,Z2677,Z2677⟩,⟨Z3512,(R (R (R Z7752 u44 44) u98 98) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u27 Z941 27),Z5109,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6362 u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 (R u40 Z2871 40) 56),(R (R Z7208 u44 44) u108 108),(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32819 ok32819)
