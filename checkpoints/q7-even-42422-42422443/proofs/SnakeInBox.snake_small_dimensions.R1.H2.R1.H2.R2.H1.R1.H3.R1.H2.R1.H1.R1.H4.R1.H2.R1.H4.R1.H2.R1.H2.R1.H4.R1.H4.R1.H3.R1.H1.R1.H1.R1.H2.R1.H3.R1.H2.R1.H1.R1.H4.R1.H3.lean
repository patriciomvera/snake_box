import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s42945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 7231916400593078714404) (lf 57349)) (node (lf 8486285992611741450374) (lf 136355549110392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559281) (lf 9297996777246626889772) (lf 17248559281) (lf 17248559281)) (node (lf 8120999977) (lf 1112518862949941308) (lf 8120999977) (lf 8120999977))) (node (node (lf 92919001325701) (lf 3293521) (lf 8707746011679214305340) (lf 92919001325701)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906513101) (lf 9298167925027583557696) (lf 15906513101) (lf 15906513101)) (node (lf 9372026984762366017742) (lf 103363220307976) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 14362435670) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 16913399932) (lf 1564823) (lf 1564823)) (node (lf 14430150857) (lf 1112503466297262088) (lf 14430150857) (lf 14430150857)) (node (lf 2089207) (lf 120955675049996) (lf 2089207) (lf 2089207))) (node (node (lf 12953313433) (lf 954858787842981934) (lf 12953313433) (lf 12953313433)) (node (lf 95509714830349899516968988) (lf 9371720695450234617886) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8523571231) (lf 1112492472388780058) (lf 8523571231) (lf 8523571231)) (node (lf 140204578824383) (lf 7674728318260832927758) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1138823) (lf 3195173) (lf 8781587017975575740452) (lf 1138823)) (node (lf 828759099802173604) (lf 95667980976156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026937276696404100) (lf 9298167914032467279916) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040943843) (lf 1112519963803762768) (lf 16040943843) (lf 16040943843))) (node (node (lf 1206988890263601156) (lf 3424615) (lf 8707854109065387671632) (lf 1206988890263601156)) (node (lf 1369129474381414440) (lf 105565599039546) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040730831) (lf 1080990367828721736) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731837136) (lf 7674728314962298044424) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 87421711769747) (lf 963853892469833752) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 7379454319987958022172) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 12013633548) (lf 15101141145) (lf 15101141145)) (node (lf 16980598971) (lf 8117450174931155845132) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235080355) (lf 954865384912748602) (lf 15235080355) (lf 15235080355)) (node (lf 139100905971869) (lf 7379481348182792060968) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474257) (lf 792723702357032996) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926620958785) (lf 7231862351899992031258) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 565253) (lf 3473719) (lf 120958896275516) (lf 565253)) (node (lf 11068532865974057410596) (lf 117658348077086) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 44535120437257) (lf 8486403089496225153070) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639781) (lf 8117197971152999383048) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 113811198828687) (lf 3424627) (lf 113811198828687) (lf 113811198828687)) (node (lf 434227) (lf 139650862661696) (lf 434227) (lf 434227)) (node (lf 1080978823360118984) (lf 1080990369707769956) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023651) (lf 78074720927756) (lf 2023651) (lf 2023651))) (node (node (lf 4093878299) (lf 1026906486276390940) (lf 4093878299) (lf 4093878299)) (node (lf 138001528627387) (lf 7379508363183486566428) (lf 138001528627387) (lf 138001528627387)) (node (lf 14832853147) (lf 1153057303689166860) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419772) (lf 6936669404126758780942) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99517145063587) (lf 963880280748900424) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 8486403086197690269736) (lf 4228243487) (lf 4228243487)) (node (lf 6778806309) (lf 13154803780) (lf 6778806309) (lf 6778806309)) (node (lf 9482770506747171700960) (lf 7674638252865355120666) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 130857722298476) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 126455112319016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745539) (lf 1080987067951611956) (lf 745539) (lf 745539)) (node (lf 9298226494919463764140) (lf 6493947543058389352456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704687641) (lf 3277185) (lf 5704687641) (lf 5704687641)) (node (lf 1098981675520925874) (lf 136353804124246) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241820741) (lf 135804450734131) (lf 6241820741) (lf 6241820741)) (node (lf 16980582645) (lf 8707556834106585333772) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345229) (lf 954855489308098600) (lf 14832345229) (lf 14832345229)) (node (lf 33539064438813) (lf 9150485866255372320796) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 936826793187762190) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224522429) (lf 103363622961166) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412490009117514285188) (lf 131955757768790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 9150620980841263448104) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1099004218327990436) (lf 17180917811) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178761) (lf 9445669799132769419290) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3375385) (lf 8781442902787499622436) (lf 90119)) (node (lf 3288670245) (lf 1135043454868357240) (lf 3288670245) (lf 3288670245)) (node (lf 811075) (lf 9150449846254446313516) (lf 811075) (lf 811075)) (node (lf 1621361843396968488) (lf 1112503470323793988) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 900812293645844612) (lf 3178845) (lf 8781641074365243818044) (lf 900812293645844612)) (node (lf 1071953480082833550) (lf 136351119769646) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758931085) (lf 1135039060378615872) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762097385646) (lf 129751499767816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825410057) (lf 1966091) (lf 3825410057) (lf 3825410057)) (node (lf 2023575) (lf 139654889193596) (lf 2023575) (lf 2023575)) (node (lf 16711950551) (lf 1062947927477813256) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 6936768482219049484300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15100780697) (lf 837768496066019380) (lf 15100780697) (lf 15100780697)) (node (lf 103916399665309) (lf 6862963506918730334248) (lf 103916399665309) (lf 103916399665309)) (node (lf 12913288357932333383710) (lf 990876586591281178) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 1153061708850118846) (lf 9445615749340171108366) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1335435) (lf 3375405) (lf 9445723847825856102436) (lf 1335435)) (node (lf 828759099802157192) (lf 109961632350236) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15503909065) (lf 9150611975841031946284) (lf 15503909065) (lf 15503909065)) (node (lf 68726792478821) (lf 1071977669606621276) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 774704907278172292) (lf 3195245) (lf 9445804936808404729936) (lf 774704907278172292)) (node (lf 132504104607919) (lf 16107651130) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714383) (lf 1144046260170244168) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011731607728) (lf 8117504215927661133832) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120407060603027) (lf 131951597019160) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526441) (lf 1080956280014962716) (lf 12953526441) (lf 12953526441)) (node (lf 1008923978503880856) (lf 882803942651101196) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846250171) (lf 8117504218126684389388) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528357404707) (lf 1144016569262653498) (lf 55528357404707) (lf 55528357404707)) (node (lf 9298023808194401697948) (lf 1080959579355201576) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843409) (lf 936847139790258212) (lf 1843409) (lf 1843409)) (node (lf 141304359002337) (lf 8781388854094412939290) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 114362363281476) (lf 13221568645)) (node (lf 103915728511117) (lf 138549069316126) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 1080987067548958766) (lf 14027399365) (lf 14027399365)) (node (lf 132507057823917) (lf 5682236760618164142088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837191354310794) (lf 3408249) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1482931) (lf 125357748158536) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 1144046262049292388) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7674485122781442850828) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569883) (lf 1134992877333479452) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 7084387479601361141788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1810525) (lf 806234502782550030) (lf 1810525) (lf 1810525)) (node (lf 114852675792886373586534460) (lf 8707556835206096961550) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125906229436579) (lf 1135017066589290568) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114341567) (lf 1080980470076440616) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 13960110160) (lf 6778560549) (lf 6778560549)) (node (lf 9482770504547611443392) (lf 7231970438291049119770) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 8117414165925346115632) (lf 11208351879)) (node (lf 34637904994319) (lf 139649252048936) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794253) (lf 1144046258828066868) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 8117261021547782684680) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981059645553131524) (lf 10470121500) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 516153) (lf 126458870415456) (lf 516153) (lf 516153)) (node (lf 121510330785989) (lf 1112467182413004808) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549861) (lf 6493992581253686394892) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 131952670761000) (lf 1302559) (lf 1302559)) (node (lf 35738221977629) (lf 1080989265364287516) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 1153019920428040206) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104127525053) (lf 129751902421006) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 1035951068926492768) (lf 1368103) (lf 1368103)) (node (lf 12953575613) (lf 9298275998224501112872) (lf 12953575613) (lf 12953575613)) (node (lf 13208400242012121219110) (lf 1112496871911751728) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178765) (lf 8781713113267584204826) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 8781496945983028166692) (lf 286739)) (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953868501719538221060) (lf 8486403088396713525292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 1071964475467087940) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 3293533) (lf 8781587035567761784900) (lf 106507)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9372081002112122585152) (lf 1695823) (lf 1695823)) (node (lf 132507192107185) (lf 7674638242969750470664) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416393353) (lf 16912572540) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 1144046256949018648) (lf 3825639465) (lf 3825639465)) (node (lf 16711868569) (lf 1153019920025387016) (lf 16711868569) (lf 16711868569)) (node (lf 1153058410315284664) (lf 8707655913298387664908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123155906789528) (lf 1008905281906409524) (lf 123155906789528) (lf 123155906789528)) (node (lf 106115557138605) (lf 8412490009113151242280) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321745) (lf 1062947928685772826) (lf 6510321745) (lf 6510321745)) (node (lf 70927023841377) (lf 8707854072781503954958) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 872488965) (lf 3211569) (lf 107763951239216) (lf 872488965)) (node (lf 59926672416805) (lf 16107405340) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503908999) (lf 1117024660526923820) (lf 15503908999) (lf 15503908999)) (node (lf 1639378441399517284) (lf 5239505895649074839560) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607913) (lf 109964048269376) (lf 132504104607913) (lf 132504104607913)) (node (lf 184723389923400) (lf 9150612004428334268512) (lf 184723389923400) (lf 184723389923400)) (node (lf 1007667) (lf 8707854069482969071624) (lf 1007667) (lf 1007667))) (node (node (lf 120409073901723) (lf 774704907143184412) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622825) (lf 6641602571436743295004) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867118911640) (lf 990890333708189708) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 70926889607261) (lf 8707854071681992327180) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 55528894341157) (lf 1008911878976176192) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 7822257249148155150376) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1071955128611618852) (lf 15504023779) (lf 15504023779)) (node (lf 141304358904001) (lf 107762474844186) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 882795696314450053) (lf 3326269) (lf 140750642741316) (lf 882795696314450053)) (node (lf 130304812884133) (lf 98967321215016) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399305) (lf 1144046258425413678) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590605) (lf 6936615357632695353352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1117024664419237990) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 9445372553860781031436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 963857191004717086) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 7379562406379015110684) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 806241099852414990) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 6936714440123032567822) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517145063557) (lf 1026937272601968724) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 1080987067146305576) (lf 12819226783) (lf 12819226783)) (node (lf 125909316706469) (lf 14765416540) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227907) (lf 7674728324857902694426) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3244363) (lf 8707746005082144538672) (lf 1122313)) (node (lf 61027123585039) (lf 109962706092076) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925327) (lf 9150539925943575281722) (lf 1925327) (lf 1925327)) (node (lf 13503584176538181550126) (lf 6493992579054663139336) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838725143) (lf 11274838056) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 139653010145376) (lf 1564857) (lf 1564857)) (node (lf 134705007206597) (lf 9127223304) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 8117306059743079727116) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671579279) (lf 864785695783780396) (lf 10671579279) (lf 10671579279)) (node (lf 68723839311901) (lf 1135039057962696732) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811278492) (lf 10335182874) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513899808129212) (lf 7231916388498450808846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766243) (lf 1117015862219309152) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171377) (lf 9150368781461153497132) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846502) (lf 990890336124108848) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293453) (lf 103365099356196) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 8781532974780047196196) (lf 1106053)) (node (lf 97318121808009) (lf 138548666662936) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377247941) (lf 8412724198492798189612) (lf 125908377247941) (lf 125908377247941)) (node (lf 13355992209000642732130) (lf 990906279244038224) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1171595) (lf 3277151) (lf 9445723865418042146884) (lf 1171595)) (node (lf 11215908654132681343016) (lf 16107601972) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 909391) (lf 9371954905720602493000) (lf 909391) (lf 909391)) (node (lf 141303419347153) (lf 7231970428395444469768) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 85231410240267290920763402) (lf 810731505138958360) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543129) (lf 9371657643955939688476) (lf 4362543129) (lf 4362543129)) (node (lf 16711852233) (lf 639588120886624268) (lf 16711852233) (lf 16711852233)) (node (lf 8523833403) (lf 8117414146134136815628) (lf 8523833403) (lf 8523833403))) (node (node (lf 123158188490904) (lf 1135006071473012788) (lf 123158188490904) (lf 123158188490904)) (node (lf 139101174472877) (lf 9297933724652820332584) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585337444088905808) (lf 11006271524) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 70927023611969) (lf 9445804900524521013262) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 106501) (lf 3522869) (lf 130853695766576) (lf 106501)) (node (lf 33538124849165) (lf 92369580261406) (lf 33538124849165) (lf 33538124849165)) (node (lf 126458200129670) (lf 9372080991117006307372) (lf 126458200129670) (lf 126458200129670)) (node (lf 1639378441399468076) (lf 6493884492663606050824) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9961593105863866925062) (lf 3342703) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1080969475564880044) (lf 126456722931776) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579145) (lf 1144046261780856928) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 9445795890026731372552) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 864776894858919964) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751533025091634) (lf 1080958479038251036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1007707) (lf 1112519959240359948) (lf 1007707) (lf 1007707)) (node (lf 70926889361469) (lf 9445795892225754628108) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88255274414891845003001860) (lf 1116998270033264704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523358271) (lf 9150449844055423057960) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 11812134960) (lf 15772442787) (lf 15772442787)) (node (lf 141304224751809) (lf 130852219371546) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 140751448047696) (lf 2617319431)) (node (lf 1062952877965025444) (lf 116559507521576) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13490495625) (lf 1080969475765305396) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 8781289765007005958152) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704458259) (lf 3441021) (lf 5704458259) (lf 5704458259)) (node (lf 134702591025317) (lf 136353669906516) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380739747986) (lf 135800021213210) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121131061) (lf 6936669403027247153164) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186381) (lf 774711504212951080) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 9371810766343270563868) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 882783596854009870) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719069) (lf 8707601871202370748430) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229502117) (lf 1144030862913814612) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 8486529186987256873000) (lf 1581121) (lf 1581121)) (node (lf 134705543946405) (lf 15972810803) (lf 134705543946405) (lf 134705543946405)) (node (lf 3416479) (lf 9445615755937240875034) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152082650513412) (lf 3178833) (lf 8781587024572645507120) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 16107536428) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925259) (lf 1135039059975962682) (lf 1925259) (lf 1925259)) (node (lf 140203907735759) (lf 8117306057544056471560) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 12483387450) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 138553766936676) (lf 1564851) (lf 1564851)) (node (lf 1761491) (lf 806241099449761800) (lf 1761491) (lf 1761491)) (node (lf 1040503) (lf 96766418878476) (lf 1040503) (lf 1040503))) (node (node (lf 855771350710796430) (lf 131952939196460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570745373) (lf 1080956280149180446) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510305311) (lf 806241100657721370) (lf 6510305311) (lf 6510305311)) (node (lf 8658083951) (lf 8781442890692871716878) (lf 8658083951) (lf 8658083951))) (node (node (lf 15503515811) (lf 131956697292900) (lf 15503515811) (lf 15503515811)) (node (lf 17248559293) (lf 8412526040109193527340) (lf 17248559293) (lf 17248559293)) (node (lf 8121016393) (lf 882808893070671932) (lf 8121016393) (lf 8121016393)) (node (lf 3244303) (lf 129753378816036) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 7674638258362913259556) (lf 155653)) (node (lf 1384489) (lf 136355548954691) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545776) (lf 8265006130714777223212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778593321) (lf 1071960072789655603) (lf 6778593321) (lf 6778593321))) (node (node (lf 110512261111941) (lf 3342673) (lf 8781532987974186729532) (lf 110512261111941)) (node (lf 131404458745999) (lf 105564793733166) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432077) (lf 9371954901322555981888) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017710) (lf 107761266884616) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 15033524320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 17047617662) (lf 2023615) (lf 2023615)) (node (lf 16711868629) (lf 990866690986631176) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 129751768203276) (lf 2023655) (lf 2023655))) (node (node (lf 15100797081) (lf 963865987097739310) (lf 15100797081) (lf 15100797081)) (node (lf 106115557187765) (lf 9150539910550412492830) (lf 106115557187765) (lf 106115557187765)) (node (lf 8523538463) (lf 1112496870435356698) (lf 8523538463) (lf 8523538463)) (node (lf 1153061709118619886) (lf 8117450176030667472910) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1204359) (lf 3227941) (lf 9445669804630327558180) (lf 1204359)) (node (lf 792726454291169416) (lf 98966515908636) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1026937276964839556) (lf 9371954890327439704108) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16846282987) (lf 1153035865829670992) (lf 16846282987) (lf 16846282987))) (node (node (lf 1206988891270258698) (lf 3309929) (lf 8781641085360360095824) (lf 1206988891270258698)) (node (lf 132503030849709) (lf 109963645616186) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448463) (lf 9150620998433449492552) (lf 14027448463) (lf 14027448463)) (node (lf 1153054011731837104) (lf 8117450172732132589576) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102815008792731) (lf 1008889888743620632) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 7822176177757792567324) (lf 12416622761) (lf 12416622761)) (node (lf 16711950489) (lf 16577036300) (lf 16711950489) (lf 16711950489)) (node (lf 17114816747) (lf 8707745985290935238668) (lf 17114816747) (lf 17114816747))) (node (node (lf 1017911383462019235) (lf 963872584167505978) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100905906333) (lf 8264925063722461151272) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101305041) (lf 846775147242684452) (lf 15101305041) (lf 15101305041)) (node (lf 14167680482238421467232) (lf 7674584209669826576410) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 129754989428796) (lf 4630814725)) (node (lf 103915728511141) (lf 123155906297886) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899512329) (lf 1080973873409228846) (lf 4899512329) (lf 4899512329)) (node (lf 130307900350637) (lf 8707493781512778776584) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 783713206178758790) (lf 3539315) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 483379) (lf 116561655005256) (lf 483379) (lf 483379)) (node (lf 1080987069898670284) (lf 9150621013826612281444) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023603) (lf 6493893502061884063756) (lf 2023603) (lf 2023603))) (node (node (lf 6241361947) (lf 1035913685531148316) (lf 6241361947) (lf 6241361947)) (node (lf 138001394393243) (lf 8264952078723155656732) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 806229005224329230) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 7231817309306648477710) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905424130211) (lf 1008916277022687304) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953575611) (lf 1080973873006575656) (lf 12953575611) (lf 12953575611)) (node (lf 7315693637) (lf 13154312260) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171700928) (lf 8117360110635189665818) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 140753327095916) (lf 11208302727)) (node (lf 1433647) (lf 16107503656) (lf 1433647) (lf 1433647)) (node (lf 876635) (lf 1080989266974900276) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 6936669400828223897608) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5704687645) (lf 3309953) (lf 5704687645) (lf 5704687645)) (node (lf 1098979476296319140) (lf 138552827412566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7852433477) (lf 806221308240166920) (lf 7852433477) (lf 7852433477)) (node (lf 16712114405) (lf 8781343810401557757964) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832607389) (lf 1008898684836642856) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860077) (lf 8265105201110486532124) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766869) (lf 990890333842407438) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 107761669537806) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526037914533249156) (lf 1135024763170685014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1117024660258488360) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9003074083391570215076) (lf 17181335680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211529) (lf 8707854079378573721626) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3408153) (lf 7231970443788607258660) (lf 155655)) (node (lf 31338833158153) (lf 1144050654123114616) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 1621351947657871400) (lf 990899682174271556) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 7379454317793297612932) (lf 3195229) (lf 8781713131959281877052) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 139649654702126) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15906611405) (lf 1144046259633373248) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 130851011411976) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261038683667218440) (lf 1966219) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 7379400274593406222360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101255833) (lf 1112518859460280328) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 7231916387398939181068) (lf 17249018101) (lf 17249018101))) (node (node (lf 15101075613) (lf 864790093830291508) (lf 15101075613) (lf 15101075613)) (node (lf 139100906021045) (lf 7084324435803647606824) (lf 139100906021045) (lf 139100906021045)) (node (lf 12913288357932064948254) (lf 990890334647713818) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 1148555360443678910) (lf 8117504219226196017166) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335443) (lf 3440941) (lf 9445795905419894161444) (lf 1335443)) (node (lf 1417261) (lf 116558702215196) (lf 1417261) (lf 1417261)) (node (lf 14430052487) (lf 9371972904725949218860) (lf 14430052487) (lf 14430052487)) (node (lf 59930565189677) (lf 1112519964609069148) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 918820095354028164) (lf 3244397) (lf 8781713149551467921500) (lf 918820095354028164)) (node (lf 106114751766697) (lf 136351925076026) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712209) (lf 9298185950421209350228) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 8707800026287440527368) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120409073885339) (lf 1134990678310223896) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526425) (lf 9150341751067296202780) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253227672) (lf 1112496869495832588) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16846119099) (lf 8707800028486463782924) (lf 16846119099) (lf 16846119099))) (node (node (lf 29140078370853) (lf 900825487919087680) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401632412) (lf 9150368779262130241576) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2105569) (lf 936838890433151012) (lf 2105569) (lf 2105569)) (node (lf 141304359002305) (lf 9445471640749164757018) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 120959433146436) (lf 11074117765)) (node (lf 130304812916909) (lf 139648580960286) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646789) (lf 8486529190285791756334) (lf 1646789) (lf 1646789)) (node (lf 139104396091597) (lf 6051171642093026263048) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7600842271574514024582) (lf 3424633) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1532083) (lf 16107765832) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 9298276031209849946212) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 8117206980551277395980) (lf 1859795) (lf 1859795))) (node (node (lf 4093878285) (lf 1144000076588236828) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150620029082) (lf 8264979100320919928860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 1112479277443743758) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224768237) (lf 9445426598155821203470) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99517413531813) (lf 1144024265844047944) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325103) (lf 9298113868637915480104) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 13959618640) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482761497348356702400) (lf 8117414153830718210074) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1171591) (lf 3457353) (lf 8707709976285125509168) (lf 1171591)) (node (lf 61027123601455) (lf 98967589650476) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925325) (lf 1080969476167958586) (lf 1925325) (lf 1925325)) (node (lf 13503584176538450182222) (lf 8707556831907562078216) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10182981059645553180676) (lf 10469531676) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 417815) (lf 16107962464) (lf 417815) (lf 417815)) (node (lf 14832804037) (lf 806229004821676040) (lf 14832804037) (lf 14832804037)) (node (lf 16980549845) (lf 6936714439023520940044) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080595983) (lf 1134999474403246120) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311925) (lf 9150611967044938924060) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344076) (lf 1153057303823384590) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872513900345131228) (lf 130851414065166) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154452519) (lf 131956428505099) (lf 3154452519) (lf 3154452519)) (node (lf 12953575601) (lf 9372080988917983051816) (lf 12953575601) (lf 12953575601)) (node (lf 16040911075) (lf 936847140595564592) (lf 16040911075) (lf 16040911075)) (node (lf 3195149) (lf 9445795899922336022554) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 7674728330355460833316) (lf 548883)) (node (lf 92919941079177) (lf 109961363914776) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940559313576148996) (lf 1080973873275011116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 1153029268759904324) (lf 7449976939) (lf 7449976939))) (node (node (lf 122891) (lf 3342685) (lf 9445669822222513602628) (lf 122891)) (node (lf 26941189365801) (lf 116560312827956) (lf 26941189365801) (lf 26941189365801)) (node (lf 663631) (lf 1080980472223924296) (lf 663631) (lf 663631)) (node (lf 141303419363537) (lf 8117360100739585015816) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253513) (lf 17046790270) (lf 1253513) (lf 1253513)) (node (lf 3825639449) (lf 6198817663272125448220) (lf 3825639449) (lf 3825639449)) (node (lf 15101239497) (lf 1153057303420731400) (lf 15101239497) (lf 15101239497)) (node (lf 2056315) (lf 8781442889593360089100) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880251736216) (lf 1026919680415924276) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 106115557138589) (lf 8486276985408123666472) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838173) (lf 1112518860668239898) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841345) (lf 8781641049076476379150) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 73733) (lf 3309873) (lf 114361021104176) (lf 73733)) (node (lf 33538393350157) (lf 136349911810076) (lf 33538393350157) (lf 33538393350157)) (node (lf 126458200178888) (lf 1144046258291195948) (lf 126458200178888) (lf 126458200178888)) (node (lf 1639370194860933164) (lf 5682227753418909384712) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 864788446912544936) (lf 116561118134336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 184724396580942) (lf 1080990369439334496) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 8781641045777941495816) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 810733704162213916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622809) (lf 6862963500321660567580) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1062947927746248716) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 8781641047976964751372) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88253503491431971867082756) (lf 1026926277485690944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 9297996775047603634216) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 1153019921904435236) (lf 15772459235) (lf 15772459235)) (node (lf 141304358772929) (lf 114359544709146) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3350935) (lf 120960238452816) (lf 1105927)) (node (lf 130303739076749) (lf 102265856147496) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646729) (lf 7084387492795500675124) (lf 1646729) (lf 1646729)) (node (lf 139104127590573) (lf 7231763262812585050120) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161240211) (lf 3375485) (lf 14161240211) (lf 14161240211)) (node (lf 4094074917) (lf 123159530176596) (lf 4094074917) (lf 4094074917)) (node (lf 14698602707) (lf 1135043461646352504) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 6051225687487578062860) (lf 2007157) (lf 2007157))) (node (node (lf 10537361549) (lf 1008893187278503966) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026805) (lf 7822284264148849655836) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 1112485874513608718) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 7231862345302922264590) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229469349) (lf 1035944471856726100) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 9150593959243499175976) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079493) (lf 16577691740) (lf 134706081079493) (lf 134706081079493)) (node (lf 3252619) (lf 8117450182627737239578) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 3260747) (lf 8781532981377116962864) (lf 40134926082057)) (node (lf 11142328850567662002214) (lf 116559775957036) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695883) (lf 1080989267377553466) (lf 1695883) (lf 1695883)) (node (lf 140203907735787) (lf 6936714436824497684488) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 11543863340) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 126459138850916) (lf 1515687) (lf 1515687)) (node (lf 1098999269653364932) (lf 12013600776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443416757) (lf 8707601870102859120652) (lf 16443416757) (lf 16443416757))) (node (node (lf 12819095707) (lf 1008900883859898412) (lf 12819095707) (lf 12819095707)) (node (lf 33538661785629) (lf 9372062967922403770396) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298154428528259072156) (lf 12013748250) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9335178535360133824700) (lf 7674638246268285353998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 1135030260728823904) (lf 11745435815) (lf 11745435815)) (node (lf 12953559225) (lf 6862999537914772619308) (lf 12953559225) (lf 12953559225)) (node (lf 8121016421) (lf 1062947930162167856) (lf 8121016421) (lf 8121016421)) (node (lf 3326221) (lf 107763145932836) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 9445615761434799013924) (lf 1138821)) (node (lf 101716168319113) (lf 86871887822876) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964864197) (lf 8486511174787770613804) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040960235) (lf 1062963873282097232) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269899) (lf 3318163) (lf 8781713136357328388164) (lf 1269899)) (node (lf 1369121227842879528) (lf 136351522422836) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 647183) (lf 8486529204579442917448) (lf 647183) (lf 647183)) (node (lf 141303419347121) (lf 8117414143935113560072) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85232590831888008332066826) (lf 864774700667502616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 6346436651858344083484) (lf 8120705081) (lf 8120705081)) (node (lf 14295834777) (lf 1112467182681440268) (lf 14295834777) (lf 14295834777)) (node (lf 17114833147) (lf 8707709956493916209164) (lf 17114833147) (lf 17114833147))) (node (node (lf 10699552943005363372067) (lf 1135006070465912884) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472861) (lf 9371720700947792756776) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101305041) (lf 12013830180) (lf 15101305041) (lf 15101305041)) (node (lf 70926889590881) (lf 90170288537626) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 140749300564016) (lf 2483134469)) (node (lf 59927477723173) (lf 94568603549726) (lf 59927477723173) (lf 59927477723173)) (node (lf 126458200178822) (lf 1080969475362652206) (lf 126458200178822) (lf 126458200178822)) (node (lf 132507057873125) (lf 6936606350433440595976) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1080969475564880040) (lf 16107700288) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 132506252353737) (lf 9298276029010826690656) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 9445804897225986129928) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 900805696709787676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 9297933718055750565916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 745499) (lf 1152998479011143692) (lf 745499) (lf 745499)) (node (lf 68727329366109) (lf 9445804899425009385484) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88255274414894044026257412) (lf 1135012668542779456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228341807) (lf 9298023796645367906344) (lf 4228341807) (lf 4228341807)) (node (lf 1053968771944571042) (lf 12616958003) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304224686273) (lf 140747824168986) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 129757136912476) (lf 1543626759)) (node (lf 1062946280693858444) (lf 117659019165736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027399305) (lf 9298023803242437673012) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007368016167084) (lf 9445372551661757775880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704491027) (lf 3539325) (lf 5704491027) (lf 5704491027)) (node (lf 134702859460773) (lf 138552693194836) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 2023475) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 7231817308207136849932) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230797) (lf 810740301231980584) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 8265042150715703230492) (lf 33539064504365) (lf 33539064504365)) (node (lf 12839366271999406669852) (lf 882803942785318926) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719037) (lf 8781388847497343172622) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229436549) (lf 1008923973604081750) (lf 125906229436549) (lf 125906229436549)) (node (lf 35738222010417) (lf 1080989266169593896) (lf 35738222010417) (lf 35738222010417)) (node (lf 1099008066820260036) (lf 15973376110) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3449251) (lf 8117504225823265783834) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083657170950) (lf 3211601) (lf 8707854091473201627184) (lf 9740205152083657170950)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053962173398220938) (lf 1080973874617188416) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 140203907735727) (lf 8707601867903835865096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642899) (lf 12886040640) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 139653278580836) (lf 1466535) (lf 1466535)) (node (lf 1761431) (lf 882803942382665736) (lf 1761431) (lf 1761431)) (node (lf 974951) (lf 103363488743436) (lf 974951) (lf 974951))) (node (node (lf 10671595673) (lf 1135001673426501676) (lf 10671595673) (lf 10671595673)) (node (lf 95507501207548606221221916) (lf 7895981169550786134046) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8523620439) (lf 1112485875318915098) (lf 8523620439) (lf 8523620439)) (node (lf 115457138711704186634747966) (lf 7231970431693979353102) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419399) (lf 1135032459752079460) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 9297969755648862617644) (lf 12953526449) (lf 12953526449)) (node (lf 8121016361) (lf 1112496872717058108) (lf 8121016361) (lf 8121016361)) (node (lf 3293455) (lf 130852890460196) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 8117360116132747804708) (lf 286725)) (node (lf 22542605918217) (lf 138554572365948) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 8412580083304722071596) (lf 565315) (lf 565315)) (node (lf 8120770601) (lf 1071960077420576828) (lf 8120770601) (lf 8120770601))) (node (node (lf 756688309476966532) (lf 3359063) (lf 9445615774628938547260) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 123156980039726) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 1080989267780206656) (lf 14832738501) (lf 14832738501)) (node (lf 8855513644349823500462) (lf 114358336749576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 15301959780) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 138555109113976) (lf 1368215) (lf 1368215)) (node (lf 14430150809) (lf 990890333439754248) (lf 14430150809) (lf 14430150809)) (node (lf 2023639) (lf 130851279847436) (lf 2023639) (lf 2023639))) (node (node (lf 15101075615) (lf 1026916381881040942) (lf 15101075615) (lf 15101075615)) (node (lf 106115557187741) (lf 6420241649148895789096) (lf 106115557187741) (lf 106115557187741)) (node (lf 12913288357932333449294) (lf 936847139119169562) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 9445881521099734106302) (lf 8707745986390446866446) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335431) (lf 3309861) (lf 8707854084876131860516) (lf 1335431)) (node (lf 828755251310133384) (lf 102265050841116) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430101705) (lf 8486529189186280128556) (lf 14430101705) (lf 14430101705)) (node (lf 1126030764565946594) (lf 1153057308252569680) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9887652997285959254020) (lf 3441003) (lf 9445723872015111913552) (lf 9887652997285959254020)) (node (lf 106114751783081) (lf 123157785346106) (lf 106114751783081) (lf 106114751783081)) (node (lf 1958095) (lf 1117024662405972040) (lf 1958095) (lf 1958095)) (node (lf 1085498367919390896) (lf 8781532959386884407304) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120407194837147) (lf 1026904287253135384) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 8264898035527627112476) (lf 12416622745) (lf 12416622745)) (node (lf 16711753881) (lf 806241099718197260) (lf 16711753881) (lf 16711753881)) (node (lf 17114816731) (lf 8781532961585907662860) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351717) (lf 1008908580441292858) (lf 1351717) (lf 1351717)) (node (lf 7084401006900703232156) (lf 8412499016312405999656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821469) (lf 882803944261713956) (lf 17248821469) (lf 17248821469)) (node (lf 14167680482238421270592) (lf 8117306067439661121562) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 130854501072956) (lf 9463472261)) (node (lf 97318390243469) (lf 16107421726) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416009) (lf 9150485876150976970798) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091621) (lf 8781280757807751200776) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394254614662) (lf 3252619) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (node (lf 1080987069898670280) (lf 1117024664285020260) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056419) (lf 6936615359831718608908) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025421) (lf 131951865454620) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610971) (lf 1080962877084827676) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119067) (lf 1112473779885522958) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672121417788) (lf 7674539167076483022862) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413499043) (lf 1008916274136809539) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575599) (lf 9150485872852442087464) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 16577495108) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 8707655920994969059354) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1122439) (lf 3260741) (lf 140753461313646) (lf 1122439)) (node (lf 26941189316623) (lf 136350717116456) (lf 26941189316623) (lf 26941189316623)) (node (lf 12175328519692063621130) (lf 1117024661063794740) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1957999) (lf 7231817306008113594376) (lf 1957999) (lf 1957999))) (node (node (lf 10182836931263069306884) (lf 10201686040) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1098981675319574692) (lf 139652339056726) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832804051) (lf 1112466082901360648) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 9445426597056309575692) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730829) (lf 1026913083346157608) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 9371909845535072895004) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 1062947927880466446) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527037) (lf 114358739402766) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113556504708) (lf 1144031962425442390) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806492703664705601592) (lf 1135039058768003112) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820014244) (lf 17181892736) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227913) (lf 8781641055673546145818) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3424537) (lf 8117414159328276348964) (lf 286727)) (node (lf 2751766537) (lf 1144052853146370172) (lf 2751766537) (lf 2751766537)) (node (lf 55531042054213) (lf 9371810775139363586092) (lf 55531042054213) (lf 55531042054213)) (node (lf 1621361843396739112) (lf 1112510067393658948) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 900812294652502150) (lf 3244381) (lf 8117504248913009967172) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 102266661453876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 9298276011418640646208) (lf 14832738445) (lf 14832738445)) (node (lf 141303419363565) (lf 140746616209416) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893321) (lf 1966147) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 7379481339386699038744) (lf 1515577) (lf 1515577)) (node (lf 16711868617) (lf 1071955126732570632) (lf 16711868617) (lf 16711868617)) (node (lf 16712114361) (lf 7674638245168773726220) (lf 16712114361) (lf 16712114361))) (node (node (lf 15101075609) (lf 900818890849321012) (lf 15101075609) (lf 15101075609)) (node (lf 139100906021037) (lf 7379472340983537303592) (lf 139100906021037) (lf 139100906021037)) (node (lf 12913288354633530064926) (lf 990876588403556378) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 2105473) (lf 8781587005880947834894) (lf 2105473) (lf 2105473)))) (node (node (node (lf 729663413244969092) (lf 3440943) (lf 9445804912619148918820) (lf 729663413244969092)) (node (lf 33538393350181) (lf 123155772080156) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503794311) (lf 9150620983040286703660) (lf 15503794311) (lf 15503794311)) (node (lf 68726792478765) (lf 1153057309057876060) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 3309933) (lf 9445804943405474496604) (lf 918828891447050372)) (node (lf 132503030833321) (lf 138550948364346) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513262256791076936) (lf 1144046260975550548) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 8781587002582412951560) (lf 1007733) (lf 1007733))) (node (node (lf 102815008776339) (lf 1143997877564981272) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 9297915703657241051164) (lf 16711688377) (lf 16711688377)) (node (lf 1117010369560772760) (lf 936847138179645452) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9372081034554964132026) (lf 8781587004781436207116) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528357437477) (lf 954868683447631936) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298010295745849426076) (lf 9371729708147047514152) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17248821457) (lf 990890335318802468) (lf 17248821457) (lf 17248821457)) (node (lf 141304358969585) (lf 96767358402586) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221601413) (lf 3277117) (lf 129755526299716) (lf 13221601413)) (node (lf 130304007577741) (lf 94569274638376) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 9150611976940543574062) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 78074452492296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 221203) (lf 3449251) (lf 221203) (lf 221203)) (node (lf 1466531) (lf 136352864600136) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 9372063007504822370404) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8707502790911056789516) (lf 1859763) (lf 1859763))) (node (node (lf 6241361933) (lf 864777999202385950) (lf 6241361933) (lf 6241361933)) (node (lf 1126003273486450842) (lf 1080966175619760156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 51133398294557) (lf 9529876494) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224768221) (lf 90169483231246) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 95119098552453) (lf 963886877818667092) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325087) (lf 1080981569588084776) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681093) (lf 16577593424) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162371) (lf 8707709964190497603610) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3162443) (lf 7674728336952530599984) (lf 1237127)) (node (lf 61026184060943) (lf 102266124582956) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679499) (lf 9298023806540972556346) (lf 1679499) (lf 1679499)) (node (lf 13503516619794991923246) (lf 9445426594857286320136) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080579607) (lf 10604339230) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 136354475212896) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443482325) (lf 1112473779482869768) (lf 16443482325) (lf 16443482325)) (node (lf 16980549813) (lf 7231862344203410636812) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080563215) (lf 1144006673658003496) (lf 2080563215) (lf 2080563215)) (node (lf 35738221912093) (lf 1080990364875931676) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265136760400524181660) (lf 738675004706947098) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445872513900345131196) (lf 140747018862606) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912548903) (lf 131956428857440) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744817) (lf 7379481350381815316524) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007335) (lf 1112503468981616688) (lf 15504007335) (lf 15504007335)) (node (lf 3244301) (lf 9445804907121590779930) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3244315) (lf 8117450188125295378468) (lf 548899)) (node (lf 97318121824393) (lf 123155503644696) (lf 97318121824393) (lf 97318121824393)) (node (lf 11953940565910645915652) (lf 8265105209906579554348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742819) (lf 1153057307447263300) (lf 7315742819) (lf 7315742819))) (node (node (lf 221195) (lf 3162463) (lf 8707854102468317904964) (lf 221195)) (node (lf 35737416622121) (lf 123157382692916) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 8412724213885960978504) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 8707655911099364409352) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1515673) (lf 756688309610414104) (lf 1515673) (lf 1515673)) (node (lf 8120639541) (lf 7895918118056491204636) (lf 8120639541) (lf 8120639541)) (node (lf 16711950549) (lf 639588116323221516) (lf 16711950549) (lf 16711950549)) (node (lf 8523849851) (lf 9445525676248111906828) (lf 8523849851) (lf 8523849851))) (node (node (lf 123158188507292) (lf 1035926879670681652) (lf 123158188507292) (lf 123158188507292)) (node (lf 139101174472885) (lf 1080958479843557416) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838161) (lf 1071941381091909658) (lf 8657838161) (lf 8657838161)) (node (lf 70927023808609) (lf 9445723835731228196878) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 120958090969136) (lf 2483101701)) (node (lf 59927477755949) (lf 138548935098396) (lf 59927477755949) (lf 59927477755949)) (node (lf 117661570236550) (lf 9298276000423524368428) (lf 117661570236550) (lf 117661570236550)) (node (lf 1639378441399517228) (lf 6051162634893771505672) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9961448981879698046982) (lf 3285391) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8855301943827497320616) (lf 123158187999296) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 184724396580936) (lf 1117024664016584800) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023669) (lf 9445723832432693313544) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 837755301926486044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9150449853405299277976) (lf 7084324429206577840156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 761947) (lf 1112518859728715788) (lf 761947) (lf 761947)) (node (lf 70926889492573) (lf 9445723834631716569100) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88255274414894044227608610) (lf 1035933476740448320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592303) (lf 8265006128515753967656) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 11811577904) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751857) (lf 120956614574106) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 129756331606096) (lf 1006706695)) (node (lf 130304812884109) (lf 105564391079976) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399365) (lf 1080966177230372916) (lf 14027399365) (lf 14027399365)) (node (lf 130307497500845) (lf 8117206978352254140424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 945853788618670227) (lf 3391869) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93091568025198314593337380) (lf 125358553464916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1144050660901109880) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 84671790792716) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861595) (lf 1116979578335592478) (lf 12684861595) (lf 12684861595)) (node (lf 35738222026797) (lf 8412580074508629049372) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 846775145766289422) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 7674584203072756809742) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125905424130181) (lf 131955623551060) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 9298167911833444024360) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079461) (lf 15839158380) (lf 134706081079461) (lf 134706081079461)) (node (lf 3318163) (lf 8707745992987516633114) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 3293515) (lf 8117504237917893689392) (lf 9740061028098481635332)) (node (lf 11142328850567594819598) (lf 123156845821996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925339) (lf 9298185936127558189114) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 7231862342004387381256) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 11678081070) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 16107995236) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 9127780360) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 8781388846397831544844) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546511) (lf 1026915282369413164) (lf 10671546511) (lf 10671546511)) (node (lf 68723570810925) (lf 6641584558137745408030) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298167940976408625308) (lf 16577151002) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872510601273245884) (lf 8117360104038119899150) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11342766215) (lf 1144037459983581280) (lf 11342766215) (lf 11342766215)) (node (lf 12953559217) (lf 7084360466799689891884) (lf 12953559217) (lf 12953559217)) (node (lf 6913040457) (lf 1112518862144634928) (lf 6913040457) (lf 6913040457)) (node (lf 3162383) (lf 114360215797796) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3359011) (lf 8117504231320823922724) (lf 1204357)) (node (lf 101716705222793) (lf 92369446043676) (lf 101716705222793) (lf 101716705222793)) (node (lf 954875284611965060) (lf 1080987067414741036) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906726115) (lf 1112518864292118608) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155085) (lf 3342687) (lf 9445795923012080205892) (lf 1155085)) (node (lf 1369129474381430828) (lf 138550545711156) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449731087) (lf 1080989268317077576) (lf 7449731087) (lf 7449731087)) (node (lf 132507057660081) (lf 8707709954294892953608) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85232590957988797898440714) (lf 900803497686532120) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 6641584557038233780252) (lf 8120639529) (lf 8120639529)) (node (lf 16711852185) (lf 806229005090111500) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 8781496932788888633356) (lf 16980599019) (lf 16980599019))) (node (node (lf 11208532131) (lf 1144013270727770164) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 6641611585233067819048) (lf 103915996946589) (lf 103915996946589)) (node (lf 17248821469) (lf 11006828580) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 6493992588950267789338) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 107764756545596) (lf 4630618117)) (node (lf 59926403915789) (lf 102265185058846) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 7231754255613330292744) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81605370723245044522893318) (lf 3359091) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1080969475564863656) (lf 136352327729216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8855446076609906966728) (lf 9372063005305799114848) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007219) (lf 5682236762817187397644) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 954848892238331932) (lf 1286173) (lf 1286173)) (node (lf 11585104750433446281242) (lf 6862999529118679597084) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14832853203) (lf 1153019920293822476) (lf 14832853203) (lf 14832853203)) (node (lf 68726792364093) (lf 6051225688587089690638) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88255274414894044227608580) (lf 1144019867797536832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341791) (lf 9371810772940340330536) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 12617932860) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 6936768489915630878746) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 130856648556636) (lf 2617368583)) (node (lf 1062952877965025420) (lf 123156577386536) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 647235) (lf 1080973873811882036) (lf 647235) (lf 647235)) (node (lf 8855504637150434525356) (lf 6051225685288554807304) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3557007385) (lf 3383707) (lf 3557007385) (lf 3557007385)) (node (lf 846777897163571364) (lf 123159664394326) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 51132995625029) (lf 135802302988339) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 7674539165976971395084) (lf 8389566517) (lf 8389566517))) (node (node (lf 121508719730843) (lf 837761898996252712) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 8412616103305648078876) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 882783600276701198) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 9445471634152094990350) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6641602578041397330052) (lf 1026938372113596502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567473) (lf 9150611973642008690728) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260004) (lf 15972884590) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3547567) (lf 8707800036183045177370) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083657170948) (lf 3244369) (lf 8781641067768174051376) (lf 9740205152083657170948)) (node (lf 131404458762415) (lf 138550008840236) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432133) (lf 1080987068756918336) (lf 14027432133) (lf 14027432133)) (node (lf 131407411994799) (lf 8781388844198808289288) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546503) (lf 13422911560) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 16108011622) (lf 1466519) (lf 1466519)) (node (lf 14430134423) (lf 1112496869227397128) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 107761535320076) (lf 974935) (lf 974935))) (node (node (lf 12953313437) (lf 1144008872681259052) (lf 12953313437) (lf 12953313437)) (node (lf 95509714830349899919687724) (lf 8264916051025648255006) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510272543) (lf 846761396367941658) (lf 6510272543) (lf 6510272543)) (node (lf 141304358985967) (lf 8117414147233648443406) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503581351) (lf 1144039659006836836) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 7084387488397454164012) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912811049) (lf 990895278289027123) (lf 6912811049) (lf 6912811049)) (node (lf 3326223) (lf 140748495257636) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3326229) (lf 8707655926492527198244) (lf 548869)) (node (lf 26940786647049) (lf 139654083993726) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 1080969475228434476) (lf 680003) (lf 680003)) (node (lf 1621361843396968520) (lf 936856486645727300) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 900803497552822404) (lf 3408215) (lf 8707854098070271393852) (lf 900803497552822404)) (node (lf 1071961176731410598) (lf 16107552814) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480325) (lf 1117024661869101120) (lf 15906480325) (lf 15906480325)) (node (lf 9372026984762365821102) (lf 120955406614536) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1677910025) (lf 15436177510) (lf 1677910025) (lf 1677910025)) (node (lf 2023591) (lf 139654620758136) (lf 2023591) (lf 2023591)) (node (lf 15101255881) (lf 1112510063367127048) (lf 15101255881) (lf 15101255881)) (node (lf 2039929) (lf 140746884644876) (lf 2039929) (lf 2039929))) (node (node (lf 12953297049) (lf 1135002772938129454) (lf 12953297049) (lf 12953297049)) (node (lf 139101174472891) (lf 6641602578033813061672) (lf 139101174472891) (lf 139101174472891)) (node (lf 12913153246644708950046) (lf 1112503467505221658) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 1153061709118619838) (lf 8781532962685419290638) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1204363) (lf 3326245) (lf 8781641061171104284708) (lf 1204363)) (node (lf 828759099802173576) (lf 105563585773596) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15503843529) (lf 1080989266438029356) (lf 15503843529) (lf 15503843529)) (node (lf 1941613) (lf 1062970470351863900) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 3178861) (lf 8781713142954398154832) (lf 95118293049477)) (node (lf 132503030849705) (lf 125356808634426) (lf 132503030849705) (lf 132503030849705)) (node (lf 1695887) (lf 1135039060915486792) (lf 1695887) (lf 1695887)) (node (lf 9445818464107209818288) (lf 9445615746041636225032) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102814874558611) (lf 1035911486507892760) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622837) (lf 8412471988117571960860) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227720) (lf 1112485874379390988) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816699) (lf 9445615748240659480588) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528088969251) (lf 1135009370007896122) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401697964) (lf 8486285992607378423848) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821457) (lf 1112496871106445348) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002361) (lf 8707601877799440515098) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 140750105870396) (lf 11074084997)) (node (lf 130304007577765) (lf 136350046027806) (lf 130304007577765) (lf 130304007577765)) (node (lf 1477224663142137864) (lf 9371846805035894243374) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507057823949) (lf 9445363544462503018504) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927837190347636870) (lf 3375481) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 417811) (lf 123158724870216) (lf 417811) (lf 417811)) (node (lf 1080987069898653896) (lf 1135039062794535012) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2056403) (lf 7231763265011608305676) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069837) (lf 1116978478823964700) (lf 51129237069837) (lf 51129237069837)) (node (lf 855787295844221082) (lf 9297969746852769595420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1126020867820241050) (lf 738668407637180430) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852565098911132447113276) (lf 8117261024846317568014) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692565667) (lf 131954817695811) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 13959299123) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506746634698944) (lf 8781442897289941483546) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 7231970450385677025328) (lf 10134610055)) (node (lf 61026184060967) (lf 138549740404776) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695949) (lf 1135039059573309492) (lf 1695949) (lf 1695949)) (node (lf 69826438324271) (lf 7674539163777948139528) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182981046451145162756) (lf 10469212171) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 466995) (lf 125359358771296) (lf 466995) (lf 466995)) (node (lf 14295916741) (lf 806222407751811080) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 90169349013516) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282651873420) (lf 1035920282600914984) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977645) (lf 9371954881531346681884) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103053766813) (lf 1071955127135223822) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 120955809267726) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113757855876) (lf 1026943869671735392) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806492703664705568816) (lf 1144046258022760488) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892455) (lf 846775148047990832) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 9445723842328297963546) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3473689) (lf 8707709969688055742500) (lf 548871)) (node (lf 3288670217) (lf 1144052852273938499) (lf 3288670217) (lf 3288670217)) (node (lf 11953940565910847266882) (lf 8412616112101741101100) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1621361843262521384) (lf 1062957276212330564) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 900812294652502148) (lf 3277149) (lf 8707800059272789360708) (lf 900812294652502148)) (node (lf 1071961176664227982) (lf 105565196386356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480269) (lf 9372062987713613070400) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107217) (lf 7231916385199915925512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253527) (lf 16644137080) (lf 1253527) (lf 1253527)) (node (lf 4362543157) (lf 7379508360984463310872) (lf 4362543157) (lf 4362543157)) (node (lf 14430052505) (lf 1112519958971924488) (lf 14430052505) (lf 14430052505)) (node (lf 17249018041) (lf 8117360102938608271372) (lf 17249018041) (lf 17249018041))) (node (node (lf 105563720745112) (lf 963869285632622644) (lf 105563720745112) (lf 105563720745112)) (node (lf 139100906021021) (lf 8264916056523206393896) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 1112510064575086618) (lf 1843297) (lf 1843297)) (node (lf 70927023841401) (lf 9445669792535699652622) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3178801) (lf 103365904662576) (lf 1089541)) (node (lf 26941055082509) (lf 125354795368476) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909071) (lf 9371981911925203976236) (lf 15503909071) (lf 15503909071)) (node (lf 68726792429613) (lf 1153051258992459884) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828892453707914) (lf 3342701) (lf 9445804952201567518828) (lf 918828892453707914)) (node (lf 132504104607917) (lf 139650460008506) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513262256791076936) (lf 1080989269927690336) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 958515) (lf 9445669789237164769288) (lf 958515) (lf 958515))) (node (node (lf 120407194820755) (lf 756690508633669660) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416524441) (lf 9371702679952213475356) (lf 12416524441) (lf 12416524441)) (node (lf 1117015867253129368) (lf 1112503466565697548) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072701) (lf 9445669791436188024844) (lf 2072701) (lf 2072701))) (node (node (lf 55528894308389) (lf 963875882702389312) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 1080962877890134056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806307) (lf 1062947929356861476) (lf 6778806307) (lf 6778806307)) (node (lf 141304358969537) (lf 103364428267546) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221798021) (lf 3309885) (lf 130855037943876) (lf 13221798021)) (node (lf 103915460010125) (lf 95668786282536) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712329) (lf 9150620984139798331438) (lf 1712329) (lf 1712329)) (node (lf 132507057627309) (lf 6493893499862860808200) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 138551887888456) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 9372081021903331885156) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 8781289767206029213708) (lf 1728691) (lf 1728691))) (node (node (lf 6241624093) (lf 900806796221415454) (lf 6241624093) (lf 6241624093)) (node (lf 1126004372998078618) (lf 9297996768450533867548) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718605853) (lf 12013649934) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224768189) (lf 6493992582353198022670) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125905692598437) (lf 1008922874092453972) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 8412724196293774934056) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 14764703795) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195139) (lf 8781496940485470027802) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3195211) (lf 8117450194722365145136) (lf 1368199)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794255) (lf 8412670162993851039802) (lf 1794255) (lf 1794255)) (node (lf 13503584176538449985582) (lf 90169080578056) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838675991) (lf 11275427880) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 138553498501216) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 806234502379896840) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 7674584201973245181964) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579287) (lf 810742500255236140) (lf 10671579287) (lf 10671579287)) (node (lf 68723839311917) (lf 1117024659453181980) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344028) (lf 806234503587856410) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345000124) (lf 6936768483318561112078) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3154436131) (lf 131956428505155) (lf 3154436131) (lf 3154436131)) (node (lf 17248559295) (lf 8486285994806401679404) (lf 17248559295) (lf 17248559295)) (node (lf 16040911015) (lf 990888681219186736) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 96768029491236) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 8707745998485074772004) (lf 77978150488493595035746308)) (node (lf 101716705222821) (lf 16107372568) (lf 101716705222821) (lf 101716705222821)) (node (lf 125908377215173) (lf 9371909854331165917228) (lf 125908377215173) (lf 125908377215173)) (node (lf 8255299691) (lf 990906273405468723) (lf 8255299691) (lf 8255299691))) (node (node (lf 1155211) (lf 3211615) (lf 8781641078763290329156) (lf 1155211)) (node (lf 35737416605737) (lf 125356405981236) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465167) (lf 1080987069293789256) (lf 5436465167) (lf 5436465167)) (node (lf 132507191877809) (lf 8781442887394336833544) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 32437673631771) (lf 774702708119928856) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 8264852999531353325596) (lf 4362543145) (lf 4362543145)) (node (lf 15101239449) (lf 806222408020246540) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 7231970430594467725324) (lf 8389615675) (lf 8389615675))) (node (node (lf 123158188507288) (lf 131953476067380) (lf 123158188507288) (lf 123158188507288)) (node (lf 106115557073053) (lf 9150359772062875484200) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 1153006175592538138) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023808577) (lf 9445795893325266255886) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 129754184122416) (lf 4630585349)) (node (lf 59926672416781) (lf 139648446742556) (lf 59926672416781) (lf 59926672416781)) (node (lf 126457663258758) (lf 9372062976718496792620) (lf 126457663258758) (lf 126457663258758)) (node (lf 13429788191944845590572) (lf 76974940848136) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593097067773902854) (lf 3309935) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1080961229026328744) (lf 125357211287616) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123709085573321) (lf 1135039062526099552) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056437) (lf 8781713103371979554824) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 864776899690758172) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 8264916049926136627228) (lf 1531963) (lf 1531963)) (node (lf 6241869851) (lf 1071955127001006092) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 8781713105571002810380) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 88255274378863047984037892) (lf 131954281373760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 1080969474959999016) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 12013928496) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 129752707727386) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 130855843250256) (lf 1543577607)) (node (lf 846773498580074636) (lf 109962437656616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912455598217) (lf 9297996781644673400884) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 8707502788712033533960) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1946361875) (lf 3416479) (lf 1946361875) (lf 1946361875)) (node (lf 103916265447589) (lf 16107864148) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 1144052859924365436) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 6493947545257412608012) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832345243) (lf 1144001176099864606) (lf 14832345243) (lf 14832345243)) (node (lf 35738222026781) (lf 1080969474154692636) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 1112492471583473678) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 8117306060842591354894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99517413499013) (lf 1135023663659057236) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588751483038) (lf 9371954888128416448552) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497435301) (lf 16577822828) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326211) (lf 8781532969282489057306) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205143286557491204) (lf 3342667) (lf 8707800048277673082928) (lf 9740205143286557491204)) (node (lf 97318524477583) (lf 125355869110316) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794187) (lf 1117024661466447930) (lf 1794187) (lf 1794187)) (node (lf 132507192058031) (lf 7674584199774221926408) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893319) (lf 12080734260) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 136354743648356) (lf 2023609) (lf 2023609)) (node (lf 1540295949585891350) (lf 16577003528) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 991351) (lf 9445471633052583362572) (lf 991351) (lf 991351))) (node (node (lf 12819095695) (lf 1035922481624170540) (lf 12819095695) (lf 12819095695)) (node (lf 68723570810909) (lf 7822176178857304195102) (lf 68723570810909) (lf 68723570810909)) (node (lf 8523620443) (lf 792718200235491354) (lf 8523620443) (lf 8523620443)) (node (lf 2089087) (lf 8707655914397899292686) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 1035953267949748324) (lf 15503532199) (lf 15503532199)) (node (lf 141300197728433) (lf 8264952087519248678956) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913040425) (lf 1112519961656279088) (lf 6913040425) (lf 6913040425)) (node (lf 3211535) (lf 120957285662756) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3457315) (lf 8707800041680603316260) (lf 1335429)) (node (lf 6789194545579406164104) (lf 94568469331996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1026932878649892996) (lf 9150593961442522431532) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16846266603) (lf 1071971072536854608) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206980094170578948) (lf 3440993) (lf 9445804930211334963268) (lf 1206980094170578948)) (node (lf 1369129474381430824) (lf 139650057355316) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1712335) (lf 9150611991234194735176) (lf 1712335) (lf 1712335)) (node (lf 141303419117745) (lf 8781496930589865377800) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85232590957989897410068490) (lf 954846693215076376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639513) (lf 6862945485923151052828) (lf 8120639513) (lf 8120639513)) (node (lf 16711950537) (lf 806234502648332300) (lf 16711950537) (lf 16711950537)) (node (lf 16980599003) (lf 7674728317161321299980) (lf 16980599003) (lf 16980599003))) (node (node (lf 15235063971) (lf 900822189384204346) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 6862972514117985091624) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843421) (lf 806241101328810020) (lf 1843421) (lf 1843421)) (node (lf 70926889394241) (lf 6936714446720102334490) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 303109) (lf 3424567) (lf 114361826410556) (lf 303109)) (node (lf 59927477723149) (lf 109961766567966) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436416069) (lf 8412616113201252728878) (lf 5436416069) (lf 5436416069)) (node (lf 132507057873069) (lf 7674476113383164837896) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911367) (lf 3391859) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 138551351017536) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 9372081019704308629600) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056439) (lf 6051171644292049518604) (lf 2056439) (lf 2056439))) (node (node (lf 1946378253) (lf 1008892087766876188) (lf 1946378253) (lf 1946378253)) (node (lf 105016045559963) (lf 7084360458003596869660) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 1152998479011700748) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419804) (lf 6493947546356924235790) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 95119098552483) (lf 954873081494143048) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341883) (lf 8412616109902717845544) (lf 8523341883) (lf 8523341883)) (node (lf 6778806341) (lf 13153894451) (lf 6778806341) (lf 6778806341)) (node (lf 141303956250817) (lf 7231916395095520575514) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 140752253354076) (lf 9597689991)) (node (lf 1062952877763625100) (lf 125355600674856) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 876623) (lf 8412670159695316156468) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 84671522357256) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704491033) (lf 3539327) (lf 5704491033) (lf 5704491033)) (node (lf 9002857885867424759972) (lf 16107880534) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933445) (lf 114361222750288) (lf 5704933445) (lf 5704933445)) (node (lf 7852433461) (lf 8117261023746805940236) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861581) (lf 864783496760524840) (lf 12684861581) (lf 12684861581)) (node (lf 68723570860085) (lf 1080973872201269276) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839492372788973043740) (lf 1112496869630050318) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653501) (lf 96766553096206) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526040113757855906) (lf 1035945571368353878) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862534705) (lf 1080990365681238056) (lf 70922862534705) (lf 70922862534705)) (node (lf 1062975421309026468) (lf 16577839214) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3383707) (lf 8781587012478017601562) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110512261111943) (lf 3260753) (lf 8117450201319434911804) (lf 110512261111943)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832771277) (lf 9150593972437638709312) (lf 14832771277) (lf 14832771277)) (node (lf 140203773452463) (lf 96766150443016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429708439) (lf 14228217940) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 16644964472) (lf 1564839) (lf 1564839)) (node (lf 15101255893) (lf 936847137911209992) (lf 15101255893) (lf 15101255893)) (node (lf 2040055) (lf 114358605185036) (lf 2040055) (lf 2040055))) (node (node (lf 15100797085) (lf 810743599766863918) (lf 15100797085) (lf 15100797085)) (node (lf 95509714816837451367415836) (lf 1080958479172468766) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8523620383) (lf 846775146571595802) (lf 8523620383) (lf 8523620383)) (node (lf 141304358887615) (lf 8781496933888400261134) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503515783) (lf 1135033559263707238) (lf 15503515783) (lf 15503515783)) (node (lf 17248559289) (lf 1080966176693501996) (lf 17248559289) (lf 17248559289)) (node (lf 8121000009) (lf 1112510066856788028) (lf 8121000009) (lf 8121000009)) (node (lf 3178773) (lf 6936768495413189017636) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p42945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c19387108bcb07b427a847300420c3401482d100361bfc2f287110dc6078c37286e10d6e23bc49089811232275c4e8879113aa27641e487850cea17dc4e9491991de1bfc2f287110dc61b84372802905a2006c0f1898112421adc48c89fb0f22448c4fe49198dfe180c48c852513921e4489189ca9233038448c83c90f0a24a42fb89838cea249a4c0c9cf13ce180c4e1852501c2248a490c921139e279c3018981138524864c1879f124227ec07091470a4a180c4e4498388da11dc2b5801b084626b44d889b3137606bc2a89015081a26ac4c0c52501c2451a45ec7df117a1aca4bfc47708da25fa2f2c1ed09ea11cc01085e5087525fe0b1856c8bcb25fc28c851f06661c3419681ed0dfe13d4013847709b20bc417789810bca260c4c785eb0cea1b4438d914d1409263e17982f10f0a1b142f8498393061e6407089ce930703844ec4981935a038448d497f83da13d44abc473004210d242bc857106f235c41b494d85ea0bc404d809902f124ae393878690771f7c41d82ec83db11cc01081ed0fb71424186c51f086907b637f87db0e220c9c19981ed0a3214344e6830d131d07b637f87db0e2207b419682f111de24ac28189af13b627043cf879913c627844f2871b0f0a19d42fe89de92571bfc388833305ea0bc404d80991256248c076817912a524ae37f871106660c9c196892b0dfe1c44199832d05ea0bc404d809912ae246c07681791299255e37f871105ea0bc43cc89570666267c2fe891c92af026c04c80ed22ba05e44ab492ba28e247c070892193ae1e7c4d6491f93321e7c4c547db91de1b8c37387db131e264c286860313191f6e37186e511de1f6c2868511123e274430189be923f0384492860312392466496879112551f6e37186e10d6e1bfc47789dd13c61f6c4ed879f0f2226bc4f089e5079217dc3c2867513bd1f6e37289cd0a460c36070892083db1bfc47782f1061a0cb4199891903da14642818515138226bc49089a313b601cc1d983530f3e1e644f089e313ca042c38d880d0f0a1f6c33d885912fe260a0f6c8ef12320ccc196830d05e20bbc37f809b03da247c4e689ad0a1a14244df89cf00e61e7c3cc89d513ae2764085871b101a0d3c3c287db134219ec42c83b306a626044bfc29507c124661938333065a0c3417882ef0dfe026c48c898b131e1434284898d132201cc3cf8799132e26644ce810b0e3620241a787850fbe262433d867510760b0c1d9897f132a07ac37d82ec83db07b437d9164a2cf17842ed864903b907b647781ed22cb03844cfc333065a0bc437f891b124e248428485e59246451c3cc8929125a1c6c33a878483db07b48b285e5133e268e17882ef0136268c1a787270e4227943c989e2933f0bc4177809b0a1a14242fe89c3133e1e641a787271395459619689af0a1a17f44d545e58dbe0b04199870d065a0c34236801b07660d4c176883b0fbe20d416a80e1034a06ac0d78921122e24942868509083a451c32985e4a2c720344668858a2c31b84388515f8792457638d8786a2b3026c4a5895712fa45644d4515b91fe239406f88e8a2b3045c1b08faea2af1b2418551558e361b428a9c6f105c5454638083d30f0e1e2436482790615453e081830aa29b1e7c4f64a09859628228a5c2cb0e021c9c368497592ea06b40d5899292eb25d40d7896ea2930b2416f42e385920b8a8a3c92312561e7c48d5145a0e21cd48375143812e45067f79037047a3be289fc23f205d42fe38b833985860ce2504c727217d22163cf8a0885172374442428985120bfc145513d833a0802402c8b5100944ee2a0813485bb0b2416e47758eea1adc3b8513985961c841a651378dd21dcc89ac6c50bb944ce1658346a2631bac3b943e7876a0f9c86ec2ed21ba2152897c70303f216dc2f845df8bbe1ae42f24bb9977a2ed43ca8bb8a25b0bc417f8224a257321c669879319a944a60b0804d0155449e37785daa24b1ecc891c3c90f0d4486197822687fb012c86443ed87fa0fb418548a3a1f2170c305c8670c161f563ea88a2a23f025c129848f009602b288ec8ab10c72314431511b8652089c88cc2ff080542de02690b6a22f20b4466883ea22b025c02684890159444e50589f10f3226e2888c5c31989443e194832f032d443612280aca2170b3c07c90c08447088c1798228a21311dc01651078132031a4bbc1fd0b6217c24acc9770bf62562882c03b045e440e0509101853643fe3f588d1106143f604c80c5018e022404380ff07a20cbc86050c9812e432287dc20f053543e620285c3006e104a3e9c0a10fda1f4c4318412a1ef170c31950f58aba43ce3f790f1916a223a877c4050b96010c20950ed899e1b42875c035041a01e2874c61b08f5439e34e84c2a1cb219c412c89b1049438e13680b8a18f00ec86380a18122028205cc0930171438602182090b9206da86fc32f0441437646e883aa1b7086404450d989021a3c25084c0a1af0f54861c71b218543563f490d3919e1fd2868c10d0615433e4678810a19b204c46887f6a19722b444d87f0a193120c05650c7836e43163f68823918a208a263c4a3018d13162628467098d430e38087a90f0d430638181f7061542fe1e7834ea17b0f3c393834aa17712a406550b98386075401650b78912107a85accd10bee2f8a859c1f70be142c60df81cd0059) (q (ReplayFast.packedGroup 6 0xc7e48a88f312160c7c4b488f4863f06ac0f688e50792256c18f86f711de244447c81eb05860d8c38b83bb0672211c3ec883d05da181407788fd0a0e24024adc09b05961c9c1a7491591ca24541c8839712a323a406e88f6922b0f2448a832113ba100a48bc0ef01da254248ac90b0ee3025c157825d012e00a400d82af0c92078c12b41ab920606ac0f687950ee2245448b896b12fa0e644ec491583da1e6c48889a30ee120d61e489328ee307b43d08795035624544d78971136e26f4326871b0ee20e8c4e889d2835707b40d5896f106a24b64de87a113e920d60f681ab135e2454383883512c627b4302860112ea270c4f3852b082e267a491c85911972334465483583da26bc38d87a1136e1f7e4af87010bf618044da89b30e2719d42d885f105fe1e120d5c91503da256c496896d12f21e6c0d5839312ba25220d5c92912da25a44c383c90e0226ec18e895b06a2266449182c10db206ac4a482d50bf60e1441a89ff134e1f7c33a83bb108a1e14389833892f307b449689bb122a256c38389790c0a18044ba89c313ce14ac3778417134125e64b6839312ba24fa4bac6050bf6270c21489e892db25ac4fa878f13e525ae3cd87951419257649489bb12061e6c4b4898707ea25724b4c099055225d24aec09b012e0a4c4a2d0351f5a051c77c42018052008433a867b040124a64f6879b1409248e09e89bb12b608ac4cc83ad124624a41e187010e4e1e12496c1ed122a256c1cd839512ba2514491c94b125a1e5449180dd132124b649680dd1339252e49f87951295251638083c90e361e144b489290bf6251433a894292d3265c33a85fb132924a62fd80dd130624a24aec1ed12c61e544b683c90e3625a24adc22b0136025c014801b1242240c3cd879512c225e44b5895d12da1dd438d86450ede059c0f089650dda24bc4ad8361036225ea4bcc22b12061e6c3ca8961124225e44d389a9079226224bcc22b12061e6c3ca896112f226141e48989122125ee04d809712f5262638087750e3619143c286750bf618044fb49858456026c04b80290036252c50683610eea19140f089fd035a25ee8068f9f028e3baa4bcc0970136059a4b0c47908da281c50287750e3619744a9c6e90edd247e20183c712a6045c7d7491b92061e5448949178f2a281c157897c922b07b438389170a5611b423b856b0ada245448d891f11e6025c4ee825d0ec627544ed491f92de25844fa891f032d258604b802900361e844d589710dda1ba43b181e304bd246e1cd83a3139924560f68917122a1e54481491588da11dc2b5897f12061e8448a86b70e3624b44bc89bc922b08ac014801b12c21d8c48a89b70c8a078448d82e585920b9248ac91512f3275447f80e111ed245648a89290c8a25e24b0c76d0dda1ba44b0891512f31804492496192b2256c070896092b31804482491b935a246c070898a922f07b427584ed122e058c4df87550ed225640c9896f12f21e844af89b7137a1c041ea87850cea27224bcc1ed12de258c4fa870107aa27b43c28675139525be3ca8797136125660f6802900360e541cc83f507d207744b789730f2a25e44be87010f0a19d44ac496f83da25bc3ca89c112c525be8a18969052625ba4bac67b051125be04c85fb0c02177c4fb898513fa27e433a828892d325b4499c7010f0d245e014801b122e08ac4bd89d503ba277c3cd879512de25ac4ad896912da15a4499871b125e1db44f08645036225924b7c22b0052006c0ee89a112de24cc7f8492181360b2c4904933813615a489c893512660d844c4496f845606ac4ba899712de26724f0c09b012e3e7c09f8eea93bf258c4918991134203742b4893e92f7026c4d785692272064c4ef89b112f61e5c4f689f50e021c6c1ea876d0d221e124efc7950f4226f44af89b70e361db43228601136525ee04d809712c626c449f89a5052e0d547de813f1e11245e481847708da1e6c3ca89ab13aa25ec09e8571122e23cc4eec2af1215245e4ec871b0eda245c4edc0970052006c12b865303c5276604b8a0713b625f24bdc9d912f52756164832105c126ae4ea89aa92f7025c4bd8569128a24c44edc64d04b925ee04b8029003625ec502825704ba19240f149d993b215a44bd82af140927664a282af126127563ca87a1137a25c44db871b0c9a1db24b7c71b0c8a1db249ac37306b624d248bc91701ba25ba4e9c98b1236037449b49d1872a0e7c4e6c9710f4225ca4e5c5fb13d127262fd89b4938318042ef89e6937f11dc2368571135e26ec1c989a09377258c3cd896a933326443cd8998935f26ac4f9879d136126ae3cd87a1137526862fd860113561e6c4f389ed134227a24d5ca0513f627fc4d0c5b11341268e380915e934300a400d9166933f1ba432285db0d8a1daa48fc3d5123d264e376876e931f0f844c0d16302152036466880c92430f0c1a3491f813602642f2c0ff02f10c3619086f305920c320f6c1ed121d0c361ca82e083db11cc01081ed09ea0c3428c8434861b24642f281ed0dfe23bc186899112421b8c38882f1065a262c48f879922ba2672490c919132213d4013847709b21bfc23c80291326248438882ef05e20cb44c5891f0f32265c4ce871b0da21e1433a85ba92431bfc35b86e1123e26643c88997133a0f243c286750bee2652186c4f508e6008418649198dfe) (ReplayFast.packedGroup 6 0x40ec488871103160614476859f11d2026c4ad855711fe20e447c81171f5920e641c89130f1e1454487495b91d2026c04b8f0f027e3f0a388c9110e22248481d847708da240c4b38791065a244c1e4840312b615c447485552069256e0b18959a066165c81a471188da11cc2d484bf087a25644888921207600a400d80990356256c22a82030652088c113911b060e259448785190e2224644bf86e303ca08ac1289145007a25a44b5805501421fb403c896d918a1f924b5cf750e6a3dda4b4ce950e6a3a4a4b3c90f12cb1e6c4814959812e3be2490c3f9124211e42368097122223e44b2896902fa23b44b5835f06c623dc479825704ba076432c87bf121e259c4ac496b91da0fe404d80991f7a05ac7b749699206244423b846d0ae223a42aa836520d1259e04c816b1ebd2566488809b012e3ef41af836311ee23cc12b81cb03b225644774965924223e404d818b030a23a44768365022e3ef24b1c28503fa1a024b0c4db0ad5257e46888a883631e340d8495d8dca24a219dc2c3022e0cea42bc2c306750f8e42b83e2928726bc4dc493f8a7605ac08d493790b60282430c8d110c1249e88e8412922f046c47ed0cf0fd1239604f841110b71fcc4298868908b225446788788f0f216c42e88da83db237442241b1926e23f40d581b11216249c4a1859f125a11dc01385210a0e13644ae883d055a0a44014801b0e021c6c86b831f0cea07b43c38691127e1ba41d8877503ca0d44896807111ca23ec18c8917131d2576493802708ee06c428384d9121606ac2d4859f0052006c35486ab0c8a19344ae87010e3619d43c3893f05e20bfc0f2822092bb06c448581ab128624b441e495785e208824a8c3d10509250e2d4847908e600a400d83290562241435486ab0c8a19340f2822105fe0c1c0f981f708061a2c3a99124926f06c42cf89369283074c1d24937835624b448781b1128224dc0c5890512a124de493801b08da10f420e890b126e267c4a14937924e242c3cb8937087a11cc010831f0cea10da4a0c1b11282142c472493f88f200a416486ed127e1daa4a1c5ff1365250621e8956926f006c236843d083a267c2ff89fc83db1c6c0f6831e924f06c427f8473004224962898434907b23ec41e890e85bf1ba419482c9072a074c16f44cb81e2132a0d8c1b112152456010801b0737044c04342298dfe45820d8c1b1035600a400d891506520ac41cc839507361a8c354864503ca256c114439b836224541ca839b073206ac1588329126e00a400d895d0c8a0794110822903ee044c47b8925128217cc4a1492581ba249c2f9892492bb06c448a81ab05620ca423c84730d560fa44ad8227060e07cc0fb915d0d15256e239846d12ab116c25f494b8226064a49fc6d10c8a16ea48ac915126d24ee27286d0926f06ac496890e92031b1c3b741b1835606c41648323120106c60d581b1125b1bfc1989160861b0f4c34241b1835606c449a8329061a280448f83c908060aac496493593da28043d089b6925b1cbc0d5847908ee11cc23689ed14021e543d0891f12c226dc380871b0ada0ca41e4878508060a940c38685123714c4214852a8fbf0bfc1788226836306c40d587df121e245648187a111f51f7e19483c90562100a0d8c30d035600a400d871306520ac420182ff0362061c298911b0442116c35586450c9a07920d8c71308ee11b42b687df03621dd2389c91522250c360d5802900361bac18685690ede1dd435f871b12361c4c48a8329123e191432682b103ca100c17f8220923f27b43ca8a069237247c0d5471393e2282c889817d0e250c3637581ab061a246c4878701123d246e0d5891b222624a637f891f86621c4248dc1ab06521f7c483c6ff0e211f7e19489f1141628041588403078e1c4e2bf8954861b1bac18681ab0e261dbc3ba871b03611c4e0d586eb061a0ca404d91390fbe1c6c3a8894b0e26241c4d2835d13da0ac448f49078652025c3ca8a070562100c12e83c722b11f7e375830d03561db441a81b1929606c4389c9910f2a26720d8c09b227200a400d87130f2a281c4d482b10c8a19341ae89d903ca06c44fe4713813644e4014801b134a0d74389430d861a26443d0898a861b245438d876d013644e4014801b061a269449f89b106a61c4e4f686450c9a07944f381b112e50c3604d91390052006c3d089ab136e24dc11589350c8a26cc0f281b1836227820f6c6910ed506ae0d5830d03da241c48a871b0fbe258c4f687010bf618044f4871313cd1f7e0f687a1120e0c340d58915136e1c6c3ef491592de24b2483c1ab061a07b44d1891a8403053c76f41ab861a06ac0f689af125225b41e487010656043c3c387890d92080418548478896107241cc3cf12b51f763ee8838861b06ac290830d03d90c7e380871b0f050c36477860511f906ae18f891303da06ac3c789108357239442381ab061a136c0c5915a920b0b241ca832112031bb4170430d91de06ac42381ed0316181447f8513061a263406e893a908f0c7c0f688fb107b1e5c489431f83da06ac18f890b0e361c043c3878305f219d42cf883d0dd2211c4b385f312c9211e3748958907b20f423c84770052009c3b586450b761b4426c850711fa23bc3018904907b144c47e88ef0bfa241a3ecc71b12650c7e18f87d88997132c27b47d983da0eee488879d11f5))) (q (ReplayFast.packedGroup 6 0x1c9c1e78348801705ac458800b016d2376309826d0cdd235e11582bc91ab085410e830a91a3129c03580c4919f0fec88148cd80aa1fa486980b88c17101430548c580be43f2461c09111c92306048897a917f00e448b48bb880a282a451c44311451f4e20287d2916b12844b544cb8dfa132a458c095127d21be04b910c8bd31bec2f44411880a104220ac4050829103e202840e8827101420947098dee1c2227bc6fd09ed1dee37c877a867b0b0c19e411f812a047a08cc0950231047604a811c8237025408d40bb812602ea16ac2c105a902d604980b4817b024c05e40b7812602da04fc091013d028e04880a2814b0244052485d8596276a425c85d1095214e466886e903b233440e47d790a61f5a428c85310a1209e42988269037214c40d480790a6201a3fec8530ff921064688840802f234400b482191a220820cdc8bb033521ae45d886a914b235c45f489b91ae23523e7c8dd0f9d225644d88e2909f226c4274875916a23823e8c8c50fa1207e467881e8f9b233c3e64873919e22c2438c8cf11291ace46186b290df23043594619914a1862232c87308c921b64388464908321bc232483f90ea119240fc86d08c90bb642082ec903b20fc176419b903e066a3e7c81d0335005e3e780168faf1f5c00b47d18fa2005a3e6c7cd002d45de20284430b8600dc8bb519d82a602ac2348134a277012420f4975812e25d287cc09b227525de3818976826f026c09b4133813604ca09cc09b027104ee04d813aa177110c87c40c38132030a859c0992175032e04c80ca8f071c043c1434f85960d3a1a6c2cb06991e2e380878a8f0b1c043c24135813604d2057c097015d02c604b80b08153025c05447898e021e2206ac2cf01a90b8616482e0935b1c0c85945f18e0617c20d1c2cd0345031604c80c4898f026426340ad812e02b2055c0970155031e25480c68d871b0c4d6519b894626f28ccc7b5125906ae3c681aaa32f136c2b64899916a226248bc091027e033448b80a4a32b114c043519390c21f8a278c04f090a13c48c8c5d90845272e2cf89caa31f129423d516b8a7e45aa8c6c4530b3e044c04681912317087410a817302de0c2a4e5c48513954626233846f0ad9461e13b830a916f226c45b5185890a460e2758422a3031de4337517f80921214275917d88b210728bdc3fb00c11f4e01e823d0b961f4a031c0930fc61fdc03b80b7020a05a40c8406180c2018a8bcc3eb04fa0aea031c063061526de04b848d136d20b62de863884e70bb441f88cd105a09ca8bbc41322eb44743195173812e12340b0804501551f9e42987e6a253121404b9128811f08f47f8408d811a00640475171890a13ac027841ca2df11fc2d084c283cf1cf42ae41df83ce007c0ef40c7813201a414080c6a2db133c2a3516b8a7a1b42421c2ed10ba210a4eec7c713ba1f22409c8d1102545a623e841ca2cf08dc77d5165841e01ea8b1c7e30fd723443f55161839e088a8afc04f083d421683f8735210945760a781411e8d42f616590bc911f223c45a8864a2b70ca40cc51598e4a24ca8a6c73d0c69451e018820f0142451687f82a0935700c44d54be997d22f543ca8beaa28743fc14e434b85960f341a5512d8906130a892cac1156a1e5455e512385960d2a88bc7370e7a3e52889c113032d440e08a8196914323344505069832a06441958402941b00645064f6f899a1b4245fc8bf0d653c2601281e0941b00940ee427585da445c13a4a0b807a170c3e94a078ab62816445887a915322a4468887a93f3136c2b94801890a27e23f2c8d1100101f646287e500f701f4000807a93ff098c4c14927a1ee170c49349f993f215aa4fec4eb0ad527ee1ea893293f313c427489f093ef03a4401c8c51005204640888cf10bd0d26165834893eb0ccc18549f188f6188e31186210da1270e22289c28193026406448ad807a22b405049ed8092116420f48ad8fe2226c45690f693d311fc2d184be93cf1ae4362877293cb11fc4f1c5a312a9278612e8b3893bf159c23d49dd8dc21dca4edc721069127662c9855c92d716b44b549d38b5a130a4e8c25d14f1273626d855e909b22d442647f390a61fca4e5c4eb0ad9272602f91069117234444549c3841e01e24e0c0991372006406249bb812e26ea4dfc445096926f604c89bb80be03124dcc48d013226de0b080aa936b00c405049b3896a26c615089af906622024d6c2fb0d9a17c2305c60b082526ae04f87e90fd6233c46888110fc6046c00580789353058c0cc49a788da119c06249a5806201e240bc8b5102d268e035843493431d3c3ad86d0933b0194226843693330a143454997841244124cac9870141264612182b2931f1cf411f81510c6a432c051489192f222424c5c3ef07fe0c2a4c4c2cf059a00b24c3d0cb0c6926161078a56930700c410791029067226c41948e5807a23924bfc027003a123c058497d82ea05dc185497b80720294865863292f3226c4564975891202c233cc04f084119ce33c867308f524ae38083cf125525ce0248459084125c6198822692df0b2419282e0868f0b2c1a3496b8d26130a4b4c7c30a2a1f1a4a1c0770feb1fd446787e0910b250c4d7888513e1259617a82f102f121de43b846492b7218443d4921807a244e05088ff895e23b63f98853110520e62cf8570868f0f341a347119242) (q (ReplayFast.packedGroup 6 0x196e32d846b0cc54d7e33b935d83fa17c29adc1f304414d66076810aa6af1c7438f847aa6ab006401281e4a6a70a0c9a8c17701914d3e24681610ad94bfe01d85c525fd4d3623f934b8b46130a9a4c06b094e441a9a3c065086a142c043513b8f260ee41f24ca3876e0f9264fc47d2275326e1d0896e978b1bb44b74bc199362f145e085f3177d326e64f86010bf6326a64fcca30bee327a9a2c493095a21142c249238f3a0c6c384892307c94d0e85d917710c6117c43e84b0a683125c258888301714cfe30d865e93b314d44ec52ef812605ac29d92ef016d4cf68b587510ad54cee01d823d01414ce634884a90d094cde22f8632a66b125425853338b2212b2998c77919714cbe1ea878aa65b165c256532b89b249aa983c59d260d4ca6308872f0cbd152e2a58630a64f15b42ba85330e5e207c453863490df012c437532588ea1972991c157264315042b6531f88ea15b298ec4e509da49b298dc16125114c6608a810f06154c5e8ef87e0a62b11948788558a4d7198c32e871d24d54c4e48281dea6231f443f6530f88020af2986d1df10f1220e3fe8882904f209c457530b8fce220a984c40103314c1e3ae856aa60b23b404f530392be18ca980c03125ff18cc97ed0cb01414bee47680a0a4070334901493f927e09fc4be83fb042e0aca97cc03901414bde869882e924f101449352f58fee4bce4308410a5e3186c34352ef8ffa21da976c41310ce21a441287e725d706dc0068078a5cb16f43978660a59308c430992e525914ba610182b6a5cf1f9c03c52e592f220fa971c0430b961052970c4fb086927c625289f0a5bf09b405d529b82724a6c09a49618e5e258296ec4a700ca10dc4628434a1c7127487152db90e2222296cc5710ada1bac38e86d08faf1f5c4348412a5af136c20852d58e4e0f3c3c252238082488a969c24d01594b4603792cf8be210ca966c5450a864b2e2e685d30da1211e87884648b6f13ac42341f983f216dc0d152c98b964b1e3098632a58b1ba42ee52c38932207a8c3c0c5230e441a960d26f0149201e4038892a57f0a04141830aa30f0f448c352bd808e017c86d52bb84c6441a95cc7e3256f1fac88152b58fda218c85d52b3839200b2958c53b02354abe2ce856aa55b13ec18552ab8952031294cc48725314aa602784690a8a150c8d38422a54f00940f152a582d202da951c047010d4a86037830aa53f0f341a4529d816e435404f529b879a217294cc5d724114a5e02a8076a52b00f42e19293a4de027a948c5930ab14a3e02280aaa51b123c129804b01614a2e30d918ea513123c12680aea50f216c8d25285900a1fba941c80310294a0611780a0a4ff05ac45f527d893605ac05d527b8952031c4be89bca4f316942b8527789ea179c21d50fd895243f293ac11322f549ce01e822f0b9249c6050926f90b6104a936c61f24d7187436852698cbe11ec39785330abd499e37882e4a4cb033409f88b0a4c707740f085d505c149868b5876309da15d292fd16b0da2187c23d525d8bfe2caa92dc5bd08254966243847aa4af136c2cf856ca4ab13e426c52538936245a928c20300f1493e2219192a48f121c923524da3661fd403a524b8a3a0662918c49b2461492601581e0a48f175c8af5245936a458c4d2524380d6129c468910704ee25f41fd9241822a06628c9c031041a47dc8c989a4a46f122c2ea85cf246d48fe0b880ca882f121c2e685d3082e45ac2b9864108f548f62a186d0a477122c32c92398ec645ac23d5237a2d615c42b68751127548d61e5885ca3bb04fc8ee52098c36091c9045233829a1384461523182d602da8c2c04f0bae4612917c4a9137546ee0b491baa3db01248f6522d8eae1b42915c75d0cb148a6243844d0bae44ea913c5c908254896024811323d9488e2708410a443093488a521f8b561f2a90ec04f0bae108a90dc7cb0f92486638d878aa42f0f3c393878aa42b16c42f852138f4e1dba908c46708e21972907c17102cd483606280670615482e30d92098d2219728d9c49d2365481e2de865ca40b083c221807923261042901c53b10ee206c08d52018c3e18748ffc4e709de1b428fec5370239434608890d0a3f71fcc04f51f989f6040a8fbc5c90886104a0d6c1ad082547d62298088a3e71bac3b751d1a3a2479a8f8c04b048a02a28dbc041236d47be26880d4a3db11348f5c065010d47a622590b6a3cf03340a1811a86971cac1a551e58616478e07c80fd005947860b4885f23bf434c05b51dd819a046a8edc1730272476642e8838a30701342469182a3af1bbc27951d58e6a18e28e9c6290abd18b627080410c5a18ac2af888f2349474640891a4a39f008c04351cd81c2157a8e5c6ef0bb947262de84db0845471e032802ca38b1cd431a51c38a0a10d28e0d193082546fe25489c0a37b044c04651bb84c6030a8dcc061010943ee41990faa36f18cc88e91a4a36b122402680aaa367015487151b18802063a8d7c401032d46b629a8876a357067401648df9096237a8d4c14d0145469e2e885d90da146962708414a3471b8c2d885dca3430124032844d0111467e29b80cd023945ee0238219010944361f5917aa20700c404f50fd84fe441a505c53b117d276e02a80b692f708dc4da496b894a10d249fc27f0952032248bc0550171239625380c891c7028400080b891c3) (ReplayFast.packedGroup 6 0x53a627d94e78bde0c2aa72d1b304da4bda9fbd0d327ed50d624d9434a5ef4bdc14d54e38a7616542c340b1809602c2a70c4450961537e025824f015902c612780b0a9bb4c2c25a54db894e01ac468843502d213d42c354d98b5212faa6bc32505b952560358881292a22dc231866a8cdf19bc05c54d580ca0222a69c4f508752816502855ca9a309fc9a454cf80aa04140b49317a62e01daa66c27b2631532e02a8031096221ec43c887d0fd6434c4b69103016e01dc09e94c982d204140c954c7866608a2784c0191e1119be3fd88b70cdd5316012912f086d530e24f84512983019421b54bf95da181452e546d893e51b2a5ec1050b1e065aa5dc4452973125c02a84b1261601e2a5bc445296b12c498589a4a967017c26354b1808a4322a57c26d2202028aa56c7f729571fac9b649a987ea26a2a54c15f049202a2a53c0cf02de04d2a52c32305b9528e0af80a8a943084c0ce81dca93f051c08d549da1e6028aa4dc219057952662ea85cf0da1181e38389190c1a181c10185bd03bd525e9b8936ca92b129c4408879116e21c42c4858502d213d4065843b04c6179c338549382fe2342a48c591092612caa47c493096152361fc83f50d514c962349324a9171cf43098986a65b1254911895b265952261cc8774a90f12a403585eb086d521609e9292a907125425954818b52444a8afc47d22bd51fe30d848b22b211eaa3ec43f279a4faaa3dc48f04aa02baa2ec48310dd4d1e22d8045093e4d1ca2e5479806e11042085477807a1042a3ac47f0b3612f2a39c97d032d464e2218055232551c624584750c7a15caa37c49f0b3651b622784bea8d708dc05054698b9a174c8b5856aa32f04f48cb5463a176170ca3154678822223c2ac5465818a065c03380691315518e43389790c6151862d384c4a8bf1ae4279545d890625528fdc55d23f6224aa2dc0d309b151663af865a87e30fc410b82bca60f122c9835457862a1c22a2ac483251d4a8603692a0a8a7122420e532182b64c82a28c305044d513e00587e8a89b0514005544b809a108aa05c883096523fe43f84ae84eb23fc04f405980b209d24edc055092e276c3fa940a96ab01ac5a9c4a708692d465a88b53081a2d52a24ca33288f28bc3008a1ca88b112c20d5443888212ba953c019254d51062428422a87f125ca1c529f82724a7c09a51f7808647daa1ec02b03c550ee1aa8a8ea87310fc2585437892e12baa1ac16b13b550ce0a5809ea86308e40524a29945228ac2068a2ea85f2b1c569840d15cd50b625180c4a85712340b080ae8daf1b5c384542987aa1e22a13d4271ea6170c7ac54278b9217147c25425a34e5082a11ca9915760d4c5545421809e108aa0fc36d06e60d846294bf397e650745988353166950765f9835706ba2fd2a0ac23f2829506e123933ea7bf015498b807897fb033401c93df02392fce5998bf306d22ff268ecd1d02d6345a9fec233227e40da9fcc2cb05924ff29ebd41b27f24f5aa0dd419227e3be2a0cd06b1e21505e0b183aaa8273004a098f03282b08e47fc5413980208ec11f8ee69803504c6058bfb06a63002a09d41317fa0d7c5fa541386b20dac5f95411846a08c47f8540f81ea05e207bc0f701e600b2a06c95b095d502e220803700ed502601e80a0a80f125c05c5405892e250e02a89430171500e21f844519f550066a4805519dd4ffe0b187610add4ff60b183f90ec20ea29fdc20917b54fe611b906aa7ef21e425853f590f212ca005d0cf21a6126c00553f3902e21fa9f8c7eb10f612c29f7c20927db0b4c0de53eb8b8610fc20953e98d1a4cfa9f3c811023520564118814a7cb104c87281bca52700f494953e381f600b29f0c5eb08754f7e40b87ef01494f7638187010d154f6e37982e29fff08fc11e8ffea0d74f648358239200d4f66119822f201d4f5e9e48f1b27ab08b477953d381f200b21f3c055016907ae14a81eb07cd4f4624b80baa79f125c25853cd92b612c29d8c4b100824daa9d7d3b1275d4f2e10782091cf54f2611b8231046a3baa9e3c47508d21a3432c47dd8fba236a5b6c5fb16d94f160f688d2a78700f449b8410a7831c0c3808680a77f00d49dec05500f14eee0a280a2a773111402a9340a40b00dc90253b7880a052c4615343828240fa663c441268531ce2e185c51b49318e6638c7306be318a9dad27d2767433445853b1a7622f8c3018cc4a76318142ff8bdaa75f2f0c64e860119494eb62148530a757128434984bca753184c24a881ea74f01548ef87e88b1705a427a858aa74b011404353a3829a4db4879855aa74321ec4309222a73f14d42498840a73b10049cdc11303314e6628184348aeb125c4ed456f8ade11a42ba539787a20a1a9cac48301554dbe3f590d326de027a9c9c04525a54e4625184bea71f1de42c4538d82ca0924057538b865e08924c3c98701494e261fa82b8a70f055c87c5385a33e03a41af855ea7071cf42af51e78a6e479a9c0c4a913794dfe447855e90a32144449537d8b560fe40cc537b9036224a9bcc41126ef223c2ad537582e203129b9c17123354dc647684b2a3b7476c09a536f800202da9b6c039029a027a9b5c95b08214da60a39367807a027a9b2c405007a13840a6809f0fd21fb43f7881f10c643c49b1d1d308294b4e24792d2939312a44e453618a2210d2331c91903b9)))) (q (q (ReplayFast.packedGroup 6 0x186c6ec847501ca0b9c3b4848b2b2a27e2acbc0e5007a092c17387692b3611c430d8dd92b3a196c2de837b2b2d5676acd861b1bb211d4072876909161a744fccdc7087e562c43d87eb10c24d9ca3b813d13f1566e07287690916092c01e86610cbe16f434e86912b333764acbd58f1b8d560eac18db4a62300f420282c7058a1f34988885f027a27e420a555d80aa110c3eb4d6d892e557266cc2bf1ada3364a4c4b098b7a563a560cb0715821e74584555d887e275e4fb84b09017122c4eb46b187ea0af2072cdbb007a101404982c7058a202c11980a10fd21f34ac4880b1b7600f411980a101ca122c3588d71013615049458dd90fd621ecac5955c9017202c6da557f85c2077aa8dc3dd06f903964058dbb0d6255b401e840501260b1c1628def046602843f487eb0f9a21ec02a8d0301ca10f422893cf1c2d202e40582e709161ac401e840501260b1c1628cf11ae20154221809b0a821f3494587e910be21e46ec9197266a168c6e3480b807a202c11582472a3636ec412957f1b3155be2a0918eaabb55e46e3555584723662a27d10d0331202e173848b1b761ac415f880b21b6513c6ec861b0d221294a0d920b27821d8c2e7916b2516026c6b8544f99ba562c6e350db80ca114486d4cdd807a21ec3f5943293ef256c209480b9b7636642e4880a9137127caaa480b807a08e4ab780a08d631abc0a28dba8d5f513c9b3411991fa04621bdc4512aa90bae11585bd0cc10396acc80652ada337403880e51ae20554173848b2b2d0b9eab68dce81cb189cab6803d05d60b9c16386b10d5e0b0c160837b101637f40728dee9017122c2cf89f70e7f15040ab857086f700f417582e7058e1ac435782c3058235dc6be80e5a866052c11987f10fda213c401837b06fe03941ee810b0e7e226c40549f7807a0b0c160872f13ee35dc6be884da866052c119884c93ef167c245854102ae15b426d89f719c3052c6dd4cdd85860b04089917b011a087466e843f15222a8c1c482dc99bb0b0466e835102960b745114cdd857e33746708d891bfa044c1fa808d2316063a66eccdd2aea35f266ec2bf0b3e044caae89a919b955762a08157294e167c089957b2ab9495e2a09256ab3356546e355978a821da441c49f7807a0b1c16089f726cd5656ab695791b9d564e1e2828cab231da4ab0556f8fe22094ab7558f887e104cac6c95b2669562e21f9334ab13015467845878a6a161aac1c093058e0b14ac155878a6a16443339491108b21142c455858b264e3aac1c7d10ff2438aac0c5a929f955fe01e82c50582172411c81baaafb0fcc0cc5369828e4da447e82c7058647f2988c2c7058a00f49889366861b0c343405513808e544aabdc17307d60652abcc49f13c955de2d889acaaeb167cab9c113135155b601e82c705824db4270956ca50f00f4943936caae3165c259556f858a0b0401d81baaadb05344fbc9f70fd9465ea3b919726cd55ae20288c2aad312244374975809a25d264fc457193d559e16282c1007606caab2c53f2595558e23f859b272155862a0815d0ae5557e0aa833f02e604caaaec8d50119556e12a80acaab314d49d1555791261fcc9b6546f88fe51baaaac4810d3a130286dc04721b5554e34b877aaaa3466c9cb94b2a20b09b4882554f90b646a21cdc05f0735553643088b2aa97529c1855549893e10d29dac0cd04da4ed2aa3c2592229551609a846f0189550e2e18412a1cf1204873554180aa018a999c493266554fe11b88ba91bf110c10788df21752c3e0718b0eaa7b1114565553b893e54e622484c0aa6f115485b5535801a06da974c26325d154ce27f8432aa6316f420d552f8a82055c4e5552d8a6a157a47fc55b092643c447f521d890e48728bec04922f94c861068445006a52e22dbc4850b6d0d2e2469320826304c41a5552b81ba01ea973c04d09d6514a961c49b016d237e97388688ef716a426247198a6a4b0a344c05f21f90e361c69234877f0efc38c833911be1dea341c68908e21a0a8d5c06f235554a60a6814b1d35549e2f084870bb9549620c85db091613ca89dc78912560f241d547878e2a1e1c89d47438e2e1d0aa91c13f02863cc2a90c6f312dd547e465870892c711e4239809912c60a224c0c0ed06322604651551d8b52130aa8dc7f101410c6e18d86d506b21c5c1f287878f0e1d0236cc6d905a9546619095178dda4522a8ac23d1fe9515e36c9456aa2708640f0551187a61e22a87c3cb069d54361e58686a74f4e9c881466f893a19ba0f4c1e91039542e441927c92471b544915509887a4f0aa4fc537293e23f40514a018ec215c248fc91f14014ae60188055257201e2a0dc6912835017619186f103a60b8a02dc05b00ba2072a83c32705c1541619386e7229121361bf884d0fdd540e23c846d048e197a4f9c9330d01273e34b934c927b24f44f98557139d252604d809712912f1600587ff01c925260c4894902cd275e3b4865e929311dc236832502c60b845e286f30ad524f649e85530aaa275a49ec93d0aa22522a80c86310d953fe481802ca33b05c40a9919d0156008c4d354fd889e1312a7dc6e3125153e62ff8aeca9ef0f7439c87a4a9eb011c16b821b03b953ce02294a2a9e30a6c18b829ca10342041198f22a9df0594058528180764a02a5bc49700aa083ca5b54ed8ece1b42a75c06b0059) (q (ReplayFast.packedGroup 6 0x4e2033c0672ab5047642e813881cb168c8734067858a019c115803d01421fc442780e51b761cbc16182c127e50396033822b007a028416387e9219e0b9c24582c319c2039408e8d7081cb055c072437d8b2a12ba162c2e70ed2019c245822b05860b146b8853b17f90b1601e840501220b1416380a10fd21f34029854102ba55842b884db278610f427f8b5281cb150441c406781ca019c6a6411982ae05c487c80230189019e1be84a313fe4d34347869900ce33646da82c7058600f468180c502d205c40bb87891aee35f41198145023202826bec0672aaa380cace90469aef35f46cb8d95046656724ffc37d0946340c062817113fd340e66c82c7058a00f4202809100a61f443f68d0299b30df424084a300ce0b1c16182c5007a101404882e70b461da40b189e90ade15c421e84db099e11d429985410a7e10449e1866110be433c3e68053018a05a408f8d77045e33629b4c43d247b16a49c84dfd8ed212040ae85410b3615c26f7c6f112dd373e2a2923c93ff35c49b48dce86fb0df46e3843f007a21362de837f8826218c43e948e86fb019cacc89ff1b6a122c161803d109a36ec11980a10fe2213c1be86610c3e0d34536437d84660b0c160872f0eba0dfc1be814507ba365a426c9ff0a82055c245884d0132167c2b8863d094e11ea681c067007a555405049ffab32019c6f7956d058e0b0c01e8dfd046602843f490cf13fe36240a2811d8a7604724ffc03d080a024416282c71bfa08cc05087e90f9a014c3f8884f05860b040b8814b06fe1cbc07e89bd019627fc681559985ce122c3b481630cc211d441c555d8822256e4ad84b49bdf55b46f7551b88d211d43304de18fd6336e43d9490909b019c32d872f19b63784ab6884c9bc3196c397806705860b0401e875d2aaa02843f8884f1b6a36eca8d8de0aaab36d41198dba909b0b0c160803d1bfa21346f753f382960dfa66dd56d0cb61da46e74b09a1e22762033c0e51a9a019c9a449a7a6e2027a1bdc4f90da1019e1bd80670d361a74348803d054e09ec6ec8dc71612336c6ec8495007a077c78489192b1e269c07e80c502d205c49f949a7858621744d34cdb85860b042058dbb2aaa29b45358a4d06925414a8c8a7b0c0229da1bdd34900ce1a6c34e8691054e09dc13d82a9007a55741bd49a7ab32294a1bdc2c30582336c4d3837b2b35269e15f815502e24c640c7437b869e35c4394872126d219842458dce85bf0b5c0ef40fd88ce11c433040bf88de04d2033c0bf00ce0adc15c832901fa119c23892110cbe0b7c1bd83c310b90dee16182c1151903f615f80c9220e0f1c07e806919b60c2a033c0bf057e09dc13d837b057a0fec4d3885d00cd45263789148934f0b0c554437b86f6269c13d8277017e5692033c06706915696160840b2b4a074c54c55a585860b04112951906460d2454649a7817e56ac32d40678d7e1ca44be830b0cbe019c4d3553b874e05541a755198d6e1b142f0520d869e0e92060c97d241902fe9a486b106f60afc99c951904ee54ec468827b04ee02fc06095a4aa770fd4ad482bcaa330dec32d953b2a320ae413b827b2b52085c46882bf017e0304ad18175218210eaad5c2c304f62174554533984fe12a430d933921fa1a1c15b82b9019203f41ea83292181569610b95a4ab530b0411283231531546616182c12a31569e2728572ab4b0afc90a843b2b471c1407f830aab3f1d7c3ec55978b92563a8c0c49923014fce16382c31bc235c421f85950a76047c9f984aca7a7017c04c88d501064f4a4fcc3fb05790deeaad89f909460dea4fcc9f92b2e371cac5887b0fd653bc6dd559d8ef229faacdcaa7151a294c48c95998c022aaaacbc6891bb156563bc8b0293f3565434e869105ce1da4acb848b007a27e4aae866093f3122c23a89f8ab2f56543488dd8ab2b0b9c01e87690cb616f4245865f08e24cfc1bd9598ab13044c0c755878826560e4ad9332aabb16f4acc555b81ca3532a9dc2c305820af4a8cc387072a2a32a4fc45f2b0d1e1e3c98786a91708fca4553ef807e4fba0f5c31703d54bbe24d92ee918b011446251d18082474289dc31f2275238e24b88e2a83f051ca4f431b8f3a0c6aa0ed41f283949fe29d927e97fb04fc5fe52ff847a4bfa316c4630c59263e048898e93a7120c4e9493d827a24f2a77c04128654eee11f93baa7fb0d449fe4fff846e3ffa89fc237227d023e11f808ea7b308dc9ec533984fe4ce2919c4052465066e162819a8f9f0b143e751a580824692a50c48f2ab51b6623e953a862b0c5436c5453808e52829f0c4a527c14ffe2d293fea71b12349c6544b890602ba9a9c4a926a5467e0a1919ea2eb45d420953db891a53ba988c3952a31438602694529c2f1224a254d6d864a4f6a64dc6ed19351f5e238865e81cb00f42028093058e0b1487080e50456028467887e900aa1f32072d0e101ca00f420287d705ce122c3b48cf100aa560c6ec861b267e198434785bd1ad91f5e87080e52ada00f404995950b7a1f5c70b87692b3611d4ac493109c2f101404982c7058a557468147d7880a024c16382c50902122c70b8d03087e01543eb5595aada373c07287692b3a196a870c0e5007a565caca822b04a202843f88825058a36d48708d98ab2b567c2de95951adb00f46b68dc6ab43256c9e7559f81ca0b9c3b4848b0cc2) (ReplayFast.packedGroup 6 0x8bc7fc53278b96474629b91d0a5af012ca5152c980d6129c21b8e27a69207f49cb411f823e389c21e950107325702917c04707354676917919ca1f712644274e2791a2047c71381711f65389e0b48e032a0257dc025802f012a57e408f8e2721f64b5c80e90a30a764b2296bc59f25ad43ee20290faa5af50ac1158161091a415c04a84050c261264427932710be4b5a713c11f20a6540408f8dcd1b92389a87dd00320f2126487d52c989324b22afbd501023e57dc4dc9052abf3047c82a55458932213cb0a4843820e210aa80ceff023f10fc08f54d3ac464dec8f34d358c2619b2448c8910c710e66022839a823f34d41cc811ea1f7025429d86132a010e66af383989be7146c0cc43999be60e6487d522f803200740b881532a890e666f9922f0096006424984b110f62184a3c84db2856167c0b0918904b215bc062910727fe0e640bb86a703320a1c565850f03fa10ea917cdf3137243ee24984b110f221c482d859100d6129c4689349272e05a40fe94d30b0d389e0639353095248ba6f9d5e7018e4d4c25495f900320314883816902e2098c87d8df51be63f1498c80c11c06389c83d50fb9e3658dc24984b121f62202b1bc22b2856416ab11c53709c2050c2ad55f99e3626e482d411f9a6a047c73f8d911a6945d62ef8af4823f047cb118d9122ea3644202919d137257e2b11ce891b230114b11411f9b22047cb1b804b2c72047c0639353095233dc679922ea947093ca5156379372364408f96369b233644744517580963a2c8ba8e6eabf33a1c99988791d1657e472f56399d0e4ccc43d886121de39bab1bcf1b1d0d48be06093191c4d2efe1048bbe9ba708d439e8638823f01148ce9173245e05a408f8dd31c0635d208fc045233a45cc08f8f1b1f69047e917816922e6047c7018dd0823f14ec917817502d22724131805f26a6044c0228085040645ccae98e030b863fdc06690ef0462219c42f8979106620943ea90cf0c720a649f7860f023e0ecc49156358a364622713c9b92856167c0b0804b03320fcc12c4d91808a45cc8ce922f02d23644b1b8dd72c6936466c88e031c4d58d6917817502d24d4c02f8113008a02148ce91732ba658d47d35637abba218c82d887d266558d670190249a6b10fc69a56338a7621044594d359a6a3be2a80d50121dd58c62cb84b4ac5f1cf40a4855cac5b24cc3454d359a6a3c0caf3c4932c2534d669a8e369e6f548417086ed0add34d679b8d352c4a170c20585df2bce12a44de816902e23c04b15ce031da958a61e284029e6f34d4b128f3704c24f2469a840b0bbe589e2e18a76a6631bfc2974f378b3e044c0b1819907f2589469a840b0bbe1aacaf84d359a6a3cc478dc5912bc534d6b128d3504c23bcc78d822d08160b4c2ef82090b922fe4a528b909a6b167c0898d331a6a058c0c8819902ee0fe41f98f3924f6165479b86a70f124cc2b12c0472c47114c1cd5621878a0a1ab0fc6130e315876397856eac370f243c456198e6e18e2b0bd6131cfd585642f90baac2700dca3e56118e520d32b07c5ef08755836249947cac171f8c43091f6ac13067c2dd56078e723222afcc0952bf1581643d88612bb9580e3098634ac03184c74555ff8056079206cc0d90f9927fe04a89feabfb2184a3c55fb924e184c82b55f98a6e4ea2afbc1691c0545d63099174abeb219caf9c9790c71480e04a9202abe3170c57a55ef8b96573a8bac0430b9608c48ba55ed85920b340f155eb8a42146c2b555e98c2640e2af3c6a515e957962e18638abc70104aaec4e12ab902b6022848d251e02b40b28258abc312c4aefc9af053557760219226abb7180457f55d995fe575e2fd8afcabab0b2416686bd0d9a176c0f155d38436084c18555d181ea0c2aae7c61322e95736104860aab970f2c14355c980560772ae3c28311c9571624995c3808251f2aadc4a72ab5453611a914cab83110c74255bf84c64d22adcd5b90c714b2620292c8ab7b4ea443c55bb819e04ea31bc9790c6d56e6150895f106156de2a08136ab6b1674ad7484f812a213aab7c5cb046218ca9cbc8d1272e4d2296ec48d2add23160358437086a4b74462804704b556cead7856d0ece45aaad6c4432b5956c6ad7875922d556be2b8856f09da45aaad6c43f1d0956ae13d80c9078e0ae2959c1db2565492600e9248ab530b2416681e4a4a3014c9288f08ab4b08e47fa559da1e60292acdc537028e1572accc3f5075d55b623484750cbd461e0349186aac301ac4688175230d556e381870500d610eaaaac171026d51c6a38814502a23f92a38cfcf028e42229f9c48b0cb651c4330537789c24ddc91153d388a6020a8ecc1710a82055c87c81370046497c8ec53398b2a3fb297dc0a510b61042041c1130105365e6cb8ffaa4bf09ec0bb80c28107020c0464e03a44620448f34dbb8b2a417a6cbc2392089365613f93530c3612a4348868726720ae43648401126535f6aa792229aef00f46b8d2fb09613536381843a81074d2413d88d1094e1a2402f821d1a9a020c21b84350d8603fc8604d4d843a4d2413d827711a2129c344805f0132262496e95a308761c0c89793d29a07092c4054ce18916497a66cc48b0cb211d42b547d788ce1f5a5a9c495095927fe249884f8a76207a173c1df26aa0a9c88342c7842e0b7a162c2c905960eb2160c2cf0596))) (q (ReplayFast.packedGroup 6 0x2ff65fe8f4aab37165cacd5691847a08fc7a855bdab7a4cd2b47c5bd09b65a3692481df2d160e2c09c568b8b3e58fa979c58f286d018e26d92f300c55a0616482cb074959c624b93cf110602eab37c4630ab159ae39b8b00823b007408e55f58b9657d487756698e6e052c4c35663936a458c94b54f584c60aca938c3f52cd1152e2de927080ef189c205840100ee152c21e96852cc608ac11e823f0b8610fc81f85ab022606648d794f5135205540b4901d23a23e8ab31c54b00ee5a2c21e9685080200f4b1a85c3087e16ac0898199235e04f405287f10fda20944318113007a105426d8529011a087410a82032cc206f48d282d3207e26a482956619b52568c93f81731f4558d621e9573843246f22a7c6ff0e021f222a5c54b00ee116cb42454b8a9e1a54b30854b2c6a55cab30c54f0d2a01dc313840b0a9655cc115823f2cfa40fc08994f4abf71b042ed54f584321004159804722f6009478481dd29ea0b2437885ab0bb646bc36083d100c155ce01e95fb2a9f125c6b8454b8a9e553c11f8f6500ee170c34a803d012210149f5886710be218c4bc887d1ec2152c2d29572aca753d4b35554faa9e153aae7c5c32b9d553e34a803d0b86573c7b5454f8a9e553c45d9635847a59f47fa554f8a9e599401e86270a9e102ca13841310d21fcc20080a52a9e58d42d28d7d1f1558d609e81991afa052c7c5903f0ec25a02aa7c03d0c4e102ca13841310d21fcc052813d10c621f443389790802249c31c845f0e5e12b42c7855503325a047b3454f80ee100401e949b0456090c2a7967d207e170c20988690fe647860a580a48a9f3d9420080770432526c121822b007a170cae7841310ce21a443189790fe621f405289270c72117c2568f611ed6163c1b2837122f259c46354077abf25a2c03b954f0a9d22b630988ac8a9f10042a7869f0b5a02d4b3b8d7d2d0a16b434f8401007a170c209886710d225e43f99634816b598411582bd0572080c13180b48a9f00f42e1841310ce25e4b2986950a9e39dcb468eac8a9f00f420988690fe6219c4bc885f0122101402a89b50fa64a4c115823f20424784309849d203a207c2a78630aca7594c01e85c3082621a43f387f310be434c2008055136a01e411582030c1f0ad4131925280ef5a2cafc860f0d3e3a14221869f1d0a00f42e1841310d21f9c42f90d300aa01dc94a8105027a015434a869f080216ac0c981692cc602da307d5f90c1e553e21e84432d0a3a12a74c03d25f921b625287cb0f8e1c3c3bf92a1086a53a421b460fad16170c200803d0826219c43189790faa5a442d6966f2a9e08ac15e968f0406183c745822b057a084410b82b90122101413e8cf719e60c2c24d853510da1c1c09e862c8e0f1c1c0cc554f807a553c209566f8b5a170c01e841310ce1f544bc84012d2608ac11f82bd2d1e080cb37860f1d665a1c74f5693ad0a16b42e1803d082621a43f9886712f210044da9635814a04f40cc966f21ee184cb1a8eb2acdf59bc7435691abf25a2c2e1803d082621a43f3885f21a6100445d822b1d0a00f402a807904060ad4131849b01715a3e2e1803d082621a43f3885f21a6015403b929500f2041409e820303260f9c15a5681ad0215ba05ac0552572269409e87e1032a434c05a5661807a26d402a87e90fda434c4b6807700f204141019660ad1b08f4a80470781ea0652307c6130c1e18c4383872f0f955a2eafc8f652d13113cb425687ad0a16b49ff851b13515a1634f9460ac6b58d48b756838c2645dab40c51d0f9559fe387830aacfb00f4b3dc49728f959e61b58a6a96a71f4c7a6454bacf23dac3098b530a964ea2b3cd3351f2559de11e8e6eaceb373c09d567389b64dae9b584b0ace3217447087c6acdf11fc45a566d82d20652b35d0d1237159a612182bca9170544a455667a65e064ab32c23d1e99598e24e9056a3c31694200903f2042058c3b093ff2b32127426d8d6d082247840c951df82d2477ab30c19705760f9e0b4826307cd46de0b48192a32f1fac4309196816b05a405a49fba31e1a1c29f89fa8df700f40a684e1236e1bec8d453638ad624ee276893a8df7118c3f790f10fda218c9b1466b8df21bec335565f8a8205742b8565d89c23acab2dc13f013d59664769102acaf05c40ca5655892a35c2b29c7d31ced540630990f6823f540408f9032aca316ac3e350fba1f63ecaadbc1572b6d4e0e2708535270523161fc81550325047e08f803d2a02231482a946b0fda218c85d8e84870f0f0c1c3885cac9f055c2a09554ac9b053439a8986ac97282c7ed40d981b201da462d50108a648bc468817102260234253805f086e07dc11082ef0816177c4688169094e047c462964b046e589ab25cfdd2946282ab24c25b14ed591e0cf802c8a73185c29c881eac8b18045b45501887e54022bbc613012202843f887e90fd622dc9d4887b0cd615dc25956438b3e0642b20c2d706694406880946a9a6b125469a5501823e5404afc9036aa03047ca9f9500ac7f058c2b75501aa02047c744820f291e21ec95b887b10fa21844b6947701be01eab1ec321061558ee287843aaa03047ca80963b08a648bc04e840b0bbe170c12d8c0f047a3fbab1dd501206d58e63f688632bb9540608f953f023e114c917809d2a0158de43d9438abf3124cafbc03d28f9540612d8a712947) (q (ReplayFast.packedGroup 6 0x23440b885c30826217cac790fa8d1301dc344843d01061a2403b8991088625824c8c0771322128c344843d13d2110cae08e868d1330144c880770d12116c95e4689932201dc60294b304c64dcc3448627007a102c20285df190a30642e1841310ce21a44bc87f3014a04f46138638990b024411e86fb1f36184c6424c0580ee534403b8991094600f460294e92c66170c209886712f218e439b95530e6e09dc13d8ddf1bb6411406083f504860b5caf85633a9d23062aa9c4c7019201a46ef8ddb208a554c4be55f18e5e1cd41d7816320b9554e10b862ca9d308fc1158c0500ee2644251955b269201ac13b94e91bb64114ab082c7242a55362278436a9d301dc9a48263007a184c2e1841310ce22dc8c04c85893258cc8c04c05980a264401e8c190b86104c433886912f21fcc31c80a50e6e5a4c8224c278e6e1e3482283f5190a0a8cb4a4c05847a01dc9a486fb1cde098c30991812a9a42ea4c8c991087a1e3403b8627094e4d24035843704fe25dc35095f093232644afc9057180a306601e95ce980b57e403b822b047a30140638dcd1fea372449f4c05abf208fc81f83f5047a08ac3c680770c4e1a8415c82bd04ee09ec7fa8dc91b9a085c25380c09323534403b4961a69209fc74548ad84860b1a41fc88126691bee11e8ffa8c5b0fd44c840778c5a10f4613955300ee59942e186fa80ef309c41f966500ee51bc45690ac90b746a442d91a4907f309cb32862d087a00f42d484c50d2e2584ab98c0518321cd42e184430c7222ac457897910c61fcc20a80a50a9a597404884050c2620fc24e966098333014316843d12c255cc2218e86980b51bc6134961acca53a4316843d2cca309c2d484c50c4e102c2ef803d12c2044c8de82ad0562066409e80a50fe225e42e18c0518321e7c31c49618c5a10f4b328c270b52131434b8961088622b47594961807a11fc4f4846f2cee04f405287f10fda25e443185c3082a258431c54e98e6a53a2b3bc46f22221cbca74d4e92bc9598672c95c11ca92c2658487eeac33126c40f55c1893259daa80c7352c054fb62218eae984f5a64613862d087a55ccae04c5f84860ad2613d5012cca18b421e80770c4e102cb4c85df0b865a7cb4e8c272046388c7578f8f022608742528065086a10dc04384fb003a49fc8608fe107d605ccaaf8197270e40fc16e84ff214a0b4c2708c5e984f5a7c10196990b86599401e96a1207e309cb0c88ab10464fb2b0cd619207d309eb4f969b043a0854b4c85c30c4e102c2ef95012cca18b4b3082ab0562309ab50d69f2d36087410a81132d32170ca8096650c5a00f41fa96612d424b8c433886912f21fcc31c80a50e6a04f40cc859f20a55a8631696652a025a64b4d969f042a08741fa96610406170c01e84db2d4222ac45788230fe606f407180a4ad435994b4c85c30c721cbc39a968b20a5598608985c3087a3d542528065086a598437d81970b3e4072b4fc62d087a46f4b4d52fda5fa18e2b4dd6992b8357043165669855a2bd2a80c62d087a5a6cb4c95012ae6110c7565501ad325a6c316843d00ee5a74ab98eaf2d365a6403b86270d425a743099665007a59a4a8083f50486229c15c887304c64602b4ec4430c595a6eb4c90572d3259943098ff50b9653a43195699887e18b2b34c613207e59a475755f3abe61fc2b32c62d087a5a64aa996990c5a110c21e80772cca55cc7458e4d1d1a1274a3796771d0d5996b4c862d088608f403b8ffb1cde3ff4b32849d2af259dc7fb56998c5a10fc11e843d1fea55ccae0527580ca49d2232c46521e2157ab4bc065087159de39a8613012210142c985350e324c54453840d16a5594e363876a8ecf1d543b3916b0da2139427c918909b2008c21a55fbacee08f42208ff48c5b18b445d4fab84323c2493a49a589b61cbcb45462d80ee00f40488405047e5a644d290470b86104c433885f10c625e443e93cf207e18b482085a308fe273c8228613093a2d4c40f872f0a6615ac88884db027a230a4d2cfab00ee2694b4c95fb007a170c20988690fce217c869886712f20fd411583e72ca6436c2e18e8d0c5a3a1ab29d6970e5e2d4c4e790db1d1557ee01e85c30826218c43e93cf10ce25e41fa822b0c4e102c6e690591b9218b482981632ca60864a4d82b30d4209e413e95fb21a200948bd5653807a170c209886310fa4f3c43487e710be434c7428055252e04142cf819302d24b0aafdc0470432544c0ee82c905b657ec02382192ca55a6611f8f6100ee3db401e85c30826219c4bc822b2bf23d943168f6702c65a62316c735029a18b2b4cd6970e5e2d4c4e78f6aad2f0fd42d1819508fe0eacb2f83cd0b461c1c0bc8194a223168c23f857096a7184c31849a580ee2d4c4d288ba990b18e4642872f0f3a1e4c8888cc9123224ac1d456958e5e3014acc879d123230a2b49c6390e5e1cd409f905d0b4611fcb2f8fb8934b26941fa808e934b26940474fab827a4a524d2d67d0b8608f4313840b0bbe26947fa869715e92696949813d0c4e102c2ef8ac9007a104c4338979134a5a4c8169233027e184c8148fab0c62168c23f872f2cbd5a4e4d28ab715ea12ec57381990f3e1e8457c94c715ed269631386a115e90f9e02a9297134a0414101818f07ce0aca98bc055262d1a0e38086829e9714d42ac462d8c5a18c24e7c4a1139d) (ReplayFast.packedGroup 6 0x3cde1928f36a2af455c3f655978d36565ab15c69b263b16743ae848b19b24c7432c49cf8916273aaf7c87b2885559629e9564ab2f1d7432d558d8dda0b92ac4d11f20990e6e02484590735554e0248988aa9305c4062846f0275550e0a29431807650c2a95c1691415227640d889ca9db3fcc11e8efca99f17148434b6996d22ca40d78b4490531714414544f847a3fcaa0ad03d04723fca0ddc2d30375501645492c6a6f314d49bc53f3ab1a43ba9b9c0432bdd4c5e6918d2106154bd60238c26a35f010cacb515790c6105286dd62b1e65422ea6b808ca10f30945c885fb18513f2e09f8fcaa01f116cab146fb82e21bea7e6c1130b5646ba480c6bb12013a76382852a9cc7167c65c4e01880216940cc4d0b807a1fac430809f0826104409e93f2994316743ae87c6959304ec09a81550691273e3b4965e905308f43f1c61311811f3e3aa94ec8c0f4a1c6e843e78d7e455a0f7d633207d06e61b58b3a811f4dc40504063811e018a0aec5c910b5036e2e491d08177329465085fb178502d60a5813f1cc5005e00b80b528de01dc05d40b5a6e6005c03b80b520a902ee6be905a816b00f4aa74063a82a410a00bc0170456018c94985bd0b9248cc05a81132d42172480740b58b7a01dc7d580b480c74dcc00b8077027a48cc0a58063017640fcabc90868177005c9b9813d0296018c9198077017655d486d90a08177005c9b9813d0296018c91980770816177c05d90252142172456440bbaaea005a031d233045601dc05d80470432309c03190871c02167c089944f22f502ee03b9043246601dcad095dd016b55d4812406384320fd431682632ce205a4ac4401783724dcc03b801700c65a1cb51946f1d55018e01e8017013e1fac43d87f10faa4a4c1158077257217dc30093cf20aa113cb4286071599005e1158077007a04f400b96871a1634240a5813f1d3a39ac1fa85410fce529c92780631d56168c4e7847f032a18b475b856d02d2098c24e84db25ea02ea031c0771a12342c3f38541294e493c01e95a10a82104cb478410802f01dc05a80172d26015409e8077007a052c09f903f1f9a168c4e7847f0a82422c2b6849d00c5005e0d28077007a0244148814b2b42101400b40b5827a01dc01e83f501b6057491990a10b52066405a8195020a1a5c0b49553262d057609e822b07ea01dc01e813f03de05742de83e7082505762a083f500aa05742d1847f033206542b681050a3605a498b849113d105762a094a70fce0fd4b408e1d0b3e493c0ef924902ba04e40b4838b093658fc05b84db25e907be7ee859f139e06540cc94cf1fd1036e1fa8351027a069403b803d080a02441489543002f104c20885bf00aa036c06f9405252e1f8c00b81ef04821f3c414524f842e084418547e782e60cfcadb41b980ee552401e840b1cae3d64a13820d2bba493c949886710d2003441287e72a5606e2b51c4972c4700f49f8809ea01f01dca0a900eaa9301dc744807723263fe21f3c85f10d2434c3f383e6a99f1274a6754bda4462194878880509c2380c066962302d252f4073445180ca1144aa456a184323c248bd569f882610449f9c5bd09b64fcaad2d5a5207d5a762d490e6ad373d8411c8f4cad333a0411c8e6ead2b0ad4b30c2f32cc15a4e919814b210d5a1e9198eb0aa87015442f886910c6434c3f3887d2a8559de430966d81be1042b32c5a908b6131247ec49f11f95986178828eac7b16442ca8eb4ac6716548235627860e0a3aacec03d02a25674afdc73913b157c61259458ab8311d42b95553893a42aa7ddd3c11f754cae992932a92b7256c2095543a52e125ca1b80b7020a163c8db54e98ed2122c330538f8b1e59b29b9c0771ed14af613182030569496e8698916a3b3051c7cd50fb893a14ec0b5938e9fdb1da49f94fbb8616306415d8ddf87921a1a60cc2791831321622d84c0984f0b2416681dc959311445644c1984fa0c2a4d1c49f2699264609c80d30da123f622784bc8d130b24b1e415d8486057492490f88b5b23f488142c790c2496a041c777224a1e5c3cc8aec80ef01dc9a485ad087a01dc041807704f609fc13b85ad087a1a2404e89911346128c4f485a9098a0a8c13d827f04ee556c468806b086e05c40ba86c312ee0c2c92182c702cd268e21e8627087e129caad88d100d6268c21b81750d8617c418593190d721b141fd82170f164fb42d5870f24864eb43e28335074215a43b949918b5a10f434486270816177c60c96850b8626442d484c5054629da60cc07704f609fc13b85ad087a1a2460c84010b56129caad88d100d610dc0ba86c306161c3c90d8c270c4e102c2ef82a32c4d309eafd85ac98333a342209058932308f47fe46fb82aa063a2d6c07729a21a2403b803d0df630644c884a3184e03240b881772a8621a43f980a5027a16b409f8fec984f1bec60c899100ee09ec344803d0b86104c43487f3014a04f483285ad880216b4b42869f0332149490d49919322306637d8c18980b151c23d49618232119c8ec46fb8d1208ac4b086fb132230148324991abf2415a37dc23f04561a2403b827704f61bec8328ddf1bb64114afc905709462642602c4010d3e0ae24c8c9910181258603b868912c2184c11f803d0122101446881710b86104c42f8499109e1c647dd8faf2d0e3ed24c8c69f07e12586309803d080a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d0e5a58b42ae0308e48174ed99e32050c76c56ed8f1e2afab5ec08315e12d2e1ad837316955ad630e85baa73314649cc51ef81f204848f7564fa59627b2b1ad10707a20312abdc48b0eba4fa2ab0c4a72ac1056e0a28233014903ee26a80fb01a904760ad8541091a167c4db85712af604729fcc4a309854b0e02a92c29c5311a4a8e4e058c36413a6f8cd732c6a379e2228cf29b3f1134ab94d739b3e37c46a78d731c0a366a6b9d3cf10f61fac1638dbd277635cc6f34e05858e189c36486bd05960b241fa97010486058c3b583a69be3353c16393cf10f61fac6f393f91ae64eec6de4d73aa9235ca6f3c7eb26da37426cfc2c71b2b00ec11e92ff08be35c26bcc06b094e10da6a1c81302352a4e17d82ef044e379a2d6c15f25190b1e16385ad1b81230e24b8916858f16b46ea88c3087e0b1c91985ad1baa230c5498dbd0b5a37544618d9f087e2a4c163803d1a865ad46f8809f1b3637443f5848b10f6482499a8dda9a87374421f82c7091600f405087eb10f61fb443195dd266a366c9048dda95270b1c21f803d1af204f404f87eb10f61fbc878824b152648cc99a93cf1c5236546a14d9f8b5a375446182c70b7a367c09e92930d9a1af42f096c12805367e2d68dd511861b3435e8d9f048e17826cfcdd5118635e42d685bd058e00f436686bd0bc25b04a0184132526218c43e8d9f1be305140a88d732a9237426cfd3351c0a4f3c6ca8d549af30b2c16483f504960e92549c24b2dd90b1e1638d210d7a1b3c944931b02be13cc6cd82c91b7a374427082d315250b1e16496c1048e447c6718441006e0b1c69b93352b1e21ec43e85bd10c225b40ef9479040652e403d8d1701c2129c1738a98858f447c16496c119c600dc22082471b2a345c24b94b90962080c43d82c703bd34763b4963e931b4c8468b48c3918637542d686cd0d7a0bec1778227131a379c2f08d1d1b3e33e42e4820d14bd34764c68d791a39379e16682c90096094c0ee4d7985f60bbc11386cd0d7a0be488f943f0bc233cc1078a6314be1a342e48db30806368c1ee8a549a3b10fc17d82f9050e4d2468e498d808210fcb59964f1af248cc6a88df12a9e08ac4c696ed1bcd593e679964f296e4d246a7564f887e010417d82f904c60a146bc96bd19e535e621f82cb246637c4b278d79027e027cb77c7eb10f6523ab5ec98304565b74b7692331ba15ae612896eca87f057ca3d4d1d99e6376c99a887921a6353c8d98db6977f110499a8883236526361198db6918716b4b6388c3003200bc0238d1d131a50fc5df554982ae5ab2a1fd6eb1adf02843f5887b287d2efeb638d251a3e1b3435e82fb05de10fc22985e1044217245df4d1daa925b1c36686bd0bc234746cf8d251af210fc2e4813f2525347617d82ef0442347468f85c90412297a68ed5492dd602843f5887b2d7226f468e8169141635bab5cc49128713476b779106931b35246a88d17123b5ae494048c39baa5b1c461898d05f60bbc110891d1a3a35246a892731a2d347602f91f4931b5b1c6db96b32d7a10fc16682c9131a08acb6e96ed03ca35cc6e885bd028e4a4a4c6c03d129f124c6b8491d887a5352461c43f01660be4b63840505fa0b248e3809b08a6044c4c68179123a03844a780dd11863472b81d3d3023d5c0616582c907ea090c1d256f985960b2412496f8adff2a9454a835f15dd53ae0a9928e8b5b37542d694eb244a5bfc9908cf2adff366cb6bc2fb05de5afcb6b8247044d5bf65518a9106a62ac2b7dc64914c55bde1048ceeadaf0b3416485d703c5566e17d82ef059a5b5aa75cd4f0b5a358e16682cf013253aa6a1c2cb0592350a2d6c5ad2dee353a6a1c24b07ea5bb41d383a51ac61cbc3af81551ad2566c6a156f987ea0e92b7bc04f009233cc9908d9aadeb015405c87f912da5bce22290eaade3180caa745ad8b5a012467956ef84c6265ab76c2cb05921da40b183ac8b5b375402685ad2d655ba614d883311025382aa4c2cb059e55222d6c04f00325ba4b7590fd1bb623440b481712dda35bc29d813f0b5a4772b76c49504560b2c16496b507ea0e9c3af87691bc637442ca9496add736dc1178d9aadd3129cb7480191b6e4aee95d8982aab31644aac56e980325b9e87e84a708961b0c21b56e590f61fac97c56e384b62932b70cdc12d5f0264b5756df9bb609b46a756ddad6608cc6de56db888a295ab6cc22d1b795b5e164822703b95b565478aa106be2afab69c36b06b23152b68c6cd0d7a0b341648245009655a42ed81e4ad9f10fc00b4989812e01344c456cd806211146b856cb847a37529b7c87b26de21e2b63c0972d8d5b262ee90b6837700fc0dd56c7808a471ab62c87929055b0e2a0809b2d6d5b0612392f4ad7f0b3416485d703c95af604d91c6ad770284b5cc7ed10c610fcaee52f584324bd2b5bc48b25155ad611c8dbcad670bec17c82ef05fa4c5ab58c44519c509d601c82749a0b111468251c7859a0b3c8e356af80be554a19cc2e906715ab62a082c0a4d7122c93587630cb5432e86592c6ad5708ec76956a9ac7610da004c009001e4ea2b53c0d3234d5a962de8630ad47013c2db45b58b6a17c2b50c3d511c95a4e3f5887b29c15a3e24a961287db0fb490d568780625952b40c7210edd597e237857290eb21d443f53798b224de2b19d39f10f64cca9b9d3731cdd) (q (ReplayFast.packedGroup 6 0xaa478482e1120a1ad435b8689227a2f745e0850f089e2c562f78785162a180458f9047207e2fa42ca8bb38f1e2f5a58fcbb3163e2cb41b18b1a97672dec1bc836117652c565828b1515562bb458383650f22411a5eec6030bfe29925e0cacd0c02295a5b0cb210c022d824a4cbd9178124f60c3818107d6247c2de94d72f1e0c945b187030d1207f40ce81ff056e075c49e846f005a04dc4a3c2e10d76035249ed4d70b7a2d8c1f587030d1207f415b824703024ebca909421030e47c4200818d064a130c2f782e1120a3cdc35b87850852251c49e8b14928f411c821903f0b8616548428cb6927b052c0a78f310b863c8248fc5bd29ae5484192801b0052025c23684771292251c0f082af16c61c0c17089050d6e15cc0c683eb080224f434485ef0f0a247c823814b1e69251e4a38601125d2f665ec85f50c0617fc5f04bd997b217e42fe8bdc97b32f643028cc2971f2e3c3008c1e98eb0de41b08c7496cb3334665879119612d8e66090b519892c662ab855515a52c5e1e18348962b2c5458b8b630b062d9a58bc57f0afa2d9258acb17162a15ec58c406980d250b2061c06904ee030abc7c32507860b8435b834894575e34516855114555e3651a8adb0aa62bbabc5c039291542068408235046e3c5ab92cf311e46053cb9257898a1e10da0f8c1f503e15e1e0259394af0b13d444e519580ca044c8ca57838a6a16449d15527aa4e10729d2c11300ca114c9d257818e6a27629a6c4a326995dfe34c9042a4df00dc93789b4aefb128c873577b83961d120f8c1f100595de63918782aeef1a6447e53a389c24e8abbac59327455dce1a1872ca1d3026425490e8a97b050ca5e531f8b4a1d742b741bd88d64c7a0dac03500e900160de800503695dc6bb79005041e39e2bb7c209041a3a4ab8ec5a728d944d635b9134980b1b2c36285468b73068c36586c50b723012660ccc117b617cc5ef4cc18c0217ec66056c5893e11eab21ca670c0a2b3a10fc2ff05e2087ab1cc16b27bd582e02a88df806e237aa8bc4432ad550c609e8974a80b121c8be53a9a7525b129b2c3c708054996a7d8530a19b49948669434a433053413a489da3ce22742c34b418b7a2c3ea02948296172c2c06f8b0e96172c2c0708b40a17f044cb2150b3ac7250c262bc0910a6a126c9b24c538b86455a5fdc49f29b10a0e14190b297eb582c9de437186e22fd41bc837318b52fd61b88c0b06ee2fd21b8c36d06e20da45fd4749a78a215a3a2c3232a2d1ab63a286ad0e91305e1648323061530561e99218969f0ef485f4b478f4e0c7a59ecb3d06b60dd41b98b4e967b2d1c59e837918ad2d1e1b18361168d2e061ba836318a52df63cb8be296f72dec60a8b7d0b06308a5bdcc1716f615ec5c04c178afa15fc60b571b86aa0dbc1b38c56a2575c74895971b19150226032844d009247b404485052aee5a5ab27c4872c9d5db6024844d00ca022abaac20f041239ca920c5ab24814ff69fe9754ae3b1ddcb8e4c818f2e320293cc48b24f15b5e02796d6ae030c64651565b845e5c0208ed38d0239558601c965aa5bb026c96e43f184860fc21d9d55b2ac10c6e1d9831a91bb127446e419f8b9e067a5a5c32d16955be60af96f8ad7f013cb5f56d1a23e5b42af8c69b2be1386e1638e1a935702544d554958932525296cc47525b15c56b8a94b2aed71c8c23d5769a8525444064576788aa45c2bb2c443002d5d8e2219232aec3169c9d5575f80aa4812621c28918855d760b888d0a61b125c02a930d28855d6e2549759818e4d4c060524187fe4902babcfbd27a63d026abcf511aae35548d35755a27e410aba9c4012ca15d4624b9605887e5814a1c574f808610fc2e4895aae9b098c115829aae9700d41038078ad6b104c447855c833f067c2f596b4ae931a6c3ae956d24f14efe10393bea52f12c49859296ae8f125cb09574580ee047aba1c44b248d06b601b896d10c606b49de57418d9617720dbc231036d5cfe1868284ae7b1a041869158ae7709b44cb573988e21962a6cc47d29b15cde8d987f522c94b7e24e92dea2cb110c8b257358cee25dab99c4a3023146668cc852eae63125ca3e800126815cbe39a873d208d52f602094bca39f00748e754a3846e528ab96c40d14e543d60a690f523515cae01d80a0ae533efc0b58f70a0d708dc93f4fff9ffe41aab93c3d1281d4bbe30992eeae4b13845155723829a46a439a8b08ae4308bc11b9024ae3f0f141e88196ae3b44acb8e971b8f2e5c6ab8ec78f19115c6e3ce8cd6ae331e4463f4c818f1e1e546405717854a0ca4b1457158226116c2d4808d098a5c5c19885310a5e133424f89e9097e11f4b8a805f086e13cc35c935eae2b16a422d8113011a131415381f32e2a0a128abc03d22ae0292612c23d046e4002607cc25181e17e461457178226116c04685a9098a0a9c0f9971526b648bc1425715878a0f44a40571392ca443a97bd2f701714d6e153935aae23123ca7554d988aa536233ec67d03fa16d293cc75d24f15c3e2de8e16a707053c9c140d980660362b86c4eb263a174c2e6916b260d5c2e2d88436ae13546432c57078c921302b82c613229950763af93e8a0cf27b48e5917c97e700c4052415982b202c25a5c7bf120d2d265a48233045e402a5a4d0670472400259fcbf3283a2d2459e8355167d2d261b3835b1691) (ReplayFast.packedGroup 6 0x3256a918fe294e7425411b906e881b29c453b8a6d143e29cc51d840d022e3f4a596c50f0a422cb435a81810b052f2e11b905a965b07fc1c983910a42143c0c083f90b0632c489d4b23892e4a5a520c11f20e115465968a410aaa15445914b2d97962f542a98b2c98eb1e6c3c88c3698e35c8479882311de129065208b2498df2b6c57c840d159d2ec62a0853d01a92e0ea76904c91b7528c8a04689831a02040ff839307060e5419282c90ade35b4272851d0a3606041f495b701aa2e0c0e081d121821a2418388db03e216ecad746898d6a1a225c1c3f907ea0e4c1ca8bb122222e0a5d8c46f13d22e0e35593ae96ef05aca694b6b81f60354268852692ab12044aa408181021ad40ff818d03020fa4344c689163f1c142c14b158f621d22040c1ff07ea0202498c307230d247e2499604810302040ff83950722196c1c9838318ea044c48f8930947b38e41068ee892633fb4a3d818d2a3606041fc8137126228f4515cb19145528f67348fe71f86083c5338a650f362972498c7490f62212ca23491f83fe0e541c8808101fa35b4784851b2385212e0a1813f1e691ec63d8884b022e28b43cd8a3490972ab43cd8aa48f63290c3cd8a488e9328cc5558117148d0cee243842281d705349b6928501d502060ff83950722196c158833b01020744111433b83fe0e541c8818d067635b4379851b248e1d2424581f109a213ca3a4c0fd0e92196a19dc1ff072a0e4407e81f503ee58ec0ff83950722196c1fc8919030203f41c9818d0706149c19d87498cc212fc30d948c867711a40f8813701f50ba62208d7683ff5484bc781ff031a06040c382e9120a535c02e81cb03a202a419d8a2b2f1e07fc48f818d0302061c174890500ba535c0e581d101520ceca90856f0e92251c42588db03e2108c33087b083e311b40f848db88f207c2425c93103e11ec69fe8fcb1e1e08d4b924749af1e247c0c0818705d207dc0fa813708de5aa219dd5210ade325458c81372a36332a174c905064a2c54174818d2f1e2a94bc78181147a15fc19281ff123e0bfc201978f155e1ec455442e98e920c940ff891f05fe4214201878d0302212c2ab86db06ca1c5c3a188d911a6232c0f6833b05d20604523433b877a0cea174cb6b0dae0ba442b81171471212e533832505c21bc457c860116091d26a908adb031a54845699085064a07fc48f82ff08061e340c0978f2a4215543a48b8318e20ef408b83650e2e215c42588db05c21b4c3a14749a10a155419281ff123e0bfc201878d03025e3ca9086d50e920c743008b1f0e86547c46c4b1faa420c9458f8c6e8e870d943a1474996ee2ec41de811706ca1c5c3a48742a10b0c9458a8def030e5122589cb2f0afe2c4a7e5d02f22ce410a79bca35146e1e3c5194c2b852628725b9cb9b0c0230aa5b5c31d0dad2d763cd879116e52c9e5ae8b270c064972593cb6b0c0a2c9a76cc04b015533465388a7b0bfe29da661caf9160a17fc567491f830e247a5b0c047143701948fa491f831a247c1e38cc30d6a28b450d857f146d2d765b08b5c998706346614ccf891e1962666c04b01513316233965e998704f448f83c70606330c35a978f2a420c9416483ef29ae0b844828f370de22c646628133026e4aa400e846f08d202ac66684bf0a1e160a666cccd02964102666cf351e423ca42c185950a1e50ba665c25d17ba4102662c13d1e6e535c1009787009602ac23380c919892c6609e8b192f1933166658cc522ba3df2665d3431fb533167da8141208e05ac2ca8a42978f053c81f4ae59cd239040a28e9a949740bc0a881491dad29065e3855717a9160e2c18ae5149615ec5204ae58afa15fc572491f864a247a661c325078a247e48f868899830a14955828683f70f140fd8688928f0c944a34cb180de1294b074c95827a3cdc100c201192a05347e54c9584023b6263ac7bf12312f8683f814d1e2d2f7e23595c086c7287c512836314692f765ee8aad06c229f25eec37906ca29b22c1caf115ba160c5214bcf8dfe1c043e04bc1978242148214bc18e721cdc84a4b6d847e41320ffc32503fe2c5637382e081772f0405d85f90c0a2f7a57dd1ab0be124f65b78b6d165107fe1928b1f03fd1ad638083c90d1107fe5f082af29ae24f4924978f162a07fc19282e1120a1adc0c086b5129206341f58187080247c40998f37145e2bec5e78b7b0cea1e125e7c201208d2dee3ca879b199d2bee5e7860519291ad619282e10d6e1ad44828be1055e535c49e8f092f1e2f7458a81ff059214841f5818708024c64287913d145e2bec2f7878495f72bec63a8b7a95f7411c57d878f15f12f865ee94d7127a0adc0ff81d915e92f7658a893d05522f74aeb8a6297bb0f1438181fd0d112f0605d8cd10bfa2f8a58fc6f105c12c560ff896f0de22bda49ed4d703a60ac457a81ffa9ae0c940ff821107d6305c48fc6b505c112e611f903c83ff247c2de978f07d606040c3893d08d204dc0ff84b917ba2f02100c14b028208020ffd4d7064a07140eb82af16c61c0c34481ff128e00b225cd4d7127a119c0c083eb0b7a0c941648f09018a2c5425c86b72afd2c565b182b70e0607f460c828e8973143c49e84b90552535c20083eb0b7a3c240c38181031a5e3c19282e1120a1ad43448b15227924f60c394d7080206041f5818d0b7a5e3c192893d055e))) (q (ReplayFast.packedGroup 6 0x10345f68ba50b8a36c4a008ae2974b01fc31386bd0d9a177420696df17492fb631386bd0d9a17746b38ce70c2645dca9b8d5a979701fc3614bbb82f2063a5c8d6df1b6d2dae5b58b9117da311432485f3187d2e462fa85f917e219246264b6b98822fbc62786490bfe312a58fc07f148e0bbc17d822715ef1b0ca614ae384da127497b4a9b888252e2523c07f1b920b1c31386a48db71efc3da8bba80ff291c6ea82ef0d7a1b6c34a890715c601fc36686c905f65be4b68876d044a177457b85c5153636cc6d1873714cd2bde16582c9152e2a9c53b8af915ee0abc1af8b1f156d2a6e16582c90c0217145558a9b160a0d7c6d146db95c633cc03f8ae31b6e0bbc17d8227041e293410786cd0d7a2dac2ee8a5f0db609625b5c2cb14a60b2452886c90d7a012c96b89b70ee6299c1af8dbc965b171452f4b1f8f3a411a571d6c700fd296e6398af314ee2bdc15685fb10ad1ec6313892680ff1ec46a7807f1b92296cb5996e5092e0b1cafb8dc122fe52446e84a5b85f60be417782fd262e01fc493807f1b921ec452d82ef05f60a441138cf3088a25ec01894b70fe235c45628979266d296e03f87b114b62b8c6f58d511a4a33e458ac4972d992b8e52d807f0f622ab46904ae1a80635ca556cdc91bce35ca530c44525fe33ba52dc07f14b6386c6db8d2100ee37043a1c0490e8501fe34b8db714c21a4c34786970942375436686bd00fe080c55685dd193e2b8457182091a3d2b8e58a87f112f22b8c4f4843d041222ec6d24b15a8d65cac01e8da495c7082463991d51b592b861048db280ff12846ea807f1bc612844f28ae10fe24be2570c9791ba247542de85c3193e370203fc9e51a7a0bbc35e89070d920bec167876b1a621cd44888a6714fa08840e790b100fe330a556c04717f65752530c6930d1e1a5c5308dd505de0bec1138aad19e60bbc35e8907041e378c690897b228e1fc44bc863923aa1e743cf8dd10b462f4a56ed2f70536117c981883095b316f42e285c319de29c467d4ac58b7a17142e18d4914e2356a556c5bd0b8a170c6cd8dc114e3013caf64a618d2e36da3d8c7b129a236da52dc6270d220b1c6f547b18f62291e313868f124f0b1c6e447b1852237543d8811f2dc21b3435e89270bb617740278d62924f0bbc17d8291044e047c49395ed009e34a467d8a43ab7e260a493c2ef05f60a44113840d04b62e442e28d9a8f63358c35e86cd0f62176c6ea8291124e011c12d8c7314ed249e00c8926947313cc9d6492785de0bec14882270d7a1b343d885db0d26241c25491070cee215c1078cf290af299453085f314bd1ec6177829105f65abc1138d63009e1034b7147479a5210fc02089268e871b346cf906708da471a37bd6f91bf11b6e63986b582be46d2206c20f2ded0ef602595ec867b2a741a98aac863b1fc449b897909b6587431c41ff878203b441d41e988822c8a078caed15de1e3c5784081810207fc19280f125ae454a078c1ff030229c40c68ccb01020c948a980f10e0a141428783f907260e0c1ca81e9162a0e541c8838307260fd41fc805d03d20c7451582c91e0228ac1a8833d1f8604cc09b80d30a2e1514a4c907a867b08dc19e964316090cf619e879b14ba1814563433d95562b6438b833d0db64f143a3431d94fa103453d41e99456417a078c08100ba07fc1fc818114e20634665839307060e541a88a391456417c3a18a4715da29745528a4315ba1bdc18e878f0f620b0c1de871701e22bc442b86b503d22122523c79b15c215f45234a39810201740c0818d1996146c51c4a3f9d26053471c4a39947e296c51c8605148d296e52d857d297d296e52d860515c129c60c68ccb010207fc1c98383072a0c942b78d6d0392076c28d818107d256dc5b58a7122122b8a538c2c914e24a8251fcac5158e15f451f4ae38ae211b49594ad596de2ca43028b5e94e740c411b8efc926f00f449b8414944328846158a1e94e31c0458f4a499792155c5f24a3b8f1e29a2514cbdf10152366a9385e08d133c042aad035045e3fda28bc237206903ae76d80a982863c82040c0a90a3a07fc1fa80a91ada136c04081ff07220e4c1ca8105199a1a2428b851b0a0a06041fc80ea85a33c5439a8f1081d70b4407585550e872bbc524857d15c515562aa8ae729f22b1a075ca2f143e28d45198a2d0c5e1e6c0758f388d131a24040874311b22f2c81a48d983fe0e44054851b19a11d0e0ff8393072202a46b68ccd0e85234e53d874994ee180452647438d123c02206c79b14e90ce62218ea8815307fc1c98395031a28ac05441eda28208c477340a983fe0fd420681ed0d1202a478092d7067102a60ff818103da2cb4344839107260e0c05487431e42108420d801d08d229b450f8a3b0272045c76f474394e25cb453b40a9a36a02a2206c689010207fc0c68742815302a4057801d08d204e4206474387260e54515905a867340d41188ff681d700e407541ed831a332c59681ff072233440ff8393072a28ac596868903da0ce4210904a867307fc1c180810d122cb40f6905b047a08dc0c08ccb07260e5400e8133067229cc7e983f70e921ec484c43398cf20fd480241ed99962cb40ff839307060e541a8942f145231bc6bb862f15ee2b54553879b0daa1c5c3a188d911a6232c0f683390dad35de344808120b5332e0ff83f91231) (q (ReplayFast.packedGroup 6 0xabe1438db7054e01fc11b8dd4854f0bec17c82ef05fa0a9c15782e7077a4c5c03f8235050e08ac17d82ef1b3636f416694f3044d0ef61438db685cf0a1c03f822b05f60bbc70d8daf1a660b34a588226855f0a9c3d8807f04560a1c6cd8d2129622a4a153c2a7050e01fcb6c8db6854f0a9ca1f96b2854f3754143807f046236da143c2a71a4201fc143869d2d960a1c34e8dd505ce0a1c3b6807f04561a7434f82ae85cf0a9c143869d00fe08ac16582c91b360b3415883a71a4208fc6de42cd8d9a1af416682c903ba077c02785da854f0a1c17786bd0d3e241c34b86c30d3a01fc11586cd05f652c4a2e82250bba113c4a442878f620a1c03f82e7013a1af436685dd1c3608ac36486cf2df24454a158c73054e13cc3b983bd047636f21decda31b5a1cf42708caa85cf0a1c6cd807f1c3608f469042af87ea29c2153cda51a5208ec37b42878f62386c1738dc9050e11141538019005e012c02790fd1b8237c4b3d8d16854f0bec17c82ef05fa0a9a143c2e71c3637241578445050e012c0278d3700ee3842143d6d1050e34da173c07f04564bd467942af9c3601fc11586cd0d7a0b341648dc9092a0abc2ed81e5005e51f46e042af888a0bec17c82ef05fa013c153d6d1262e0a1e6b18d7280ff1d1c1538e1b050e0abc1de807f13be0b1c81f824b05960b2425382e70c8a52341d343bd854e1d1c16382871c361a6c71182ef0d7a241c17c86c900fe1e1436189df207e092c15793d314c20ef417d82251b5208345c98b9b172e19a43cb8b8505522e2a153c747055e0a1c03f86cd0d921af417c82ef0d3a1a7c25186c31c5e1e14483806b269217e421b82a70546176c21e8a85119a17cc8434a85982230bc61684bb0f2a306a4efc3510e8e0abc04c82870d921af416582c9094e4d2415482a318022cfc3b68e1b0d3618f432589df0edd1db636486bd0d3a1a7c3b64a718d921af416582c9074e0e940b1876a8e8f0abc1438747107f0a8c9a447478c4e0a1c15793d3077a01fc36486bd05960b2441f86a114e21d1c54496f9285610043b98a849513500c3098a8900ee45dc6714a899a525a1c67d4747850e0abc9e987471c0d29c6157807f0d86296e2258d78907f0abc03f86c30c4e1b3435e883f0bf2176a41fc2ef0d7a0a1c34f8907055e128c03f86c327a60bec16482e7044a233441f94cf1b6523366148b970bee30b241fc287055e4f4c17d82ef09460b24173822505f21b2403f869f0f0a2dcc14382af27a60bec17784a305920b9c11286bd0d3e241c03f86c30f2a20fc4a484bb171d20fe17786bd120e421a157c07f055e2bdc41f4743919a26d2157c7431b92296c157804f08fa01fc3618455083a127c21984ff097d0abe143869d055e1d0c538904d14c25d946994a71877a184c53891771b8129c635e82870d3a1b342ed82ef0d3e241c03f86c3055e33ec67185c3002e10f45ec82ad181d296e143869d055e1d0c5388a5b209a29846d78d65232634ca52dc28705de01fc36186bd0d3e241c34e86cd0bba296c538c2fb050e0bbc112869d0d7a1b342ee869f120e01fc361845512910abe14386cd0d7a0abcb68883f089242dc34e85dc907f1d0c6e442af8e860a1c03f86cd0d921af417d82f905de1b0c41f8e0719f61a7434f945d0bb6383c3c289071c2608946d294cf12920834157824909761db4527483f80fe1b0c14386cd0d7a0bec1778747120e20fc0d285e1044a29c412685c9210d29c617d82ef107e069411280430d7a1d1c48382f90d9201fc3c286c3077a0a1c35085c917b2252484395cf09760abc1248a611c5e1db41068a4e907f1d1c1438a71107e386ca2e8dae94e31a7488f8da894c333fc34e8d08907f0ef4143807f0c4e184c350917728ba33ba3a3c3bd050e1a7c34d8cff2d06386a3a1c3bd050e0b1c3a18747107e5b44a018a610082573a530ccfb1ab64c846d2483f850e1d0c3a382c715c234a46638ce28e8f1d1c3a183bd058e184c1438a61151229c42de92c712f220fa538d1e91a3e013c53882ad2b512a2616386270d9a1af421e96b12da25b22530c2c71ae637c453047478e860ef41638613050e06943a38a611ae51d1e0d282c70c4e1b3435e8747131b17748f447478e8626346714743858e189c14387432d8e0ef41638613050e2a2c3a38a8895175b1c1de82c70c260a1c54582c70c261d1a545d2ff1a512a266948df11b491d1e03b8746877b01fc6ed4287877a0a1c9a44a85980236f2143c2fb05f201fc1434a4f97722fa43c9879d0f3e32f2523cb7b16c922be2278d788bf311246bc43bd9b6e291c5e594c317962c7c17d82f900fe0a3452386c90d7a0bbc1de85f91aca339c34c820f0f0a241c6b48b91175a2dac5d584bb0f2a2e8a2fccb1f05f60be403f828d0bf2083c5c88a4e8bf30ef45e582fb05f201fc1468a470d921af41778d0d1a1209b434c8785120e34445b584bb081b2a14544879515150ef658f807f077a10342fc8d0d15b2338c36dc6130c66229c45790d30fe6438c00080a08bf3083c02a8ae31a6e5b7c4c1440d9ace339c5628d17219626d21decbcb00fe189c3518b1f05f60be41468a470d9a1b2435e86cf05960b2420681a5077a012c2de85db1722309c4c4824f00a6112456e8ce71aae083c5d38ba1173a2e7c2fc835f06a61b6c5d54add99e6083c56e440d80fe) (ReplayFast.packedGroup 6 0x83c6658fd319a2325411b946b1306451c3f487ed04ca09a41ec90d312da01d40828109020e035c0c982ed02d202dc22e845f0f9a4bfc98085af03353346224868f1f4a3f941178b1e9997053409f807d1fb61b647e18055088654fc9028fe301be1a3cb9b8fe4998751ac86a90e28db3053403e813f1fb6027436c869d192a01dc5fd8fd2997f16a4a3646d9827e053403e8fdb197e1b647e94cbf813a080409f83f5029a01f47ed813d00ee3f8c12582b90b5206640ca977d2e4d32ae0a6813f1f69309e1178d7080fb04fc03e814d1f692e7e2d586a080fb04fc01c814b027a309c03e9043197e3f242208b9f00ee3d046558fbc997f35fc6c08485139613ac29e853f284a3e7c2228d9480fb04f40a5813f184e35fc6c0848b00fa3f244e584eb0a7a14fc965944480fb052c613807d205e110409e813f0072167c6bf8d8109264dac06f8b2324863d0203ec441091604fc0a58c270b3e35fc6c08039027a52dc10792731e8201f47cf80991f9e067c930928a984f04fc61384eb2d161da409e89cb0a7e14f422284850072253c65f822f046e0b1c6c994251f4d32fe09f8039088a04f461389cb09d65a2c3b4894f0a7e14f42428669197e3f146bd823d284a3e7265fc59f07ea332c275968b0ed24ffc4e5853f0a7a12141158cbf1a8a3d24a12823d1e7932fe1fa859f197e26a466182b8984f11146134c738b2a3f62613cc73027e00e409e8c270c4e1da41638ccd1f7e167c2498d71091615c46c1822b045e546c91b8fa0999b1da42cf963f09b6124c9b54cbd90f608ac6854c278b3e309a655c2372a9d309e639813f007232ac09e8c27197a3efc7e2967b1e7d32f601c813f046e3f547a48b9b28f2037c5914c27995602843f58c271e8622ec7a44cab8956047c7df8fd5046e253a639c13f007204f414883f50cd231cc655822b088a167c65e8ccd135204541d94ccd802e3d0a65ec0a10fd2434c24b80552cc6532405b4cab98e632ac3b08cbd088a0fd42cf8cbf002e3d0c665c49700aa2c8c9e7810510f2477c0c94cbf87ea12ac65f86a0998709ec13b8d75263132fe13f90fd0566014c1018493296932f6655875518e60fd42228cbd057a0ae413d834f074a0c8c1d94cbd802e3d0c02a9341257a52e2655cc73088a32aca6880171f6132ae7d880771fd21254b39968a98e70fd4245824b0ed25d24acc94171256321448c844518e64cd443d8d0b1fb2167c2ca8779190732f465f879d19053216348933e98e73f5c99c8d0b092657ba61bc32f066214ba61ac6410ca211ea604cc3518161e3c6044c358f2e1e4c61a4c0d987230343ce8c3694531da45144c6f8a8652622edc6b70bb5318e29a87352521313e220803725d9313637682e09897081c01a827280fb125499a936b10fa037c03e4c45819a14dc270922310be2194867880521e24e12620c22b240d30fe32f865d0e5e16f4b5a454b807a1da440586590456152a2bcc87b10f221048698579016d248e1da8922985f0f74116829c985b1de48c0867108c6179c2c284f52d2d30ae29a8499262930a623e841a984f125caa0488d89c210142ad8889111a207c43186111837481c8d24c1191162104994855c981f14d45444bf1936e4d34a158bef80320a8c8834bed8e6a2244bc048ff8b2214d447f4bcba1e22eb643f93329757136ca984ba78c264bfa36dc2370db52e962c89496974708c48174ba1840e53925cfc4ab2e8a410a5ced249270d2e6e24b844127992e5e9d994349727083ca5d4b91a86a05ac29d80cd1a861fda5c7c4d5087516d68d585b496f7134ca4c4b739bc24db25b5c44100aa06b43fc9406889311249234b65808e022a58fc20f29c92bde24d826d0ef219c2570c03723824ef256ec2f105192b66609916117852b1603785ef086d12b650384ac878310fca9f427380aa4ef43fa90e284171cf4afa4205a9724d042588b23040a082c43c90d3016e0f040768272955b186c3488d02952f141421d4a8ba81a42ea544c0932c312a163d387d890d70cb4483480f87924562404c3d123c913de1e895d089931b741b582d4888f0e844c9428b9012203c145886b09ee111c264840b09e51b9e373950694e3048c1a34a618dce0c9c171410182024f8a4efc0f7010107d60fa90b0931b5de418f865e92931cf4b014927888a4cd2466c4952ae121de26d970e8f0b0594a3d476d892e125476746698cd2178e3b685e3124d1db6227876d00fe110c565476d859633ca3a3c49f2a391b260bc81908d87184c24e88768bc736dc03b8d21055e1b3435e86271b6e5b442f196f90592366c6de85cb05a62a5a334c2af1b810b2e3348db70d860b2c69086c900ee249a364c2af00fe1b3435e8e07058e189c2f18c7315e90b2e6db93931c361b24b7c86bd008a26dc3b982af0d9a1b0c2f1807f05960b246398c631b791bdeb638d2c8d870abc6db96c10432011caea42afa44a0aba334c07f2cc917e629a859123f50ef6869943485fb1cbc4e642af9b6e0abc03f86d9155a0a9a173c5190a261f2a166d65929c10abe6db806b2dcd0a9e15382ae858b115426242af80fe1b646e442a78d9a1af416386271a425b444c642878906321203fc2af0c4e0b1c6e4868f0d86530c03f822b055e0a1c15396eb2d7e0ef46e0809d2dba0bec17782c9044e33cc0ef84430b7a1914949813d0589)))) (q (q (ReplayFast.packedGroup 6 0x11bc2a18b4722b2203c8b5892b07aa0f4c141876f074a04f40ea86530c8a0ad421e80470bae36246c58e831b1b35dc7b890cd1f7d362e023804b0bae38f46bf8f0a9b1300bc00d86410ca2194c32285bd2526360c209886521e2361e27092689b07011c0258e411afe3c3a5a3c72f0ebe1d743d487ab02ce080485e8b3f168e3f2483f8f171d3243342fc8f7b27f240fa5a3c20125263bea3d3c71b0e02012c00e8b47063e4cbc3c592170ebe1d74b3a8d7302ce080449e460783aa173c3228d890f521eac3d386071b06486a303cd890f52011c02585d70c82194432986450b7a189c9d58d87058e34b47038cff0bc6110c3034d878ca21c6c38081d50b9e19146c34d898e361c040ea85cf0ca2191449982f91b0f526438d8d81168e0c7c3c58d839ae602ea6c0c01b0032129421a84d325152df65f38b7d0f32147c5e84d7f8c8a083c0ea8a629aef083c5314d3180e20a4436782ef05f62a4c1138d771a52083c5ca96dd101613cc69884e1179135de6e08607a4de5b74405860696f71c1438f8b7a9aeb44bc90a81e285570aac0464d7385fe1dfc2f84891a1c242dc26d85bd1122157a6b6c23715c609b400091009077257c44585970e6a59bc8e247099c6a01dc73d44f782a63cba145c32f09ed093e127897482171c843b940ed81da0edc41d40ef81de0a2c08546d58daa1e6c3844d698f7221aa356c6ad0fba0b52217c42f08f5359e2d58918873f0e7cbbd4d6586520aac2014b4b8dc62d2a6adc4eb0add355e9f880a29aa34a8421d4d4f8dca21aa6a4c5930b223f826a2c07d1dbd0e4619083910805350e38181fd061534de34081fd0d0d34ce24385d70cb93496a8c932e9a3f112c76d4d17807608e40504d0d890e1072684c45508fa4e42681c75d09161a6c123962b0cbe55b42ea926d09ca4c1a675c22f1df9255e4ab9030981b52cc0f9955092af09b482748db83da236c78140ff8b52116c2628113011a03fc0cb82b1221e530c8ca81f719d503fe07f845092ab3f2c9fe82351df11ed61af8b3081ff044c22d808d01fe16a4262807f0f6a344435c8d0d12ae127c4aa84bf0906096c60689e90d6e530c68489ad218252949eb8d0320861a4c1948775180134362d4845b098a044c0468697135a530a606c45b022602346888957181a342607f85a908b6131403f8113011a5c54a6190c10bca0ca40aa819892af0bfc4ab4c0d8f6a1adc08985a908b603fc24f8955097e120c04684c500fe3444681825b03da27a435c94c3135a19d486094a50d260cc4194877528263032681cd03069107b646d81ec8f7f01248b447b588b616a45d68d0d1a12140c26287b51a4a345c3df870f01fe347a692c47f255d347e08985a90332116c262807f011a347c0b990c12985347e9a381669a2f044c2d48d0d08b6131468487bf03321c3cb4280ff011a5c540aa817905fe0884688c0472329342622d85a9022614c4266849f29b23422686c5a908b6044c0468bfb125214c42668d08981b411c604cc0918193426abc84f292bb14a44ae852e9a070f0c1e6948099db1c149984ceb808e08825d6c46f08d212fa500d50b2921278e44c8bac89ef07cc27b49a584a2196a3e6c613132917b601e946a8b5f3784050408f892e023a09fccb5196e1e7463e408789d65a2a03ec07d027e021c2d780b5195604f401c85ed0ed2399cb4584eb0f9a39922f6ce670bda39aa3e7c5a5140117b66768ceb0bda398403b8e65090a272c275853d0a7e5a2ca12872f1cba08f42e292fc8bdb0f0473284eb27fe325473645af9956021c09f8039029616bc81f87cf1f8245fc7e885ed1fba278c11b85c30fe21fb44bc88630c72269420a45ed810e16bc09f813d1956052c81f87cf0b3e361c6c2848b0ed215c4176846f0bda33e622985eb298117b63b4968b0b3e122c2b8847508de361c6c282ed00ca114ca6093990bda485432c86a9291a1f1493c853f27fe0fe43b085a5265e485c0c983a9282e09446b649e39f8251ac7ee47cf8296021c2d7903f2aea32aa2d7c7cf052219a409f8cab029604f44f185ae99df2bbc665caed0f3a2ad24f1c291007255d46c09757092e044c2cf8199221a10fc8bd89d70b923e7a3e7c9e319960f0409f87cf1f6d339e2e592e3134a18e2668d3712501332e4f187cf195604fc01c814b027a332c8bf85a51f920fe49cd4ccd8cea1f12665d17f1faa3f6464ac4930b2a2c2e9b8946a93c71f3c6558087027e00e47e28b0b1e7e125ca3e89e296175c0c4f147cf829604fc65587cf22fe3ec24f1d17f1f7d1f3e7d780390f9b10fc66646d989b62c2c3738530810f01f409f814d013a04f436c82011cd2363c6c5811308b616a404681910332080c1ec83f507e60f1c7e18061010e011c7d2822f228a4a0236cc07d027e04f472f847f0b46044c22d90bf201e278c0468199098a11bc1e391110bca46622d7d17f2aea3f2222fd0d30c26207c00790e288bb030498c957c820f110c9e1407d80fa04fc0838fb285db56bcad984e50f9d041ea378106858b1c14381843283375594a8d4107829a04fc36c807d1fb600e42d481071e8e066c7f1848128d9066e25194d91fa63f0c95a946a820f04fc0a6807d1fb616a436c8fc3020e01540cd8fe3090223f20cdc8df058a3f4a083c055027e053403e8fdb0b521b647e18d891b1a00e404e8091027a) (q (ReplayFast.packedGroup 6 0xf8e077843d0f620f8c2b4c87b06f90f8e39786450ca619442eb804b03b610bc077843d07c60a0c023801b0c821fac4458595197215a43bc8e0d1d46425c881918f1956183e38f8c6e8ad31cbc0a689d887c73c8424985350b2a4ccc63089eb13de21ec4458c1101c6156216ac0ef087a10bc025802f0e5e16f4209886310fa0f8c16a837d096f3ca4248c5350b2612da1bec49306f90b5679782d51e690f8e077843d0b7a00bc217841310d21fcc42f90d30ca6011c0ea86450ad24db4754929309220f8a2b4c43d06fd1246754814b00fa40fcbae83f50c1e3e2a1f1cd7f20e902a6077843d085e0754017801b0bae190432886530dd219142de858f19f60f8c381842708f64d5c299876f2932150c93880a9082621a43f98491195602a4077843d0b7a00bc21781d50c8a1ba432986510c82175c67d83e30036109c9ab876f24e211ec299858f0e5e360c25bc4e128cd1246077843d085e00bc32086510ca619149b38c3f1b0502a602585bd0c8a1ba432986510c82175c21780ef19f60f8c248801b084e4d5c23d87032932150c2c7843d005e1cbc05484b715aa124c13a44b78bae10bc077801b0c8219442de86450dd2194c67d83e3084e4d5c3b781d524e2362a054ccab0152347a248c44f01dd0f8e077801b0032190432883e3096e11ec5bd843a87c703bc217804b005e006400e85d70b7a144c283843b092211bc25284d907c615a41008753293232ac6984569827a03bc2eb85130a0e007426c842f0b1e10f4025802f0b7a04e439094991a6215a4209886310fa12bc6e64569829a38321f1c0ef0a26141c00e8019087611bc26c84a5094e147c21781d50dd2191449e818b02fe0f8c0aa968102750f8e32286530096075402382bd01de10f4217802f0bae16f40b38753293234c49498d8d19f90ee609e82010a864a6a077cadf0096175c1dc80ef07c634a42b443e3808e012c2218ce30ad103be1dc8adf008e03bc2218cf30ad103be1dc80ef0b1e10bc017801b0bae1904328872f0ad25b14705853307c50ee656f86df01de163c2178047009600bc2eb872f0b7a324c56a844307723aa2649ce3f08863c7a609c04b168e34a256acad521192b7e3228aca8dbf011c025802f0bae19142de8adf2a7a1cbc36f843f2b0d2b7e077858f085e011c01785d70b7a2b7c6c48ea295bf1914a9e45698036006432086512d8a127c2b44ad58a6a0f8e0a691fa87730534270853509990b5627085350b22519a077c0ef0c4e0b1c1dc80ef05aa19141f184450b22325a1f1c2d501de011c025802f0bae1cbc1f1843f0dbf38f4262c14d0bf10f8e07782d5008e012c01785d70b7a0f8cac793351c7a52ac43d43e39c8a4a1c75242d581de10bc14181db008e075401780190b9e175c0d286530dd219142de83e305aa3a8cac78eb285ab111416a935d088a124c5e1820f13ae41bc6d182b50802426216ac0bb0872325c6b4850305aa324c36f8c5c87c7189c07782c707730a0c320864507c61c0c1dc43e3894a1a021dcc01b0c8219446c0918f0e3e5262077c0ef085e194432288fd20a503be07785d70772012c32285bd098a14d426d872f192e164c1f1875f207e053c2668f1f0c0b555c2af44cda6fe46921f1d0931e5e46940a6937e81df1ba42eb842f077213cc266828303b607543228aeb07c6181456f857b19aa31a428e8311162201cc07743e397ce15ec5e643b98c8a131456a42d598ba304c5e18ca918f60c4414b879906ce0ee41f182d495ab011c02586450e5e16f456a84e1234a21948788c9309c2110c71f814d2a592b56025802f0bae381c7048f1f029a364ca4c874b15a9364e00c801d09f21364237843495ab14d478f872f2126181e2c991fa8ad32dec21a442f8c8a1944303859f03aa364c05d8d9b0e06012c3208627085e48dc56a82c71a5a5ab403e442f803615a42b3842f0a4d368e2ca8c969b37127c25e4d938b3e181c3a8875d0b9e1bfc11482ef0666526449d84f90a51363e26c94989b1310fc4ad4bff8dfe149a3d3d047046640ea303c0470036173c2eb86410ca2194c37486450b7a181c3d384a708f6556c8b547a78ca219042eb801b008e2ffc237918f0b9e1e9c00e85bd0c8a1ba432986070ea2362460394989b130c0cb134d319a5e34acac78d3897ff16f432286e90ca6194432085d70036011c30380190b9e11ec5bd8d4d22d51e9e2eb87a70c8a194c0ea82b700961da481785bd087a2ffa643cc3118661e5460e4bff9df240c40a592928f4f00743b487a70a82055c94d47a7803a16f432286e90ca619042eb80470c0e2ffc3a885cf0f4e0c0ca4c916b180f24ec92a4bff8ea2173c37486ff0a3252648b58bb98a1a13623d3c7690ea2448c3298641052216f432286e90bae011c303875d0b9e1e9c20182f7065652642cf893b09f214aa5bec23314f11e9e3b486530c8a012c02381db0eba0a0c0ea87a7208e167c5be8bb9052e321c63e879519152ee66188c070f4230725becb7d17711e9e3d382331e0e38dc1ee820f176d1e9e3d38e8d17fe083c5c3835317151e9e1ee8c068c0f10f43d386688507175c32086530dd219142de8607050633ee21e8047168e33ec6988668968f011c2f187a79a6233ca141c607087a1c6c38081db008e0754025802f003600642e785d70c82194432986e90c8a16f4a4c87a7231e) (ReplayFast.packedGroup 6 0x2ad297ac233208145068a080fca5db047c7b449a58ed22692972c48b2b211bf612894e88df31be437e9344a5b3491c289921ca17b122c34690bc9e9716447a552c18a6e58ba95ec155068604da95ac01d28794abe34685ab17a14aae24389eca55339149e98ecea54705c49c0529f91b635c294ec5a5139d4a5e2d59308a52316ac9ce52858b56066293cc68d28b142fe85f8f92984f00ec6135273a2fe33a4b868e5aa4d34a048185261819a0504074525d8f423162921c1511fed48b67ab93d31cf148ae1259388a44f08e47b04faf8c363eba66dd39f19b5484e4ab80b8a40f23b499952058b2a023a8fac1512bf547961fc8256a3bf098453c51c9846e35c28e3c235207936b61078daca1ab43547c851c582a647c2502c5350b222814a4851c3a7a63d9a8e0c15323694666246886ea30f167c0cc46218c4224ea22ec59f08b9459e7a791af1ef129065208f76a2bb5bec88a456d8b3e15b28a6c141146145063af86a8849f057c127512f8b5612a4063935326325192891c6b52a8d446688f905aa11716548455111846208b4821510d823e393241dc95f23aa472441d51098e7a59bc8a651019782426286ac11f212942fe9e98eb2a17b186c91550b58eba2f3c98e50b18f262c0a845d4dd2e95421e3299114a10b0c8416e50679ea64f4c800500f9eb25c0c80b4949847625221c0c22d05a61ce41c04fed887e489a7ecc03d087e35c27e5c69104961d4c99f48cd946a563451148a9aa0222a44664fc381a252627ded32525353ebe12b865c9edf52948454c458b92275a3a6c95f2d4915b6ada8c450e9a24ec2b64f4984da4d02617c595185e3d1e4d784b29e7f1384020843f26d53ce6270840511162184420855f234a18449724f1589c2156a441c88326653b7e46687390b2e2812705c5c50412382a74ec72b06991a0e29a85910ab9069e381868281b304f45c84079806a21ec43c887d10c225b4209841100f2069c06c4e6b82822e42717c03503ad38a62c892189c27088c5314e118d1a5c32627c20d189d383e1ee82a09c1b4c2c99941e782a2079a102c055092e00d41024e0b8c7200141b582a09c131aec2a349b1ac620f744d84dff8e9648b26fcc53108ae14ba6f8c7eb10f6249a60ac67f182937ae0b5849b028e4a726f3c6f313a9327e04d854513e12bee26984d525162bea22bc6ef1edd114622894c3193e115cabb85052ed9378e21f96309bbf1e4c3cb8b0486e70ddc1b98a7c9bb70d7c1ae8a349bab125ca1c90509ba30c8c0e991489b7b2b54ac945db8d8a176a6dbd1592ed624ca6d9d5db15e936c601c807d014936be2de855f09b630a26d6c2091cf9369623e84552ec1333666687ca8e830dac3a04da387f21f2a5d1c23b17450a7e419829e97ff1c145ff41e9806e07a26cdc1f30d09363e17b830308051f761638da88e831b7426487dd0e813636971911d2add362e0f995ca9b131bb43684d878dfe3a7238dc71b0dc2484a6c1cd971e0936061ce817f2a0a1f2a6bfc03d258135a68218fff27aa5062698d03304da3d92694c2f528a130369e98c0c8f9f058c3e74d1f89025dda5c0c36f170133f601e841299f3129467c4cfb893e55324a3c0f3128d338e25193748f7f1b846b4445788ae1efa3d9c7b3101d2b162528ac4992711149fb49fb894a27ea436c54f10d931be2378e28988b11a4ad84c3f80725932609c46b25b1304624597488a73126429c4bf58dde54925f0c22d27dd2df61e183210706100a530c07d1e2e050476d40b194c202c43734b7b8076023a5b6d04b02863ec21e2c3c51bbd2d1e2cf80ea96873bf459bcb6d20792cd6539904c81d732ac0754b318dd613ca4abc9571ec52b7e1638e0695ab0bcc88c44c9861e13224f5cb491e2e3c2c1168eec93330bbc35e8906928700c44a1493d8de60b923ded06304763ff23dcc70306060c1c3808998836700440d947b1841e09ca36fd0d51369198e0a080411889075e106844317e907160e281d70059190676e81431e5106e659881b91669183e24284eb2889181e141929e885f53ec3314425806e1104ac343e380ca114c95143b98f024bc2141c2cf01a65262077c16f2b7502a62de86450dd2194c32085d701de10f41f18c1301521d2c141801d084a16ac3e483b90a9e14642868d8e884b02a407782830036190432887bd077211ec217817d084a160a217c0ef0036190432880a90f7a0ee423d84270f721914217875f03aa012c00e893d253608021dcc5bd0c8a1ba432986410bae10bc077843d07c6304c054874b0ebe076c025802f0036006400e865108de2dec261843b0e06526430783b902ce44e4303841310ca43c46c38f008c0f3c7c7908f170b222d0c59b43e381521d7c217804b003219141f184a7018a05c465584c582ce28c21f1c60707c602a43af80ef087a10bc0ea804b0bae194c322930f0dbe131481846df97c23dec817820f2571181e1f180a90ebe011c0ea85d70ca6191474c930f16fa3a3a1f1c3e301de10f491943e3885e175c1f1904a898b083c1198a4c87c703bc21e85bd252616f4077843d0c8a1ba432986410bae10bc5a380a90e961d7c025801d029637fc1dc949885ab14d430340a985aa02a4328864511f90b56054842f009600bc2eb872f05aa0f8c8499099098a3c9a1f1c5d7009610bc017872f07c63c7c846859315a9))) (q (q (ReplayFast.packedGroup 6 0x138482951459dde3ca479785c90e72133627084cc9e873c7c84694f9212527ee81f90131e3e3f44849906d13d600ec0a283dd041245140524899a41e2352417c627058e226424588ed105e2264b618627058e0194912845319f225ac27d84f91bfe378c03e8039122a549405287f1106654944fd843f129d27ee7a98f7b1ee250847c4491588a601944b584f919f213ec6ff84a5058a167c245861b0d2246f448a821d11aa30641f589fb2225378e75f8ec71da231ce02189f78b9210fc4fb837c905f22642458627058e23b441742eb807a125c21f8d6f05d6275a476c163094a167c2298cf9058a0bb2417c8992d86019491288ed2832114c4b584f5105e00e4639843f279e01f49824c73807227ac53080a10fd2023c0058c72905f20bc24b843f096221ec43c886110e2577476994e31ded20be4f58f2714c23bb478b8edb1e16002c104882f1c1d23b644c848b0c4e0b1c25280650c361a449e081130b3e114c67c808d12d6245491c95af09f613e4b5b923b1bfe159493248998c4e0b1c03292251132378c9028f4308a633e44b584fb09f237fc47697832a61548e29a93a291db3e0c7a98f8924d2124c4769570aa3f0534a5952059bc6226431382c7240a3d0ca8f54e382d6538aa8fd78329bb1a246b754d78d123f62a3dccb10615481644c8de30c4e0b1c03292251e86114c67c896b09f613e46ff803928f640548379099045e4812a3dc49717493d0e25280650c361a4412586b12782535a6f1c899244a5374a8f8f432a4654c4a928627058e0194a3d845319f225ac27d84f91bfe00f405287eb10f610fca2c8de31eb9542e25293c100ca542a7a1d22511325374a8f8f431f063d4c7bd8de12a85547ea9395232a3d549e31382c700ca548c4f5845319f225ac27d84f91bfe549c83f8fd3213205149fa55278b5e00ec8058fa1203605449fa55238c4e0b1c25280650c361a449e0950b8226114c046896b02ce087427d88d518320fac34383d5031d537644c94dd2a16548ca9395319eea24747ab5527aa4a10fc6be5525acb63d441198f4eaa470194229896b09f612941628113007a189c163861b0d2246f48e7821d11aa30641f5920f02e61a1c1159113031e0f3c2c7813d0276029429987ed0fde218c8788f151fda3d5aa85c4972a16547ebc195051add542e032845312d613ec25282c50226189c1638691237a23541f5920f02e6065c115858f087e24826b7c03d1add541e21f8497188b00f46225505acb64014119900ca9bb226431382c7094a0194912845319f225ac16284f509f613e46ff94dd1f063d4c7bd8f890472164429a94f98e7243d2a6ec03929ba27ac05087f1106616bc837907f2132383c1049014a9bb125c0898627058e186c34891bd239e087446a941518320fac0b980a10d0e065c3f48777079e163c438813b0a66161244cc627058e129403292251132114c67c94c112d6179c27d84f91bfe3bf4a6e8ef11dee10fca79c5972bc5537602197511d8610fca6e4dff894a0b14562868d0b56262c6ff886ca9bb1724ae648998c4e0b1c25280650c361a449e094dd29e6129430d86912782189c1638065232a044c229801d011a25ac10e84f509f6306446a868707d61ddc3bf83cf07aa444c0c7858f02ce124c09d85330b0a225c44c886110fe10fcaee837d1ded53ce9128efca9bb092c35894d7a41e235422984fb12d54fd624b859500164fd2a67c2570cb506ce169814b0365532601d96ba940f164429a8a07292147b601d822f0b22023a86fc44d23da468456290dea987059c10088e8a97f012422c84e71a1952ee1419464a41f09f41f582b8a25f12a40639353018244bc9079240a967164c29a93769aff42f4abd85bd045635fa7a5c87b11163d2aa55ca0b1fa14f9e29d93e6a94b1da404354a3aa765662a40c16b23cd51ee0a881471e81519e4b28196a8cb122c428c15710a151662e48d7e902b3b247778edd0b9205040668be1102a22c216fc25105bd514632b9447a6ae264a8edc48b0a8243a20d9c1b301d102f686980bc90a315048ed4381829e0f7439c89d910a20e02a1ed401027550be11c927ea1cb43945f0542d84aa202a8f0c03923c150861048e0ea82708ac1199412a833095cabd5413901640fa87fd0ff1c1d22960a895fb1fc1138e26f84e3114950360af903ea807164c79749bb891e26ec874540191c24bc29fcc15f25114fc61178ff4a7df1b1c35b84f2991f54649eb4c8d98120a5c6469719191d4f8e2a385b909ae00b29bad37523e648729ebcc050a8e1aec2f053d5a70a082471a53cd836206ac8b0933ea78b5cfc3424e09a6ae38243b753b381364b3423d5283a506479a9d7d755205d4a3e2e9865305ca27265338a5106be294a4ddc4a90132017c4e489bb008a4a3c140812502ea4eae2dc939d805a135c06a5389a7123a129cdd033272308b47fa5389841e08348015385841e28f2675cf0b19d63bb293ccf2b24f23cba9c0c23f20814dd630d82511a654dc69b68e86934b175c4d24ae59cbe051c5725347828e397a9a1c2371cfd4cc69988e7ea673122c30d957b09525cf487453378c3e24ea702ce0510154cc61198e80a65352dc8175317832a0a2c0cc531582c60fa40c9530b89ce1072984d04502a241728a0d14124214c0e03e8274a5ff08cc81e52fd8466411297bca5d052e) (ReplayFast.packedGroup 6 0x3a0c5bd84932d86189c16380a10fd621ec729868d09661654736927f1cb5394e252843d058a122c30d86590ba61734485d16b12165ada613d6c3184d392604c84a5137a10f416285f90c4e0b1c245861b290e48e4874853f1af2392472995310cb1394e21e8b55058a189c16384572d15392604c84a5137a10f416285f90c4e0b1c245861b290e48e46bc8ceb04ae54c432f4ceb8bf25b0c2b18111155a5344613d699007602843f48e4d016a002c72f49bd8ac604444de803b092635c45bdc22f1cfd26f64de803b0bf25b0c2b18111155a2decb4c8493094a186c34893c1155a5b0c31382c70142244c3f48595184e33ac93980b5001533ae7088e6c984f394c732944d1d312dee556803b2a0e3fb47248e5110d21fccaa149bd8bf25b0c2b1848b0222556c87494d10a7e14f45bd84930c4e0b1c6138e8f259642f481d85952605158e22284930bf25b0c4de80350222247c2b1920504464e1452b844b19d548162b1891f0bf226f4252861b0d224f0424996c3006a189c163820d19d63844a20837d10fa25b490254419da258e47724ceb9d8e58e476d4563923e26f4a9285f9091643a429e853f0c4e0b1ca68955b0132129430d822b19d64b2c0cd92390ac617aca20801f0b7554962fc955b0c4e0b1c24590e90a7e14f4a7c8111137a247ca68938504463c2c6228f2706fa50be44088332b7e0a6a622c68d14c526f62fc8111285e549c1118445092612942458627058e186c622820d2a4a26f4477822b2cb611ec3b493211ee2354c0cd55278bf250bc2229526aa6319dc9a455278926122c8748627058e556c62289bd2a4a08acb2d8769033640c2a92c0351ae1542e32c87691f5f122c7d754f9a596183aa17d4d1088a2ab49908493006a489c6b845f9822217e473785f91fee17e4a718ee6a68f11147145329a6523d42932c4412465491602a8441006249bcb7892448bf304442fc8e87264249946228493137a083422285f902224d1c111927b20dd4d1e2fc94d11ecd21162498845095d31162228b7b892631122fcd265022253e42fc8de11cfd245601d89148bf353e4932803b094a189c16381110c361a449e0942f0b222054741848716f608ac32e933f27661cbc9a385f8a85f53e4a1781111c9953e693294e3888a535e2498e28a95713e427d8dfea85f4994088942f29a24d2413189971cfd50be106844524ca0444a68822324f611149a48263132e48cc8185265a4ca3c022c2c4f50b09499693281111c1a111410694d1044620bc93d8efca84301ac2528d7917864a8e33b9106a4f7112c52b52659c1a1114706933310fa25b401a820d240b4ef476051db829e57ea8ecc73914093c560a4800a9da7121c252861b0d224f041258fcb24164b2c2e685d309ce364c46c4e0d822238da4dec445184d26ee220840500aa024c03c9332843b5bcc2228e0c822308746c881108def172494341119da608748ed89bb27a612a44de811102d21bdcb758a0b1b093b4e4dd821d27a612a476990031dde4a8c4de8fa327e254aa769c9bb043a3b4c8ec8f151dfd476610e89bb1da6476411784a9254626f41cd8169295547661cd8f1e9da74f4c81949bb843a3b4c8b989ba9da7189c163821d1da6044604c96b70a7e556c93d811124c93b4e902821d28424a8c76993d3285e00f4249859123b2269a769cef11da612a44de81690b22534aa17c49329ad50861cd8ff2a40b08746c892048c17010c2e4860aa40b5084902821d08a612a4a6085e702260234101803b0b9210fc3055421a40a0874a1095bf132d50869e9839b2061481e26d8a06a40b481410e891f240d4f8e2298d78a40f189c16392072ab602641cd927b1e420444b5b853f24cb114c67c859f011a24ec1988530a40f017c25489bd073605a476d84930b22114cbc2896aa40b4a8c10e4de19bc24a02872d0e523494516229896aa1ff114ca6049af935e5242764c96b158a13ec9d549fb8916186c3b482ea8d5f05143574915845e023a476c0290b7122669039366905f010c40ac43f0fbb560c7f6421da74a0872358c3811ef515669f1854709a632c210ec61b244a20bc67c821d09165b0c2ac86b10ed223b435e807f0bc21962358d03f283227ec3588815007a01f411980a50fd249947aa800b1f451ac68018f731e1a50bc7e04559852219a448a421d80ca114c4b584f909f613d425294c10bce0b1467c882f043a226435887dd1bfe1564764901d21fe408a764cf151d9143fe29a859327453c5601e92810fda218c9024ec9a07641d42c985c90a6a05348d2888f1e2915667648eef1e1a3ca479785c90412164c24d853509c24694433885f10ca1f5443890f10c1216143c785588d630a4433486b0913320bc91290488d631a4412588990d610876032845312d613e427d8cf9105e489481f821d21fe1f746ff914528424074811900304665672a10c239241e49962e49264a60b216c7c552659a2e1fc44128be0a41f40ecace9074a28b3bbc7868f2907023cba3eec6271c321bdc3ee96eb02b943fe81f90131e3e381c83689eb1bfe082493490ff2125087681f806508a625ac27c84fb094a0b1467c81130c360a4434891bd0cd246548e7821d1bfe542c46a802f18320fac907817325e208ac889818f079e163c09e813b0a663d0c8a280a50fda218c902901d2b3a408a902c5c9082a)) (q (ReplayFast.packedGroup 6 0x66e0cd80110bf2186688a864923d117e60cd868d0ac6044417e85f90d6211147c1906f2132015484545f9806a11042dd85f92ede52e430c46b1a6423e243588f708d0b08ac825844526423e247b889b11ef517e622080350fb917060a793768337004431382c70ac606d430d848f0222066c2e085bd044617e437486ef0cbe08ac627820d1492412a2fcc2fd0022025c247928b094a186c9e08627058e17042de8563036a066c09e81111b9e16c42fc8653015d17e624784a50c36088c32f822b189e4f141068cb1158a141c2808551209517060088627058e158c0cd84a50c364f0404b848f2516044466782fd0342373c37586ed044608345e480e3175d0bf68ce80108337129430d93c10022025c247928b0a8a158c31382c70222170432e956d0b7a1ba439789530446373c2d8830d0d0a1a04131871b0f5617e417e819b189e2dac30ccf7d045a3dd22fcc06b290e0a049f0850f09f60c2c17283348b83158c08885c122c217861068a628b83170400884a50c364f0404b848f2516158c31382c70222333c0d08dcf0dda088c0a98b688b77172462741a1894a17ac2dd81a1278917060088097091e4a2c2b18627058e044430d85e10b82194c2fc86ed04462da22fcc4a52782373c2f585bb003e02aa2e0c011012e123c94585e10456186c2b18111199e45842e0976f1651170622285c08bc3049446845c18b7a00d4999887b10420834a9a821c8ac700449448097094a186c348848f049a4a2cab693570cba054c9eb8097091e4a2c2528691049a55b49ab8547099e105e22590e085fb186c9e08627058e4ecc6e785b10d0a098c17e84972de90bf67c1844517961a0a0cdc0350882104c43290f10e5e1a0a008c011082e3fd20adcdcf251505165358a6d06a629ba008c2fd0022105c0888145155a1da49c482230bc2170447796b702b608bc6f6819a82b72ab4252861b0f72372447796b70a7a14fc3b48a6700765b0c2b192cb217a01f452680a5143a1fa41cb856102b629543cf8a5c833708acb75819a8b83105c00885e11b92122c874853d0a7e556ca7c45639b0a53e20adc00b1f1d051620b80112d86056c7d9903f047200ec0a280a50fd2152e0058f6482b7105c81f8239002204440ad94d127120444a688223091643a429e853f2ab6152c03f94f88a97534412b8b9482b7105c81f823900760044b61854b02223a847e8820d29a241b40ad87f11066383ca0c90928023004417e43df97aa1e4c5eb40118222105c74285e10222004411184172712158c426841720a6293430d84a511de496429988f10076105c313866501421fc43f4882521a6559c531868d0c92193452f8a670b8240cc4cb9147076a3d946e5905915124b0c132873107be18640b6881c8ac7004420b884d0bf2158a426c22f206517e60088417206601ac25292ba8bc3105c2a590488023105c0088efe85fb105c77f4011882e04440088e84836b112c2f04011882e152c01d84a5002208ac11c903f036a186c34893c1052219a4824848724164ecc7d990531eca01546f541b58d22129413f88e525e20f54acf8c85090e4122008c54b082e5344106803b052219a4348861b01421fa43f687ef21a625b487890490bf210f42f0801102d206d417e94351f150bf61488669007602843f48ed3207e3c547b241b58d220a4433485e1082e3d147ed80551da606d40b3903f020a46c44524011807602843f490d3109a592c243803b01421fbc8788535028e507c00890c70b7a196417e841a909b4b0c7a245f9807602843f6896d041a4ef47b245e1890e129430d93c101364ecc92c8659083e106c00c86eb086e17ac6e7454b882e3bfc2a585638222105c742454b8a96105c8fb88690fe64a04819454b882e53448c98f64882f158c7738563022239bc2b185f92d861294088861b0bc2088c2a5884d137a08ac2228627058e124c258887b10f21fac8699103027a236499494e9129e083ca5b88ef14ae3d4c6a58416929f3e74a1a8f4e91b308cc0a28f9c909b111401896c30916189c163955b21d2213434689bd04562dec3b4819b1fe5213624590e90a7a14fcaad8627058e199442692cb129e08ac7028b48909b122c30d950a8a9704442fc85630bc2088c22296c30c3621342a5868d137a08ac46c876913f6342c2b4c5691eb9236699482331fdd152e222848b0a964ca46bb8f9d1e9e05149228c412525213622280310c4e0b1c30d88d90d1a309c4de822b109a53a2613c0312d8626f45bdc7a7092616544f9c07d134d26f62228031129d236604c955b094a122c30d854b1f5e16f467e88690fe65024115865f267217ac91c45e1894a122c31382c70c361a4455693c10bc22dec115957b190a482c3b18751282a173496589bd22d613a4013801b11b21364214830d13e52dee252861b0d224f0431382c729a226d43f487eb21a621ec5bd8c271186098c34285eb137a006c2db4c27888a189c163837d1c223d725bdc5e129a25b0c7a994351f411786a688aad0d221114b6184a50916186c2058b7b0456321490587630b7a178467e92930b62217c34290d304c6230c79e81451ea12deea688aad088a5b0c4da92450fd63cf47a8887b028a35fc1be8f5c93670f742ca89b2937b1294245861b251648ec2e9916a8ac7158c706803b0bf2158c08889bd19d6392421f8c270ed2) (ReplayFast.packedGroup 6 0x42649498f3484f30a4433482bd056e0fec0be818704f24a848fc830a8c33033c30d86912782091c32d932503be034c1dcc27d02e650f2069d24f10ba03ba067c61b0d224f04123801d0056033c06981dd03ca526410b924f18320ee2303c011094a186c34893c1052219a4123819f05fa17546e78607294e04e447083451a6e0f9c92789f886bb091c2ea81d313aa0af217ecfbd0cb50446348827d022105961ec971b1801044697883c90569038e348827d25e20f2415c40a7ab464a844b5401180220bf404b848f251614fc30d92dd014e09540b2876929d2038c1a780e305e20f0c8a983ae81c70eb41d5832122a5029e07181111d0a029c008912905f9029e071801105fa186c96e80a7207e1ba47d98b911ec9029e0088097091e4a2c30d82fd25ba3a74071903f022218649c48223014e4e6c5c4871b06ae0d741b28b8b170e4c445cc471b82c22c6a053c0e32092372422180110c360bf496e80e3207e029c374c1411f65029e00880c705fa46fc0bb81612ab65d6c07181110c324e24111861b25ba12942478097014e167c98c86e9164a066482c947f065a2cbc3ca8b2a8dd3556c035875d2b6a4c7c28093e0814f01ac04b8ac5290e2d5459081a301f6029c0164619852219a430c45e18b92439217ec11101c63a1417e943f0021158e221922286ff110c33142fd81c63fd40088097091e4a2c17e8e9d06fe158c8f4911501c640fc088938904464a3a2a5c54b1f650dfe0088097091e4a2c17e80e30222158c9c48223191e297c2e4904885fb158c17e837f01c6372430d84a500221ee404b848f0bc24a2a1bfc0e305fa0dfa1dec05509364ef43fa80b886ff41240ebce2f1ec906be4bf938681c704440d78e6f0022186c07192dd0c4e0b1c30c81d7035e11147f7873109260dfc7d08f5327ee50d21bfc445041e00dca5c8f4c83af06bc0888e6f035e00440718627058e18647f7820f03ae44a47f941d78926189c16386191fde01ac2529439110220cc883974d285506be00880e30f0a0dfc00880e30222189c163861903ae088c74082090e62298c34681af041208b448f89b31d4d0dfe00880e30222189c16386191cfe075e00880e30f0a04440088627058e038c30c82230dd2111410680110c36038c96e8627058e186401a873103ae0dfc358903d14c61a3438d93bd0fc20ef47d8471b93663e220ebc445041a00d40eb871a8e63004489480e28e373dc4b94849727bd075e01a81d71ebd1ba6222801101c644a400880e300d6044431382c70c32088c252820d06fe40c43588d77220e293452b86490cee215c286843a8d6308b481e437f806a17241bf4685819a050486792b08c33025c247928b094a186c348824d190a4f04abd92390bd65cf2071c011287e038a2ddc7650cc115463958348882f00dc5c940e3882e038c0888e6e882f16ec008911501c63fdc30d84a50022093430c87b90222088c11585bb01c6111420b86850aa25242342c097091e4a2c31382c70bc11546107888110f220cc8698551286a3e6a2a8cc450aa1186600885bb0b2209342228417041e08aca1789be8bc34b348f44417a05e053c47f84db082d16ee0718ff701c63fcc2dcc445006e1644aae455980662e4a2a8cf4f1ea23d741078e0e81c70044a1f80e2836b3d2c99941af887e3a0a0d0ce93029e40ba071c55901c6158c0088111034206d404b848f2516189c1638c050896438426790b7009a088c0d7806d1bfe1544104915c8aa33a4c8178e612076393c0a793f4836b04442b180e31d0e156434285bb04463a1c2a88591255d068631382c70022068430c81b4834304442b180e30bc204442b180e30ab21a1400881a12c7a1544ba78ea28aa316e4116855107ba26bc1504551905e3a9a186c8e12a1a0d220d0c4a50c361a349e085ab02a6088c04b848f2516150c31382c7061a3a1c2a886530eae06846e74551a78e475c2a8430d894a186c34693c10a8a4fa43ab8dcf05ca17ac186868106921eac59f46859ca25d4474c45f980d61a122acc01100d6025c247928b05fa17e402685588bf304442b180e30bc20bf40088097091e4a2c64781110ac6088c03580e3094a186c2fc963d1c12333c9a48a5d0cee1a166bc8507087517e61118c448bc35dc42ddc2090b7320bc747419b887e3a3a071c01101c618640cd43df87be2ed22acc44b035f1294764419b822200442478563033616e4071804d0c36025c94584a50446178425285590e4a112c3408d3712d607e408093aa81c716e40cd85630022025c247928b094a038c3468e09191e546c106822b0b761a12071c4a50c3616e40cd85630022025c247928b0222323c667932526ae38242a38757099e0b942fc8223014e06bc1068a5901c629422fcc097091e4a2c252861b0446323c66793570ab2178603793c5085a0834b6d45b98022178430c8011012e123c945819b00d601342ac84a50e4a186c69b85b9275604042258b548ab312942ac45e18bc21a3408885630022025c247928b033601ac11184a51c1217e410693532692299c899867714a635e421d83650a0e411c2ca8a5c8bf30044247861b0336025c945806b191e12942f0868d1c12198408885630446556c31382c70bf25d6c0638a1d05ea029c9d545f9841e5dc49d791d92075178608885630bc106be5118a2f035e28722f0c2230bc1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a34252874b00220b3c3ab896f03be0c3432b93c1033e43a466985470d9e44ba3d4c7b716350f8e313868d059e129430d93c1278e1964243837f0b561f2c38389f50a2232c2167c01107c60b3c3a58757094a186c34693c1019e00440cf89af0fbe2ccc942813d02ce026c3d48197024604940b8918f0cae2d1436889ab05e60cc419193c526aa28bc21e84290a56136c52f814586b605123d4c7df094a186c34687a929262922599c7ab07fe34dc11349af859e1a3406784a50022186c4d785ab16d205f448287ab07de4a9c5994b6982ce026c30d8011032e04948c7865703be2c863738b1a945f13e44b549af859e1a3406784a50022186c2d58199032224143df87ab03be34dc343865719762542167c01107c60b3a3d7cc6b18b20d7c64442cf80221a3432d861b0cb2121c9e384a52782033c2d587af0396073469487df135e059c16782fb16410b3e4b882ce935f186c313819906fe26ba3d7c5ab094a0044346861b27821ebc0b38a2f16d205f41f783ff168a4a8458d86e70a1a4ad4658914e96d3129430d868d278200440cb87cb07a205bc286870f19622d141854a2f8f5e059c2d584a500221a349e3861b27822b1416786e7254e25ac008819f168a52aa167c7cb0f8205f4470813b2b760b3c4c547af8b561294067868d0c36196424393c72782189c0cc819107de0ffc1bf8a5116be2c6c28687af196228ba5afcac5014d0dfe160837e93eb1f1c3e5877f13e92d4600e95fe969b00445a284a50c364f0404d819f169a1bb4a2892492ce92d360088b45094a186c9e0819f256a59d409d86eb0dc2246cb9e4b458c4e5b5c1638adf1a5a33fcbb18e18850340fc50290408343004406787df10ba446c69484a50c364f0410193492aaa05c413182810a664c9438f8193182e08ac9ba91f30b1e2d4421e8b5f168a181c48f84b510f622043f588331c1e06844da814f1e1d2d165ab8b4d06a62d125a8cb5116d2213448f843f088a052c71e4b6996be31741b48c7a96bf40bcaef8cc096a32d7c4268ab916d23d0c2218b5107ba3a425b4cb57087e11141ee8e8e909b213481f4a5fa07e297c5b44cd3932205c416781329323186c9e087570e96373c1868990998312d481f4cbb813212949ab861b231e00440cf93c118ca21746428e090c4e1d5c65d96d721da487265dc37f0da216ac647c4d3099e14aa642c1712aaa04cc2a1871f059e362495a41298136186c32781c50252463a641c09b00fe067c30d81df0dea193c6e7918e98ff03ec0164c79a07e40bc15084931e8d31de0b980a698db1a1c1a2828498cf129409a813923562544a004c65894a0f44ae34c5ba94e04d44d792b48e2f1c5c3a04c55a092414c91988d88bf301ac25291070cee17e2627d0470c0e1c6a622d20f20d92dae09f81ef0f362daa579cc6524ba318227bc4f7212635f48524ab98c324fb4849437f858e2b7c67f8d85207e0dfc70c483da23623cc41e8c00956f5c7c252819707aa09e613c868a9503215c2fdc6010bf62bca52ad03b14aa299c3008af894ab294c52a8ab70bee2ae252ac29506b22a02529ca530636295255ecaab160a0d6455e4ac19582377cb768abc91a730044694c4183224d940cc4a3b94ce28ec5324c27944a28cc51a831b144d307e21d8507086d2fa66108c1f0f3a300a5d9cbe917662f4a538c19714e20f545bd4c018f4e3c1a5e4cbc90fd621ec6ea8a071f292f2e01e92fa9793028c5038f349733213425a887b0fd6028c71d8f17082e3b125c5d1471d092dee19e8b7a97132b343c78ad096bb28d45ae8a2c970f320c6408cbb0f2631fa5c0c7051a992dee5b790468f731294aad87b896df020c56049bf937e40fa546c59520750d6e546835b28752a3654683671541297e81788ff14bd2dae6328cd306be31da5b4d03f0926281c6ab8f1896930f449e09675068a0c3259ec5250a2225aa59dc7df16352cce69b8b2f99821a1a595c6590cb611b40e24b2185e606744d581e2963736cc5314aad86b631aa52fd2f51e3129665548aff16020c6c55d4a51818e0302524cd37145f0a1434349fba08e1654b5e49f986ce0d5462a49bf909a411c2ca8ac693675b4c633835318f10cf6b6a833d06b20dac546452f885a14ba4d5cd291356089a4d8c3ef2c520f2497843d187aa0f4434349afa78235941ff898b135743046cd497f8dd645524a7cf2f214a4a1c849491f8296053c79448f182fa0af219cc8d9067242342c9909286734a4c943833891b3500c79440e3894a038a452cdcf02692136222843f1d311fd6950843d158a4ab44b547b5805207720b2cb3d16761ed459940cf819e08040b381648fc358f42c88fe71e6a14ec4d547dd997232d43cb8c7c8e6329743008aec8e372ca4b228b6e81c7004412380e28c0f052c0a78f3486bb181c15e41658d2228c2069c16518022e0462d835b18d9033e25282910cd20044067835d01a50ee61dc929329ae426230cc445087e3a9a1dccf271e6a391c01b958686bb091c34882f1022231340e9865a81a7129430d869127820d740694279885a14c2069c2470cb64c9448280d30579033e252861b0d224f0414886690022067c06786190baa373c1dc8011094a0a443348619019e026c30d8691278209e4303c217254242e213cc61b00220a4433484a50d224f040678607048e09e2374c5950b22) (q (ReplayFast.packedGroup 6 0x494a8d8139003a00ac0f28323182e0b8488581f30d6e58b2092c7df2236129432781cb25160cf40978db7208e07d44b88ac0821f004430d806d094a033c5a287df13560c8c19882f301e6446c07a833d11c21a1c89582850c0e01ac0628347024628c207ad047014f2c0457f879d157501b6067832b01e6129400880f500da0bac16780a7030e06040c6906906020f0c0408125256a04ca053c01101e601b417580cf0c36029c0b3818902f6043c330951b2492121c09d88e11582300453a81fb14990bae37385110a4a4a9c4b5410f814e059c04d80f50c9e4a2c095861b019e00443dc822b00da03cc0bd88d1031204f4313810f2a42487419a8abd0e921ea409482798f421e6c55f4129954a2ad41ac8aee821f12949538b7b190619d454b40a780da004406780f3014e546c0ef92490dce512410081350272060c4708b6f0c0e0e42053c06d01e603d4313864f014e080408781950a4623a46138e9d2515043e0c18a27146a28b4087879f208d029e07a806d094a03cc05381950a46142c29084330cea2b048238607164d029e07a864f01364a2c30d80cf00221ee403684a501e62d140b98131025e36dc053832525420712053c01101e601b40c192a7167a17ea036c0f50022029c036864d262501b605383d90022033c07980f505d604f40b3817d0316026c46881290456193c036928b0dce21ac372812b243a0cd4b7f89c9078e07ee0b3903b1572083cb1e84f68253546c0ef924916fa04ea036c0cf0022129407980f5014e0bac0be88d102ce026c0c583d90c3608ac32787b9251604ac2a2880f06ca04a46f3806d03f609e21b2c0f3019e1edc30d87b902ce004407a8b45033e320cb7f84db23fe0d941e3c59511b22e2c622436582ce04f455c8bc909ed0bae0538011019e03cc07a861b078e23440c8858f05d60804a61836503be288c115864f25163a745128ddb25b20f9a1b2c6e702490bae2c788d107b21eac234951b0f6615141158b1702664b6495a86e705d651243038a3b11a61804553836515f1234e555836516090bae81f902f18f2083c7288e9905d638ea1e3c011019e03cc07a83c7030a100c190832d03be1dc4327928b026245642fdc5fb0f6e181c48f85952dfd1ede82381ef01e117ee5168a251446376c0f7412584025122053c011094a03cc07a80a702ce026c16781250bf6546c0ef924902761b9c4708ac10022077c37380f3019e234a2fdc011094a033c07980f5014e04940cb858f11a2059c04d82cf027a189c115864f251604ac96c83e7067a1b9c55e87490f522b0433a85fa8f53059c09e8ab909ee18041dc474994a6299a1f3d03f173240ba092c011094a03cc07a816701360b3c067861b02fe048c092918f0c9e077c3738391157a0f9c5608675150114be537879d14f90f9e6008748872340bc82381ef25ee2fa2053c011094a03cc07a80a7059e0cae04d94c2814f00440798199031e029c373832b2a364924a248201027224ac1c8432b81e603d42fc864f0656080404d8173251645641c8cac1068b181c82340a78022129407a81990bf2063c5a2819f03be4a9c3278b810656080404d81732516029c6e785130a3e1bd2195c22b019e163c0088a27146a043c81f902f2e862e62167c64d0c96511c0ef410f91d2186c1ac836f144a287c098864f231d03d607980cf094a0b3c07a81870302063419589b120d103d616784a50c364f040088b45033e03d40b3809b021e326c297410f8022186c32c8469059e03d40bd8167094a043c08a830d02762c8495a430d861a1c9c1a28d3707cd03d616780f5032a148c58d40f5859e00445a2861b01ea04543ab42cf819e03cc2528011059e1ea40b3817d03160e441c38b4c87232b5430d86590cb611a43db8391064226c23dbd2b5254e04ec186872707862cba3d4c2cf0f521efc58d47a9859e033c07984a50022186c32c84690f521b3c3d5c135026e2df495a47a987a2100c1968b1a8eaf12949e083d1071b0c2c5af850f19610b3e06780f3094a186c9e08011033e0b3c0b3838d08622d143ab809b0dda264ca288dcf0e42492409d4757802212941678167071a2d1404d861b2782067c297c1df0cae4a2c6e786e1163510c630d83d102e21f6469b89510d0d0e36590838c87c710c4297438d8022196c115861b0cb2121c23482cf02ce033c07984a5256a4a9c1bf88d1032e04ec60f830d0e4e17bc636437f827a048c0b8833d066b40fc81781ef17310b3e06784a50c3606640c783d1059e435c69b868712c6033c07984a50c364f040088335264a077c92489930e4204e43674335833e129432b838d050a4a2c6428e08859f2c84313861b0cb2121c234837f00221294079818f07a206649e092a7014e147c627912b11c22962053c4a5183e17bc4b580a70a120cd2079c0f302260b3a079c2cf0d1a033c252861b01e6448419787df05f626aa079c011019e1a3416784a50c364f041f1818107de0ffc4688b45254203cc3d58a4881e7004434683ef0302061c30d93c70eae2cac07980808eaf004432d861b168a316c367c20114610f8e008868d059e129430d93c1033e0f8c0b3818902f6026c5a286cf0eae326c6e781df0cae463a367c68d278e1f2c3e386e70efe1df495a8ac887c7004434682cf033e129430d83e30f5206541e886cf168a2644a0746cf8c36) (ReplayFast.packedGroup 6 0x6348fc410387220c2c95083b908524c64081816f065e06e44258aeb1a923f9a197c32f15d50f0e57f8b030f1e2c021dcc4a5021d0e46252843d021d0596008802b04a204b432d85d508d2067c1d3816507220b9c2d587c70f962ee48a54391890e059421e802b002209441d7813d074e196c2de848f125606e4895851f04a210f41d7865b0b7a0dd609e833995d61ba419c41658056004412883af02aa0e9c0b28a092ca10596562802b002209441d3848f01ee129430d8487125605943434373a2560c8a0b2c251074e0f2c1d7816529260a120b2c2510cb616f40b28aca86cb3a44221906c850732e465b879318f905961418aeb15761e7c58040f78022059410882170056094432d81c303aa0a4433485bd094a186c9e08487091e11b41fa9599027a0d8c3438c1910120d6407b843d032e5d4c28f912b03710d8e1fa83a7079e1c9c1954359894a09f460c92a1020210d2197cb030f222c02195c3f52945059600892710055043e95092e1061500ae008911f0055033e2498c93286901b633d96a122b100ae079801100da1754067819f0c3600ac03f868d0c92191c32287b902b6059c100832f1696446c4ea832b25163a740b2902f208e288451a8a330cf6043a197c06d0056191c00885d5065e0b840e481db1bde0bd41788bbb06af0264035939d21d10cbe100806d0056191432386490d1a033c313832b25163a74069902f144e287c14b8c2729f62872140c8f30e2223bc14988f483072f741b14123a9f6243a015c01100da1754067819f094a186c9e0802b0306048c1e28b4502ce275419a817d025a2344140967483730ee44a7412789fa040a091c02b094a186c9e0801100da17540cf8b450656059c6e78c350372048c093813b95762aa41ac8b008247033c008806d02460cac959806b0baa0b8417882f31bde1b9c252819f0c364f045a2802b02ce373c140813a8647253c30c83b8827701ac252861b02764f140bf83e2824706e403680cf06561294008819f0c364f045a285d50056059c6e78c350306034c091812711a22d2414042838c32253a140c8e1149106e6008819f00da1754252861b2782033c5a2802b02ce0cac6e78c3503060c342d587c70efa0a0414181b885030b9c43641b98022129430d93c10f8e1df492a9498830700ac252861b2782004403685d50bae16f40cf862704561954098815b02cd04be55d90b1160100ae008832300da175401589d50c3612940678b45066a04b49e0819f025d06060c08373153a0de453541819446287c1ba8a34825f27545188201114a060454c80dd81ba285a096c01d2b9100ae1958011168a129430d93c100da17540cf818305c200ac3288c3502b64904704402b80da060c6f7801103b6074c067832b168a0c8cab68281037204bc0c78201005604b4633428180da060c00881d3019e0c8c1ab4183819e0cac0088b450646129430d93c100da17542eb819f034a189c0c182810ca230d40ad8e9c85030cbc426830d0f1a28c455d8a9916022b2c36e830f05ce1ab42d58b18830700440678b450646129430d93c100da17540cf81830ca20a020c1cb3f00220694313830d0f1a060a1abc1b906ca0d5c1b6836115410d5e536835714dd0d965128a1f06aa289a0dcc1b9205d0cd63ef832913550cbe1b881f5144e0d9c511430da05e03d4a7d81b9957629e414b8a6280570264252861b278217540cf8dcf02e2555461a94a7026a2384186801d005606e437389d522561f0c1a28c01167106e60ee8331065244ac3e18345180206e48234323894a186c9e0801100da17542eb85bd033e189c115865502620a060ad86ce83072aec5548a990e2e2c020adc09b02b504c61638adf1a5a33fc095c44324dd0486560904718022af45378a7d063629b2087c78f146d01b603680f39a220042036c0f3021e033c19584a50242192c9ab899325161934397806d223604c409e816702560514140413181e6033c036911b021e0484326832b094a192c9ab899306461f7c945801126aa45648f981fb040604c40c790692242142c6584131a43a14cc0b48131028a40fc42681ef13f6330442281831102307c3ea85e70c1a1e5c5598a1101c22a3a191d0470c0e289c5118367143d0486036861b094a033c0088b450fbe26ac179810f01e604840b3843111a20c8c8874125824a2aea191c4a5050a430c97841a1923e40fa092caff0f2e2c0a090c6cf00da186c25280cf00222d143ef89ab0646043c09084690cae2d4494d412180da186c25280cf00222d143ef89ab065e0bcc08780f3065636dc34381a10509043e08780cf01e601b40fd911b0656004430d812502ce048409588e1024e463c560864f066a0c8c0e881f1044d0cd682382cf980207d6537967914f904860928167021e033c079806d03f61f7c88d8d29065600445a284a50c361ee40fa951b024204ec00e802b03ca0c8c60b90c11aa22b14283850f032d048609e817f02420b3c19e832303820744950802c859f411c0f78ccb050107d632782ce824b043c06780f300da07ec88d832b0022189c0fa8ac111c204941008c2683eb411c30381f5144e28d40e5836b144504960fd87df223612940088125026e11a4a8d82cf9b6e072c560833d208d07ee4b88cb10a1a2b120fad0470c0e04be5138a3506de287a092c7df1a521294008861b0f72))) (q (ReplayFast.packedGroup 6 0x3f2ca4c941b04a25074945973d09ae133c088842d21720af2088c4a50c361a449e0949909f202a4128896b004a07c4088868704fa0d641a782d7074907c61d0818903ba24b429640e38022447c008819f094a186c34893c1052219a400192090baa056c0158251283a07c4152838d0c361a44252801124124f04148866901c5044612887d91256250408842a58022000c90485bd00560944a0e9299064607c400882910cd2129430d86912782000c904802b01c73f2ca4c89352516135c252861b0d224f04148866900220944071835c84ff10f429341f180221a44001920900560944a0e80d1a9f60af2001c01100560944252861b00061d4c328864b0ebe03441ca883503be34dc3438329054a089a068c0110056094400187650ca21d7c0b7864b01a21f640718b3a83a33a84a598ea883934ae40188f8b0a6a47ea0e0cf271c524262075c59321190346252861b0006192c9e0802b0ca21d4c3b2848f08d20044128819f1a6e03445a286d101d613e40e08d290fbe305c9aa84350a262d4426c41c188d24924784892509b105be48c892903bd03ae01580030eca129430d864b27821d4c008819f091e03445a286d10ca211a412880eb0662077c9248f09074213e421a8df309b103ae01580030eca129430d864b27821d4c008819f091e03445a286d11a6e1d7c328848704a2189c16f892d2242066409e8aeb09f230dc295843d09b6049407592792ad6424a075d63d291e21ec3f58861220651e479340d18c36000c32584a50d0e34dc9e0802b0ebe19443a98765091e11a4008819f052222b413e866904524a843fa830b0da213f4068843509b2144c28d91f902de03ac383419d81ee049e03e864081ef16541c640eb82d209fc00882510c4e04f44788203024a0e443f08aea8007121c247846908da00440158251033e129430d80eb00fe1a34348864700060b6c16b819d07060e4c3dc81270cf619d41e488350392354495087f50d8e07040e884f32f1200b460f80fb2aaa28ac0f880f720763e5485285591d6907c65168ad301be2852093c61b01d61a44008802b000606741c187b907261a3448c82d705b6191c03f848f08d209440cf84a506621cb49248f090da204e40f8818d07d2061460f812729cd07c603f8351094a19941f48a5103e20e3451b83bf144907c651d80f112b213e46588285081a0a4c63a8a7c833b03ac34680030056004416b82db0c8e1a4403f8251033e12940ce87010cf619d449583ab039207443ef82271aa207c40aa80fa871314bc53d41c98e021294784913d087613ec27c830b0f021b420cec0eb0d1a000c48c802b00220b5c323869100fe123c2348251094a186c19892491e122e040ce8c1f158217bc33b81c928920e34aaf954a83930e240c4817f23f20f5c185419d802200ac12880eb0d221a3400189190c36129403f82d70662191c7848b81090e123c313819d03920eaa1c6c84b00fa3b921b9cc09170e293c4ac8c8d052e32043cd8c90839306540cc8707079a0e320cec07f094a04f40aa975916de0c8c1c88619291e21ec3f587312c7a440c2c88f34800703ac32386910d1a01fc243848f002200ac12884a50c36189c9aa81df1702080c69487df03f6000c194822721821fd4198819d19622b140f9892b03ca141c1d6802f027a055488381c901ee0e44b1e948f297221ec95b8ed083932b9c57685f315d1000e00880eb0c8e00ac12881df0d1a0ebc1d383371256000c30d84a501d601fc34880110c8e00ac12881df0d1a0e9c49581c906631f7c6948227218207cc34540038056055409e80eb0d1a1a440fd82030c8e121c247801104a2189c2c785f915820e4430c84b510f6204c198800100060dcc7f38f951d6a433479a4391a4f23f8475790cd1f1d0726015801104a20ebc0aa80eb0d1a1a4432381df03f64d542529713220e19dc6bc843d091e121c0088251075e04f41d3892b02aa0cdc0e4839118aa58f4a47887b0fd60cc488180371e4d0e46008825103be0ebc0aa83a7066e04f41019059096a21ec3f588130662000400183731fce558479a4373a3fa124c73694b51dc90cc63f58813013e3cd48cf8ee483932e1c07bc59518a903ae243848f08d211b4008802b04a2067c252861b2782196c2de85d501ee0b2416b81d30392076c075838307260f144ef92a1005a0cc41fa8373106a21ac3638bf50722061460f81370cfe05944a28a30872314ac07d813702e228ac1c8903b129e3e5475a94b71e690e46575839120a635dcb1e43918b2a41d2198c61b278234dc3968fc3061503ae008802b04a2196c07b81db03920b5c16485bd094a186c9e08487091e11a423680eb06620dce3be877f29324a8401680d109aa51ea198c61b005600441288469091e121c32d85bd01ee0b5c07586271256246452c416594c6059453c40eb894a4f0469b868701d61f1c6b387c281d70b2448c912b067204f442583ab129e0f2c18594a701d635142128e6c820706e4075884b1a8a4a1c77240f7802200ac128865b0b7a129430d8487091e03dc5a28103066a1f7c4d583af074e0cc409e8339243e24aa1b2c365088a066a19cc7c306e505961498a86820700440158251025a123c5a2865b0b7a129430d93c1090e05941f483f307f2040c49583ad027a062c3fa8338820712949e092a11a6e1a041858103030a) (q (ReplayFast.packedGroup 6 0x8ac12986490262242a013c303004d0086001957b004203c400885d5033e1294087911b0222100cb1482f9136245ac32282812d6d04460cf82ef064245acb5b801b0f69043e0878002804300442ea85d70b7a000c0cf861b0c4e00841158253048e192409887b912150086078802100060c0c008819f0baa0be48b596b70052006c178810f0fbe498a010c021004f129430d83072ab64f049ee86910509008607880110bae16f40018627021e008454986692dba04c2010c59f2af600442ea96c3033e45acb5b80270042006c014913329fe23cc47c88fb06aa07ba087c0110baa122c0cf84a50c360a44a0d86690ea248e48b59499021b24ec013925481e3004400196c30916067c3b496b901e20fa41f9812302c6167c0e8968b05da146c18486c881e3004400196b902c61da412885d52d86122c0cf84a5282e03c4181834122d6569ca4c40f18b3e058c3b4848b1a3a15c48b583092ab60b1428d80e382f2065a001c0f30005033e2c99052811701945c08453021d0206252806517022b14868808a80db0434040945321a100ae48c81fb03bd000e008802b04a2129430d806d019e038c0c2911f07d20fcc4688b4503a2141c658822700060e54acf81df0c8a2922001c0cf00da00ac00882510006507407183f307d2447c5a292d9033a06140c5818d0b1e0444252861b0cc24cfc2de8b4b054a03c46db8f37168e01044ad812683a3129456281c9858a043a0cec4a5087a0b143fa40f1804e00840d58c1f23f24302071c011005616b4067806d002200ac1288003283a129430d8b4501c619843a98395106a03c40ef40e3802200ac0678b4500da0944001941d033e129430d85d510d6038c3a980a90c8a0e5441a93c1078a0cd40ee8d370d021b44524802915f643a426793190a55048eaad84a507e65d62078c3290661038e067801100560944001941d00da175443585d70b7a044425283e901c6048c6db82a516ba067407841239206067447440e380da00ac1f983e9019e00441288003283a175443585d70b7a2d14252861b027a0c8c3dc87f501c636dc078833112b21ba451d820f03a1038e4b38910819f01b41fa802a80db0044015825100065074252861b0c4e038c088806d0b1e447c96c81230cba19842fc872f0ea60794299854709a632c40f8827f074a072409e8ab9072212d443d888b0aba3f9c7ca80cf1d6909fe658872f0b1e129416b83a1044e3c2460f84350cee10f4290818f02d209fc5a38127096a21ec430807d052e38cc0a18e40852f4c34a3c84e11d9509fe510827e83934d540ef83a5086a080c09e843d04fe0a5c0e882db006e072425b42db9e3e3f448668f80852f12d443d87eb1116157414b80411f063a8c7e990cd1e410a5e04f8ecb1726390213fc27f1e1a41d4919906c84ff12d443d87eb11160b6c2ae93671e1d07c61c7838b03be1f7c69491211775079630d801104a219848c781b103c9048e036801100560944001941d25b2447c07181110b7a0a9400885d50056038c03682510006507488f8b4525b204440cf84a50c36048c3a980a90c8a06c49e0928b0da214ccb9e84d709a6133c0f8806b29263194959920c83e306c42de858f03e22b2c28f842d024a42e49598777125619fc1d28165027a0b7a0f8c43d12d600940f8827f074a074c48c81250cfe05941b2427f871624ac0ee815b925a0492091c0110baa16f4036802b04a2000ca0e92d9223e163c0718111094a189c99f85f902464a2c299815b0a8e134c13f81d312320e2456087770cf619d44958433075610f409e835905be0a5c1498a8286b31d2453242df85be41b4b94884485bf4a4c9bb8f0e85b73c2c8818e8e84ff0e9c49582df1581048e0d583bb024501b600180e3022200440158251283a129430d806d207609fc32e86610eca1d4c0b781e50a8e134c6588c8f2242077c78483a108764a3433b838d1441079630d801104a21984a0e918f003600a404b81e5071a0e84474427f805600442d680110056094400180e3022201b4a0e85d7157216f40814111802200ac128819f0c36026c0ac928b0f72150c2a28b451b9e52642dd406d81c60044015825100065074252861b00da197433087650ea605bc088928b0a8e134c6588c8f22423c2421d86750107449404196bd0f422c1a088c01b00521c4c0f087df0fb101b6071801100560944001941d094a186c2de85d704fe01b43a980a90c8a566c9e093cd29324a2c26b973d022201ac63292b3069e0e9488f83748223191400882510c36044411482f12b3e2922088c1250fb219fc3ef816512b22baa036c003002200ac128941d267e0444945827f0baa175c2de80e305b601b416f837303aa070c694835685bf246448383a705e21cac1a742db802216b416d82df19de06743748c5485bf241c292946685b72b3c563879f156109fe00880e300560944001941d094a10f416282db0ea602a4322959b29324f3494584d3099e10f413f94c70a510b6e001801100560944a0e933f02224a2c008807f094a10f4162843d0baa09440ad949909a6133c294827f022a241a0adc7250e562b0448c83a68223006c014842f1109038e008802b04a2000ca0e819f094a186c148869125324824a0d8669278216f42ea80a902b6038ca50811103620a9655c81028223067c252861b0d224f0490485d502b6) (ReplayFast.packedGroup 6 0x3e4088828d8f121e0c17886b7120d044648c8111051903e607c9246851b2464823833d157203cc292819703320dfc1a3411182222baa093c4672e71044609389588023009c0018103034a189c32a85d70c86173c0ec811101ea029c008833d15724b5453180f3051a0bfc2f895d8851b154423d84272bb1044601381d90baa175c123822b020606940018627120e0ccc17887890221076e55c81b9868a06e20e6c2f1066625948998197067a147c42680f282230734088837f0332147c07981db160104460cb85150a3e044407981db909a075655d836b1531009e0ea865b0baa040c18680271252374405382ce804f196c08181d5061a17542e787d700060a34053802725aa076a146c1d5000640ec144816483b7241c1a082f315b9075632d85d50b9e175c3eb81030006540ca4d82bd042e24a46e881010602075489591510571075632d85bd208e2ae41b881b883a710ec286843682f3062c19741038b5a0944ab6810302f2122c0b1883882f3094432d85d70fae0b145c08065087a1c0418383030b5a17542e7800302f204c41468353068105e638086ff07ea44ac6a08e15246638b2081c2510cb61754ab680030206122c405816317be263423c926d0c3e15c4268851502f20a240e983f307d2061456492a1069e4acc1d641d3875e44ac0e981c382ca40ea0bcc2512ada122c0b18571101611e45ef865b0fae000cacc851303b616d4a99410384a2196c2ea85cf0fae000c081847924da05e414481d507e60fa495081c306a507560bc8322838726b45c790b882f3040c30f82510cb6175493684790b9e175c3eb800307ea526c15281010656317c0ed82d726ba0a3c950843b09aa46aa081c00304a21f5c32d810306720fa414483f32542586c32f846d0baa173cab68353038626b40ea90b9087610dc60f84d50a1e1b443968385068605e40c843538006586c128865b0baa21acab6816520760cbc0c2818b1e6e251409a813716fa04b219cc1030647094432d85d50b9e175c3eb800306720bfc17885f1120e0a2419190ff0fbd0c8e2de8341242e44ec1d3813d03b6286c05383228673094432d85d50b9e175c2de87d700061e241448341135a24a40e983af027a43fc19c434182ca40ec8958959120e2bac17985090a3e4b3a081c2510cb617542eb83f52936040c152c3f50cb616f4178890706820ad402e8363074e44ac19f82a486830bc418083f5079645441d5912b02aa0a92081c2510cbe11b432d85d50b9e175c2de956d0fae000c080810318bd04060e18217135a493c0ea81011aa1040e3c4828f26ba0bcc0378437120e354421e912b09f2040cbb986d0866b03140c283208663167c190caeb15fe1e54581431b887e182a188c09d15c90c2611c9242860b167485a42fb86a2360a177c70112fd0bae382845685bf110457041e385f6078a16dc5a71a3d0b6624c8c2c8593126c2bc4297892615da142c62712a90a06049845e84ff010c9f241ed8c4e07b213cc4431515094e21f973083f71e345e040ed863203b20f8c0930d8507962c78a4683c70c1449841a7860e0c0c14281a683c31b9ca1141cd840213120bcd1e302f1071647f903e837f14d401e8591033f05448fd419d8d8a264a098c2f7060e089a094c2470579049e0f783dd021e322449587911915048e6118c030f263082087c3dd0f5d043638087250da2134c267852c81f3146490e40f3959e2a445688ab10e2a1e4c3a040f197122b3a068c2d7074d00a643580d0804f246443580d2804300f4ac3401191f624441b588f6800703cc001848b0022186c01086fd217a4824014802705de0be4201402b878a2922013c0110006186c013848b033e129401587630ea248e48b5810d0da100ae001859f0042183c24580112412186c37e90bd0052446c01596c3004e067c25286592b5e061c0be80f90d6e13b41a6883501e258a4345891b0dce0444087850d0b05043e4df96ff021e2ae4548835f1545044654e8a1901c22b6a087c791153e0d7c55740f9a2d627543b896b68053000c24580110042482407c87df05f20c0401596c30c361bf401390bd033e189c307859f00521aec35b876309da0d34ad7856b01aa11dc08786e7038a2adc0bd8123022210ac216858307a6049c0948abd04f22952093d04703de33ba091c84d157204a413c8abc821f0044010800309164824b61861b0dfa03e417c859f0fbe00a43b186b7069a13b436990bd0c4e1bd408782eb07aa065a07cc011004200ac12980030916482485e861b0dfa5b0c31380f905920bbc17d807f058e34b44cc82270cb201f409185670e35048eb6191330c4e5adc48788f911f623dc18d83531222411c32687d9024904465518ab1159e0c6c56640f98022008401580030916482485e96c3094a186c2cf80f91a5207340df83572e2605e419881d1032e1f648ac95ea81f3000c2cf8021002200acb61861b0dfa44cc013848b217a189c01486d30d6e1d8c27689330ad603c49508477021e07145d8894701f2065a087c33d03de297454a8af1156a2bbc188878681e31c3416c86f48053167c008861b0dfa009c0cf916b2d6e006c01481e305c225bc4a6819680570044001861b0dfa009c2459209217a067c252865d0cc200ac03f9239003600a404b81e10fbe1f6441e4021800600440cf86270b7a175c2ea80270042)))) (q (q (ReplayFast.packedGroup 6 0x4d5c4a94011802201cc3b4802100060a2418f80a90ca6037481d904701e6009c1cf87df10ba508a06ec003063e040c3b4848b024a24b41148919256a0bd417883330b3e214407140a98ed202a46008a7881531d8c3b480a902de0494482911b03bd02a63b4818302060494496891902ca051481740738042000c008807304a2194cba18289063e037405480f38f7e446c58d40a9824a1b84496876f004e1c840f0902e80e70084001828900220c7c039921d01f24b64699832120760594098920080e700840018011063e01cc2de9211015203740928321120a077c9aa8b3b1a520ca48608c1e81bb0a2481d80f320b102a6370816e80e70a2418f810100e61efc48280a90642062c0c68a9901ba28c2080c289150e255c698812080e70a2403980a981e640ea039c289063e04944968229150e298c0b2811512ae124c50b804113ae01cc0cd406d82aa04da011c031007a3a82010c2470022000c010848b0ea21da43b1806d0252484432e861d00460fec1f580a91bca26b495081008047091c245865d0c3a48443b187690ea2000c09c8de5135a49ac49d84f90202008c995412980220084036875102521efc6f294990b9e167c49d923709f2061c2954129802200840c1876900da411c12381291ba20512036c01100da1efc0108003063e0cc2081c7bf066101b600880210ec61da43a8848b048e000c03692110cba187409c8211042e040c626935482730ad40ef9661189901b60c18003048e060409c82b5042e01b20c1c7690ea244e40c1885c8273000c12381810ed248d4b30806c822f31ec6528797195101b63b48003063e167c64387dd03de313457989f915590086ba18021022e091c008819d00da3eac82c819d07f6091c001831f157202a4101971703962a1c484890d1606125499a866710f2207c29a905e8153077c376957e80db091c05489530d7e04e41f583fb00d9067612380032936060455c9059027206e40ef819d038506e6101834503964cd443d87eb1d1a440c7834139957216f40dc4021822e091c1fa949b15720044001818120b2008409c82030396125499a887d1d1a25b40e08041277a3b44a6b8f9483973cec7cc909f1d7600f4a5c4139a64a1d4c0ef92490716111c09c838d0e3500862de8021092a0704020958e80433cec8568021213d045e123800300220c7c0e5838707ea073499281170f7e0c820e6c01103960fd4123800312a61c7c1fa87bf070e0c7c19081178316061409b8a79160628c45228aa906c2045c3bc8fce8397091c0018011063e060409241c3856a4d745b1412d826a04dc1c5812c830324b4b4a82288267164c85141219e5a428cbb18eac822312cc43d888b13e63ccc77181430d05040e2f8810197020dec21d40f596022c0c3c7879115fe145457540f381e62a1c1368f6c81e73cec856909f24ca3aea013ca6315760a5454340118022009c0b0928c804f004424581030006009c2eb921d01f213a4278865b0cb249b412397791b1e44ac6f2406f891611d429f853d29321962013c103004e040456a80032c36004403781211a22446c0798b1b0916167c39f90470006586c0ec92150176044474e80f48223167c08885710a0204ca090cad50006564c24587d70cb655b432f85cf242a187c08882eb0876019488d80f3038504462b5818b0ae50406008848b048e197c30f80272ada196c2e785bd0fae0fac1fd95030006040421e81110b3e15c42b5813d127635049498e148223000c01380112c3603ca080c2c52542040421b935d056d03ce2cf832e804f009c0818111030200446889047034a000c55c812101e607640e58b1a81e7122c0018627067a4b54079859f0e7e3a7489995eb14e215c2090c48b0c4e196c4c6865f03a60482088c0a7004f000c14681810022040c08880271232122c0e686590c3e076c19e8349079a58443ef92b5270d076e0f7859f15d5073648c848b034a189c2ea89070b3e1cfc0e6411189161f5c32d956d0cbe173c2ea84790c3e04420e9c61f069258440c1c30329750606008848b048e197c30f865b0baa173c001898d2ada1f5ca818103022244ac823859f0e7e15acb08893b01a60bdc17041118dfe24644948ce1025a301a07acaa916020d7c54c406d843201b48dc4011a23e34440018103002201bc07a824722362c6c07a82470022040c88d8ad5000601bcb0d85bd0bae485408881da826705f42c14111abb228ea07ac0030206004403787d70cb616f42eb80f50d7e2e04011811104062c5c0998d6b1c4a385416f8d128267586c190818b030a04cc1008f3682230bdc1818403060e000c14782b681eb196c2e787d70022040c00180f52236540c1f5810081eb000c08180112c3603d456a959302ca40ec817817903062df40c040f580220fec1f592a10cb6173c2eb85bd0fae000c081806f2c360adc9ae8c1f086e10f419081b880df246443586b90baa196c0938247004e2b5488d85f1254e074a008c10300221bfc380912b1ad635047168e25208e125c0a88591134e281c01e84db243a3852008cd110021009e013812716c224a422986b9135a5302013c047039e286a008c027020600440e5806f01ea0754580406f8006091c3ef8789039e049c11581a50c4e25c407c81f700de307c0884011804e040c0088b1b024e091c11581a50006189c48c92a70fb6) (q (ReplayFast.packedGroup 6 0x9b43bc8493027230bc136907f140252447e4887929d6434c8d98e988273165480a900b292221d4a7b413380463d7c011878d0c4e0b1c008802702423fbc2498595000604cc259887910e243ec03c8e7f2e223eb203cc49309661014049844100aa01e2099c4930b2a123c837949110f2434c43890fb1f7e53ac747805524250486013878d0c4e0b1c0088023000604847b5800322e604cc0b08ffb209e04ec2ca859f02723a7c16983dd18c2421463e413b8c4e0b1c0018255285a28a409c861f0c3a343c49d4133a0e63de480481391d2d0486013878d0c4e0b1c0088023000604847c38c731eb504862ca8121092604cc82784b3110220cca1f813b07ba08b41508207274a3a2a09dd08913764e9474f41338126406481384052922336c43d86111116218409991db202104ce247825518350486839907d1ef240240bc971116ee3f1a039d1432811009e2ca8493004e01cc0908cd11d810486ba885950926334477e40738006008c3c68627058e00440398133091604847618779092616543c684b310f221c487d8ed70b3e32e418f873e8243009c00180230f1a189c163801100e604cc3bc85951ebe00ec245878d0241009e00180230f1a189c163801100e604cc3bc84930b2a04ec0c08ebf004e09b4259888110f222dc438818283033d342498595096621e443890d3110222dc43d87eb0ef2122c3c68003004e09b487188e3230200041158611101619744f585bd05b210f44eb413b82661de42ca848b0f1a40047748f4f007a0486090808e8267124c2ca8ffb0302165409989152ea23c92099cc7320e501ce0998c7300e504ce3c68627058e00447a680230f1a189c163801100e604cc3bc84930b2a000c01384b3110221e445b88710b2a04ec13685950307114c16c413ba00a548c774402796061e2490b961b063e5444a1483b1043e2aa455d813b150e2914531802705860c5c1f0826f02da368486e4133800631cc09941819ef233447674179a0fa26ec74b4165aa4641f209cc09309261654202844100aa01e4a2141338926165477a8103a92e409a039c5950f1a189c1638011092612cc43d87eb1fe6008c9348efc8047008c247931b2512093409e815300e6412400181031eca126404990530a6a164c4464103a14604cc7c68b771fbd01ce011848f0f1a000c126898d25124e4c9fc931b052219a4008807302064b4c01789f6820756548274073827a3fc4081813d0b2a049c3bc8cb91866062c645807306de335a093d0271cfa1104a594103a02a406429a8ede8047040c093878d052219a4008802301ea122c81f8eef05a6000c79687791e3e1e3409785c91992499c63441278206000c011878d052219a4008813918e616540938f248273040c011878d052219a4008859500063bd4093c77909161e340978e6282071e3414886690022008c08180f5207e049c09c816503021de400180f5207e08e43c6848b025e17246648c332a32194c66b81790ca603d4245878d087a167c08991bd0e7e3dbc15594fb069a2daa0c0c1031eca040c093813923263a120b2c23900063e348c98ead02ca05e60a5945882cb172411c843d237a080c0a2c2d31a2e431400241398f1a0a44334801102063fd2093c10320910486115898d1cc5040e00180230f1a0a443348011024200f44fb8595007a03d40818f5b1b2e023a090c0f50b2a04840818126825f5de43c1831f2e11049e01d8f87210608e404741218206406207ac48b0ed2058c125956d1071008e07a802300063cb4081c779024d03d6011812101ea40fc0819052824f049c5814103807a040a094c5930e72067a090c0230f1a0a443348011211a404c07a8101207d008e3c682910cd200440018023024101ce61982bd00e6322a090c1272b2a3c9477a882f1e65008e011878d052219a4008800301ea049caca8071024204a48139507217d04a62ca9522824f1e34b0d8783063e544435b80a712520aea090d0972032420c080cd1721e647d207ac2910cd21e3407a407386ce1d1463440238f1a0a44334801101ea01cc1ec802300061654090974f0f1a10fc25a887b110221f43f58861112a25b40808de31dd638d477a8ef1006e4ef4ac787790e7218043d14101a8124d9c67e822b0b7a196c39787a5020205443bc902682031de48084023a07e0404011410382a21ce416a4023a11a3c7c07587390a6a008c0cf40738f1a000c0818073014d04863c68595092612cc43d887d0fd6222c4b68121025200ec68b8127109a3a649de8f7a8253378c9908e3c824f345c1068e988243402c80a91f51dd9040e001878d051a04bc114892d05e60bc414782ba81eb000c030831f07ea03d409241019d0a075c7fa40f587ea092c03080030301018607a80610006586c1e1848710d6353c2e9944481eb029c001828d025d03ce243824b07ea196c4c6865f0ba644ac30f890712320bc4195406180060184071c0a72c360f0a030c01101c6000c37f828d025e2c04581886b065a0fa43c886e300c22bac09387da81c7038c001822301e6029cb0d8179147628c4bb88b0101ea155c56b40f38446000c14680f3025e2c0407a8a6315ae0e5cbb88557146103ce32d86e310d604ba071c00304960fd432d95190f0644ac371802881bb4874699871d23e502a62c88f948023447c688801080e70c7c09240218ca2) (ReplayFast.packedGroup 6 0xc7caca80788267008c14882af0006040c3bc80cf02ca04fc3808132827f1e3466b879f0f36322c0ad8cd4819f040c3bc80210006033c0b2413389d60446243946919b1040e010807881c71de43c6810281bb121c4f6808928090086071802302660084843804d0676144c85b402180061e34071831f2b2a044409980e30e5e0084011859f0926165400192d901ba0614a4b9504822304cc001878d01c60c7c39780210b2a008c3b4875325b2565431382c7000604440aa813f0446298c5188dad2ee20534789413f827e116438287032d2d04fea5f964e81e72edc5f1879d17c9038e001859501c61de409f40e38b2a2bac07980230f1a000c07180f58a2a147c87040f38006008c2ca81af15d603cc11580f4835f00840118003035e26948bf82230896298c5658dad088a3a5a014c78d196e0594014878f02b632d20d7c5950c4e0b1c01184870f1a000c030809915d6112c5aa84a70a1206041e1415b9a9e21ac2e98cd8804300843bc859502b5067e2eb914882cb1e340b2415b8f1a000c0ad831f1605056e001813f95d61e340818b03026f586c0534103851a2464291851518d22c440708cac8187008c3c6800322561e24a8882ff05e20aec912822480531e3401440218b2a2bac010822b0046488406180f58b3e037624985950006040c0ad4029827e0a0a010c023018616540018021230a167c91080f48043000c011859501864884243878d131a03cc39780dd036206140cf813d28e2008490882fd26ae00748f984228043165491080f30f1a037407a872f0ba600844a9802908de1c8409b41859e6604ec78e4137833e04f409b947080531e340c28029024903d66c18c1c81e7196c2eb8d8314f1030e01180030186121c3c6824b131a5652061c4930b2a03cc01180030c4e0b1c57592d9244203d469c8ef50186489476793211c8903d600180230c4e0b1c07a8aeb25b2525c7159027018648947c993211d65067e24981af134d03ce0119221000603d43c6859501e61cbc57592d90223067c0888a051e650446249819f022206be502803b204d067e03e8f3302863b8a0cec0370882275a0cdd3670fd6063643d958a830710fc64b4181aef21e0c392847a82f3000c7824027894e01ac3bc84930b2a21e4013949510e2098c2f388e50b1610ea0b7c7eb26cd059665c961b063e04fe146813e82671654575412195aa4e5a061c17107ea48ac06194cd0df5009e253806b0b2a12643bc888110f2525445b88710bce460421d84630b09008e011878d00060484013412d88a64b22013d595004d04863c4951102ee2392037c37906da1e92013c079004e008c001806f0242124c2ca812d026605940b790111dea46740b0914d1f5105be88f8f0482cb165424981331ff6447c0adcf1d1e661ce409dc14f140904ce259887b0fd64bf4a04412da032420c88f8f250466040eb7284b280df009c2498595000650fc0378cd118e63c92037d43f0926165431382c70006413c081848b0ed2058c0968ef51a7201ba096c769096621ec3f59409045610fc68541038006008c01385950926413ca1f81031dea3ccc2dc8e45245e10f4a794127806e110408cc4e126d5040e1488119020658947454119896621ec3f594090456218401e89a7027a110420985bd2422196c9928ffb0e5e12cc43d88610882104c2de887d12da50fc928811102e204b4aaa8d8b247d009e00190570046000c2ca8027024e04646398132827311044904133834a124c839908327a64c6c17d8ea51e4a26d401a87e9122621c421e975d29b614ec7eb41198046009c0938003209e046400190388233101424584930b2a008c0598003263604cc77a92a9048e00dc220837d10f621e443084130b7a484432e81190c2227fc771413380464f4c0018e8b007a122c3c684412886248443d887d0456365c430896d1a16263467e87630b7a05bc9089251066a0492093c0030242000c827812720fa40bc8048133223e3c4a099c739037d049e0598133024e04e49544127a7a6123c4379289027a049a09cc441006e3ccc78e8739092104ce9e984930b2a3a2ca21887b0fd64c248814027800650fc01380f520e63c4c01e813313ee4022099c0031bee058c3b4848b0cd201be0378838804f000c013812198e6413a013c023287e16540018027024205947894121a87e1e34001824b07ea48ac15e9511087e0df443d88610242488c79941218f1a33f42de815b0cb5009e334800320e640641f883b28047009c0118139024204cc3bc8d310f1a000ca1f903f07ba04eca888dbd191504ee628961b187504e60138f65004e048409981392e763bfa039c23300e504e63c68ff51b920042099c023004e40ca090c02700f3000c82b4027804e1e3431382c7002216542498121026645cca1f807902723d841ee84b3110220cc7a6822d0542081c7264139a87e45cc0b084930b2a09b409c84b3110221e441990d325be49f40b4813b07ba30bc14e8e5d045606ba09dd1731d0104e6a0591b280f3008c7af80230f1a189c1638011004e04cc09c91730b2a3fbc03c8e7e8273008c81841338242009c3c68627058e00440998139287e1de424985950966220444a8f6129ee3d9a09cc77909261654247826d287e04e4259888110f2225486991b324fa5814247813b29ee3e94a758e78827739ccb888f9e8273))) (q (q (ReplayFast.packedGroup 6 0x35dc0e68e7485bf571411442d98eea2c02114c0bb2092047c1148f6485ab4e0c44792228187101406191b2845308a4167d60b1d090b0e0a784cc84534e9411442c18bbe170c21f8c9c84530b04161816504510b0e05d8efd045202ec5b9904a858308a416083c11e0216442498aeb0b5609e472342c181763bf411480bb046e124c16096cd1d450b06249859116160a060188e8283c3078414042298176412408f8eff20a614d411b94090fde43c43f4840504522a24152c14d250e13848e942298b864c12099c6292a5902ee1148089045201342db82290176386c15281328057112c87090b70dde139c04b84890ba200aa152c44b054a54f475c42a58896438485b86ef009a122404b85ab021a0a9411193cb17a22f0c2c881cb1d624c8481242a58b56112c87084e709b642dc3778489049e174482181d9012e3ac47c8820f088a00cc139802b215508a6114917f017608a42db804f054907f6249859119a23fe20dcc1130b1e113403284a512d633e40fe899d09f20ffc38793ad037221b20d8c06512d633e427c81b0852b112c2d58c96845308a409980bb09260a52155d24118ee0652152c2232796298a14acf03292e416a114c1330176164482d41c3846a382a05dc0bb0112070a10fd0b71c2e136c21e84ac8177070c02685b70175078646e858125bd02ee0e181e1052a04cc11180ba81eb171472540bb889642dc87091cb0b62087c114859117a203d405d4295838607840cf4229841e082473741e183860134244813303c2537c2db82288507374c43b91088453124c22590b70b7a08a4259887b12be087c6e98e810ab23d82114c591043f3d9c2ac8e8683c3070c09991b5292644a42448aeb0b220784225953d1d69084694087f1104a25e411b8209132e171470582a10c72248c30441b7841217140db41c3a44a070a100d2311f6907f608984590b1e33b4032917f094a33e44b581d109f20fbc3bf81b110da277412e871d18660f442bf8b7e83cf00e458541c38386079c78341f78b8a4baa0f3c1c302663a342498031088a47220e1c1330386079c27593ff04c24f2453c41e7889616ac0f3822327aa2f0c5e88591088a39020f3c22316e65dc453141d9829e281a0e1c1c3009e16dc22585ab15d62b2c2c881cb009e16dc2258acb0b562bac2c88d0503ce07dc0ec841f083a16f42e885d9088a139c6838e4123fe08dca9487e3193e3aca0ecc04f0b6e112c56585ab15d6164468281e703ee2b2c2228e411d3608dc97c95290fe228c44bc88b702063acc56281d908322bd430185ff14c625c457f41d994f219e456b85bd03b218e454c81d501c2061c50b41f7889616ac1fc815526fa0654920870702e607dc0e8841d0a3a486a0fbc54f08ce11a423582c10eae4a849b0921a83cf1114720906b1cd1072e2228e548387013c22581e108d235e45aa81c30395078604c844b009e107c20e85d90219072e27d8d632ab616ac9a481fd1316072c38789710dce4afc6ba41cb8f9630543e441c396aa13ec27c8d791ac616ac1fc81c301aa05c49a488c500da04546a141c396aa13e46bc8d6300d6556c04c91ab2c8e06c42f841c18b4a058c1fc81d724964ffa0dcc2ef0f9104ce82a8133244a06e4244824f038240fc0e1816112ea460c2de85d103b2073c0e5820f1d5e340467f856c838748947428133038606e20e5cbaf16520da41bb95b88387112c10781c28057069c01586d0838742dc0e589750386414a0e5c1cf14c500ae25286230efa4d5c01587c6821b556c6b1810c837348940dc41bfa42e0ea20dcce85089606fc1078a791596298c8b08af50bea17fc57e8aff03ee25c20d8c9a110d904ce91293890446112c0d890b721c2472c36086cd0b62416405d85ab0e1e140c0e58bcd087215f42bd92a116f20f5409941b1a44a4e2411181b90361076e0a8949d03cd075e2d287611b45074e35d974080db05cc19f806c8397088c9c48bd0821b129c0358b551af24e6427f85050b6204346fc4089891245f44f691152342072c04441cd8b8a4fea0e5c1cf21bd070e29a813d02be40fc11a873d112107061158235281a25d20dfc2371dfd06e611882371ddd06c612d8b94835f2b6485b419f8896061685b90e11af216c48e54165887e114c565415b8b8645d209fc44b2692183c4bb8d788223209c002410f8406286a086d35709fe1f04391810d08f5040e309826d093a1b6c6b685f70cd903ce1448c4881db03a4403855e81c703b442a40cf84b629e2061c7fd03e101e601e82372be651aa030c77322624642010c78d0042000c18f9595020500860108023090e1e34001807900c240fc0618789242e5de4b0d82f10cb2067c08789b32c0e41d2030c0030f1a01e4014802325b2008406187892c360a3417c82ff05e20184110839b271203ca061c07902061de4014802325b2008424381330092116420e8515078501e608180290f1a008c96c800300f2586c14680c280f3038c1e140298042008c3c6800300f2033c014877902220c7c8c2917f0267088c9c48be68223000c3c681650046121c09f87830e4a27f2014c0cf00061e3403c80210046387c7109079005245fc2758ead243a3474088820f044640fc18f8be707ba1e545db87bf17c500a600190790f1a008c0148769207e0f7463e917f1d5a446c1078bd080f3008409980030f1a) (ReplayFast.packedGroup 6 0x124c53080a30fd621ec1739483266a3d8c05187e921a61fc445b826d25be52bc2bf85fd0ce10b9e7c3927f1fad0b8e3ae848b08a633b42b5853108de11dc29e870b298216c467042c9805609e42d58003025a114c032802b00060b2417182e705ef05340a5907e85cf044c17e907f1f0608cc13694af132e080c5b2901485c7124c5d290968593114c00182e3092a114c16442e38926060c7ec859104664222164c1831fb2164497a4279a0663bfc82485ab0226000c13c848b0eba043439f903f05920b7e2299349245e35e44bb94ce859301f401e8233043a029213cc5ab08a6000c0e083f90ebe1f2c3e3870b0e1e485c058813d02aa4b2401e809f043b152c3f441c1800640fc0d0812d0466000c82b81c11f1609b410e899720390706119821d038248ca10ec0471436080ca578f64838308cc42d85e10c0652bc7aa410d891616ac3e783f902c614fcb338ca081630ea41d5825105c500ae03c903b0056033c0869129021a41dc3348a4120e245cc74a85a5016240bc0e08e6b1f89070601b8441092659cc1a5410da0ee41ec9d28e950372013424485910a6a025c2d5844b216e438437784db021a3ddc02a821d205e053c2ad81c11112054c78a8fc4843b093c10e90068383112c2c8844516b506e674a90770b22124c17b9070819f00ac03c903b019e06e42db804f038235a416f41b9a0ee16947888493148241c40dc8e95038209e48668fc484f340bc788803d02ae076c3f594ee837341c42d28065087e06e481782790d5e3f1213cc4530226055c81786d9276d033e03c903b0056033c83b907b0b22489474a9077089616ac2228ac6819f41dc83d85910a6a3c449d1907081132c3c0448a06810301948a2402b810201e481d802b019d040e999887b12be222c2c885350aba06d409e84db12ea385c115882c811308aca18402b809a12248198493012e19a42d58089020616dc2258e93216e4384277810d1eea024c02a844504f24c8425889c7200a0b2401595e8820740cc3348591020609e62228294827730144f84103809a112c8708097091242dc277810d0112393c049844b21c242dc2c885350b56040c74b802b052a088c8e58bd10bd617f465940cf827601e481d80810cd209e4173906f091a058405880ce85cf0b9c81940b187f2057c2d580b085cf124cb0b427980f204ec13c9030852f2344920897c84f340cc2c8849304f239fa09dd3a5010102c605893fe81030a5c04080792076070409d81c105fe3c3a09dc07902760a5c24982e71d260c0628b96cc85cf0bfc81d41b1827a595c4a2413b852e020403c8669207604ec173917f073611347878ec30a6a16440498d2707f216ac0d889ef27523c4a173c13b0cd23c2c08f8ec30126019469383f90b56114c0d88f130c260b9c0dcd3ff0372075a173cf0b080a3c3c21f963282770b9c09d81d727fe01949cc42e7a44a19a404883f9092616ac229854f036257dc839906f0a6a1644081429780f240ca0dcd3990277119c23787ce810301e481d8081037204ec81982971df244fc16fc44b22e2477a14bc4931e163a3c89f96cc837304ec8bf81b884b31c0c21c41b99e1644fc0dc962523bd06e6785813b205e3dc40b28fbf02ae3c2c89f902f0296278209dd0330cd240bc0dc8f0f0e7a04ea0dcc493205e44fc0d3906f2d9a3a4c1cd8f75205e069c89f8065092600e497c8d71011e1fc40dc897920fa4b1c2de85f50bfe27b44b9829708ce4e6450142298082050406693eb102222c20edc4412a81073618e9408810301e40409032834f44fc05dc5350b22076a040d5f91df101e605d807901024132067d42b1db20962040c0bb010201e411480cf02c2123476c81cc8223044431c4173887a179c6bc410393de4ea2067c079045202ec06781c120a102b645b8102810308a48b980ad2c4a033c05682e700f208a405d808102e63bf424984b310f2434c58580011ec648c47d841738b1e3bf40b18047046e286c101817310621fac6d841738226114c676806505420a6c1ec8957094a25ac67c84f905bd020606780ad05ce01e411480bb0101043e11b92f881035524023849301023c9c695817281031f9c2a08163294e552411b92f9046e011c3f887eb106621ec258843d0102255c087829a8103011c0d395d30101033e05d807921022742056c229015a01e405d80cf046208dc77642e7817601e48244165a89a1fa49dd4079823e0c047b480790602059420b8e88837f00dc54d40b183ae1d8424682e710da25a405881be82cb059403c4301ab8a01e217cc00124610b7e4a585e505f2304c1e8417382e6286a03cc07920a90b3e22193de839f184c6c6407980f2047c1678f6480f3416403c811f1ec901e611480bb02b645cc03c8efe82e7084c2d281570a82529cae9898b02e6252a03cc0471436169411b82df00f230740e785c3195d01e62a48599113e2284465807885bf4ffc26d85c3126d01e611b8203007a51ac3f888330536099415087d512f235b481f83db0b8643dc03c86150daa17a43044229817608a416f9095213a423c17fc5ab05fb164457540f384da03ca16fc22905be416a17dc4932c6d0b7e17882de85ef11049d0944285e3124c79f42eba74250e216fc22920a90576117815c845302ec16f904b04520b7c2c880bb15d616ac82842e1887a4cca0e6c2230bbe)) (q (ReplayFast.packedGroup 6 0x5cec82b40eb8022000c04585a527e200f482a8ff50b9251ac0e687e9027a055c2a540ad846e24da010d3a5004200449a480ad0d4a19dc9f140ad800603aa010c0ad209602b40108efc83f712545d2402196e60082056c1fb004202b40088ecb0226125c0fe8f3304da114c04585ab087e50e49d8887909b6434c29892df0f5a0a24623857f187907f600195c31e6102b601081fb0022022c3c680ad1ece5374023849700e2044c2298a1b04060a24073843f1fb250e45869671046622044c0829e815b07ec0108003015a344424b8c711fb107ee01081fb03fa000c3b68f3e83fb07ec01081fd2b8a3b320fec4971e7d028e11b80a3014107eebc18020825f01fc09740ad815a43520e1c26d1e0907064c587c482bb172c13f4021a74a0044010878d01171aac00186a8804341240108003011603ae089801108a658949a48b551af202349ad935f09f21aa438786b90b5628e2045ceff00420704075804704a2286c10d821300060044354875f00fe414c0a6928726da16f43f4951b2282152c036808a81d73d94001806727e20d44a0487f10fd220cc86980eb04da438c96f829d29e20edc6518859132e36ac02d40eba1461bdc810402180221a9468880110d5601fc097903f00423ca478f85e11ddd008681f802101d504be032845312d61c1427d8ac5131616ac27c84a5086e33e408989a1199a1c3c110808c80434f6481f94090fe225e4010812f02ba407a097c5c31ba503ae847908d20264cec2e287f112f2374a010c825106625e485081c32039004609780eb002245fc010412f81d6008c008407387ba01ca075d22501d504360b591e726f61a0a079d2d701e503ae9d280ea81e71e340fd82d881d703ac079810d20e234448038f11007a27dc008410d81e604bc08680eb00221e340fe96251ee107f67858497151a12cc43d87eb14e64be2097c0eb2e0603cc0978ec30307125cae1412f81d604bc008415b8b86256a097c03d087e4fac431887d06f90436079810d1e1603ac008878d151a309480085df0b8a32bc2cf906f029a2fb2086c0f31df25c0c07580f32cfa3d3c21f87d281e7344407980eb00220434791812f202d043607980eb2e06043477997511d9904be249859519a1043601e80eb01e6004408689f7201d04362298d6f0b2a060c2cf81fd18e103ce08680f31df9043e41987d52982179c108410d81d6004401c8c9481e703ac2298d11058103ae8199055209203ac07992d702b503ce075801122e61e3481f87752cd503ae07590492e063d92075d0550022043477f80eb0b3e058c079904881d709e411b8039132a118c08780eb21ea4232087c463021e1fbc878821c821b00443c6903f07ba08d439b810d1e3e04bc1528edd019a05ac0a092b1103225e4af242a58b3e114c08980110f1a055c620915b011904be3ba81a111b232245b8818b196d0436008903f021a1cdc11a83dd0f1a04ba13cc73520a508761529052825f052c55d8a79160228c40ab9488821b02cc087807d043903ce11b85c3039903a659886eb2ca5039e136905c81b714dc06691e7233e157c07380e9169e0c4c424880d26b102c61f983e9061502b61e08f82815310d4a628c7e814702b43f84011a74a0042024c73f00f900460158113002245fc0248459073648a468684db015240ec783800304f25db410180b10146556481440b19f3242b48f6902c8153000c22c81130b5633b40248d0d2556174c2e694bf2452121cbb680652aee10e4a60850308e211ccaa986d10e96197c8f287ca814712546689105015100460518453022600ac06d80b11e4e3cbc008922f1af2023477b85e704060c6a008cd3d1e5e3b4400897511ded02c6229802b2076000c07992c90c4e0b1c2458003002204bc058909f1f125cec80d40b18b3e02c421f8183235e32a47ae857f04da59c2079c279269223446bc81710cfa05a47f094131415036e05180db1e4e3cbc1788f3481b7028c81d84530056036c079922f159610fc08640f38006189c1638011021a00e407980b10b1e125466889a7029a40a206dc4532126429413c88d1245e05c40b4902301b63f8213cc0032152388c7c7801104da265c811410da132378480d40f38162060c8d78591205102c67cc97512059028e2d58453022600ac001862704f20b1c05180b11e1610fc64b85911e1e122c3ae810d060a1cfc16f902f0b7a0b8c76b8ec30082136c0b580cd02824f9c20a40b18c4e09e416381130b56000c058848b0eba0434182873f05be0b8c26d80f31e4a3b1c53093b51db503ce24985bd087e103c431887d287102c613c85ab000604b40588f211e4a03cc76340b188a602c4229843f030616441648eca81e7164407942c984da310a058cf330b22060a051c02b0c4e09e41638453022616ac6768003014602c4245875d021a0c1439f82df0b7a0b8c26d84e509da49b432f822b126e3dc493f8fbe816309e42d5800305f60fe43af87cb0f8e1c2c3879217016204f417e819b05910bee13c82fb05fb124c5d2906e85f740bc13c800305920b9e66e958a85935e0c83e40a3805609e42d584530006028c1fc875f0f961f1c385870f242e02c49648289027a0b244ab8a8685934d9c3f582fa814700ac13c8627058e114c08985ab19da000c164848b0eba0c1439f82df0b7a0b8c26d84e509da49b432f822b126e) (ReplayFast.packedGroup 6 0x416c78184930b6e013c03196cc8157124c17f8031015613ac2db844b0c1e48746c982f10b1e269cb6680b11b06052c15240ab85fe124c2259247006202ac22284b11ae221ec18492b685ff3c0417ec4eb0b6e112c3078d930b3e0bc62e685d309d6121c5ff933d25950bae2b98cc5170245aa166cbff23120064b85876681ef124c17580f705990bae018849313e502c60188497134e052c17540ab9efa4c848064009801239fc0558009206102ae00480ab0422112c5628b551af212ac001806b013223440b880fb0162013489190b7024b00b40e39114816312ac334955b02e205a427d84f500060bc405884ab00064d2433b867f0056165c092850915d50bc6178889702910bc6525902f0fd6222c8818ed71e22164496041f983f242da16fc44b0151084622592c882df11144419434815700240558ef904223d7a088c49702dd043e34d975280130024087811083f70b7c52d41118cd207ec08882f11d150bee8d385d9193d0bc625580030a920b8e8e082e1a22a091408642d98ed60d0c1d241119c6e15240889490842712ac0018e8a83f707ec055c04d0912084c05541fb83f638da088c87b0fd64dc2087c0090222043c16c80eb889603aa16cc00902220b6408741fd8e5207f216cc44b16aa13d46bc85e70cca15249a4826305be0b842c888d102d25d7424a82e300620b6216fd3492eba129c04c935d0cfa0b7a171c89d1dc10b8669a88b705c10b7e602925883f3121c2e981f8842704f4171410f84260b7c08742e38896481c870410f809a122488a9221045602ac09e810f1ed10b7e10982e305bd0bae9908ff085c74454115844b216e16f4963897905c3220449342dfa22a4884122829e85b305344d342c9a6423baa160c44b26150a9624a8f51244e5b3213cc1f30449084e13c844b03f63b0430986270cca024c2558cdb088a084c5cf89c684f3112c1528f031d82491c13c42a5892a4d1a14fd3211ff1043e24a85911682043a14ed5f102cd07e693693b28223002414e811081d735e4035809909120134ab490e1015607e407588d0853b1524a6894e31e0a4d2413b975d11a2129c035809909120134ab491b511da00b407d91ef0876485470b4149892616442c34135a26e385a088c009022204d40a482111e090a566ee881c8293538c0a4427f888a125c2cb9218829304440a48279a6423b9a0a4c6690291087609d874f0eb617448d38dcf23fe13e4a2d42138b224ccc4e2829e8293052434a84450b220a520a4c445092e12c443c90d3029250d476a41d3a86a3b920a4c49700aa1114258887921a602dc0b4887b1116052478391db1df50526252844b058a055409d85d10bb2373c45292bd2d4d04ee225804f115a107c0e8846900d904d6004811129c63b02088c669244244548e0824502221524086906082234454122822b009a52a48e09221022204d49908ffa826b152408641119e9a17141068f610e7a0b4c088410d894a122404b844b216e438416281d30dde04ec8e540099d0605241098009233a3ec424a859111a205a48f3889d102e13d443f82e116a9002600495890441002609a8009021904d600493f925ae057c10e854916da184c47388eb19b500260a99289001241340a991c5092a3d8c7f9903d00aa252411d88a712f222a4869888120a202dca418401271d00260a99289238a52a4124801d015e11a409a8169043a125429a949110f2434c00480b71ec505260a48e82843f080ca7a421b895609e20a4c21b043e084c10d829d09560a940019017238a3e1413f8fd5208605245c842a5a032447c84d429fa73e21ea14ec21b053a47147f9429d84fe04367d8903d1ec61cf40a4810c84ff4b5c7a98fa102862e4213cc003209908867f9821fa6423d8a10ecf852642405a10dd4d1209d084e5b98efc8423125c9a3420b9be2440a0fec72b08f507362558003209d04be39e85cb25c604bc43384630c6d04be9bf92e2825b18e431a85bd08c62734210410f8b2214d410f40eba3de00b2010d2250017002c096800b2e060732008ccdd279d002e0109031025e00440458021021e07f4001820b22e63c4c00580eb0421002e8b985a50eba122c39f8ed7087e1db4761902f028212c4005887884174e941054211a35e3ba2105c10f004204bc21f81fd00061db41758f0e83fb043c010812f274a3b0c0c18f10825f04bc0e6c021206104be688812e82df12547bc412f8022022c010810f025e05bc81793ff09b600f404e843f27864dac46d84970006459a0b7c16f007a10fcaa788bb22ce000c7bb416f84723fba097c021021e05bc01e809d025e10fc8b3954f24661a220b7c16f087e000c0e6412f802204bc045416fa05e00f421f91672a9e4f3ca82887b02a205ba0e6d02f007a3ffcaa78a411e9e082c7ba410fa0660086688802081d7000c245875d0b4a01fc128948d0f9e505c90b853f0a7a546c3e286ff29310086010917301d63bf4075810f2692098c4cb8ff2821f03ac7b180eb039a043c827973b1fe5043e00184a5209a3fcc9408d950fe210f408741cda09203ae0109173039a03ac77f8ee72ea23b02075c1fd01d60084008808b0d4a16943ae848b0e7e24747a68ffb1f3610fc136816b2ce107f6075803d004245cc00188db29920f0421f954f1eb103ae07581cd823e04b6001812c81d700840758f651fea))))) (q (q (q (ReplayFast.packedGroup 6 0x49eb8f828e80cf0024033812724ca41720c9c497006e11049b581e92996163c06f8274824f019c0048f330eda049a033c495002a002401b8441080a04fc048801700ce562c8d7958f0b7e171c43d82e926d61fac9b3819302a213742a9854d1082185c120882b0df2214a0c9c4412b1621ec3f59367092a00dc9b58f6701be07a209fc00901ee3c0207ed1af1dcd03de24a812681d746bc75f401b82d204144ed4015abce002600a8e7f0012005481840098036002205ac627033d002600a8009016a5a8c255800301d61114803822311b6096c106844b171903aeb518ef903da26f205ac009027e02d2004c015001212ac78780eb000641ec249830081d7005400480eb01ee5d0c83d40f7802a002483e849506023c3a075c015001241f424a8f0f006211142aa8d70816b02d400dd129003502d600a801b016a3d7cb5184ab000603ac2228031092e4a7a075d3211dd102d600d8015016a5a8c7a78223088a083493d40b580365a8c00d8015016a19a417e9321200d02d605a8669032502d633480fc8037002481a8015802a3a0c00a8009003601342db8e868037005400486690036534472684a50956000c7438485092e03ac22585b709d6183c2cf952f158a45c41628019005e02ac05a896b086e13ec2f591a3275a4b1408a9319271630641f58ccd057619d44d3808303de3ae40b28e6c81d712942558003090a112c2db84eb0c1e167ca979171003200bc0558e331c6a25ac21b8e3b019a468c9d682d3028204145e2401b8cd2002400a8e8700360bf471b85b70032112c8b8860f09d61214a9780ab016a04fc72c8e571052392a00dc669002a0024743849701d638dc22585b709d6183c00c801b005e364c05f8e8905e2174c2e692cb0b1e33843a88cc5027a269a075c01500123a1c71b8e8b174e5a8c73740158012005407580f720961234a68886f044103de334804d0b6e03da0e5c04d0912129422582c1216e0b1417d40f78956000c17140eb81ee0054334800901d6412c0ddc4a7269209dc03596352ab60ecc0b083fb2632461a07bc015001203dc8258f63271a04747d88e6b207903de0dd804d0b6e03da0ddc04d0b6e3d9c22590b70b7a01342db91c1222a08ac8da813d03762e447f241bb80aa4b1c45390d3040103de910905a803b08ec8204015802a534400e8015001203dc10d8f632096111458a859f092e12e41fa94ca81ef007400a80090cd203dca97859f0956000c252844b0c1e16dc5629171058a44d400c801b086e25ac2f591a309f64b146fc88011ab6045498c938b030e11d4299817b18323eec66682b30cea08ac04183d7066e2c545fe40f79ece12ac001905b00622c54115938107ea03da00ec01500123bf4a6884ab0cd2129478080030cca16dc225860f0b3e00640278ac5058a10dc89a85eb23464b146fc8d5b030e4c649c58ccd22f219d45608ed11a7e3bdc69d8445040900560048669002a007477e904b209e0eccbae859f022a26a4530820a8323058c22e401d802a413c004801520963bf42cf801d0322249c43d87eb220601f40a589cf1ef506462cf8df1220604f42228055092a00c499a8b2310f2041486992a5032100762228f63266a21e48698031092a35c411584ab2972080c4618263003a0fd4a6582b50b4a1a8200ec495168635c200ac01500120072078d217074d007609f801d01e105ce34d83ec81e307ec82d401da0ba3c0400e804f094e01ac04c975d05bd00769a48263003a1fc43f588b710f634d40b99334803b4cec7fb4015801219a400e866901e200540c9860f0b6e0064225917109d6121424980ab2d225b320c9c4930326112c2db80190c1e45c4275848501565b3411e823f2021064e30785bd0c264c0411e823f0b6e006422591710c1e13ac242952f015643347cf40158cd203c424980fd1d9e184c22591711d7e183c2de85b7003213ac242952f01563af4762823b258e229c455884f104600540dd40fd8b6e0064307844b09d61214a9780ab01fa3c747358ee281fb183c24284eb0b6e006422580ab2a5e16f48b882c9124e21ec43c895f21a64b1ca1a96aa81e33d9c78080f101fa08ac31384ab0d42111402a803129724ba49a040fd806236ec04740f181e23c0401883f7137a08ac07bc4452772087ca5c40f19e0200c407880f71efa3e4c88b823f0f9903de78084930c4e12ac350844500aa00c49a094b51ae2098c101822b056d03c678080f11efa3e4c11f81cb2d0d03c67808493088a00c42588b2310f621e408287eb21a6440c96184010b5604f48db40bf8e0a0962055c1630b3e02fa00ec01d015502fe5ff82ed23125c2a00ec01d20b6058c27585b70896183c043859f059900762498487003a1da427585b70896183c972921d003200bc6c985d30b9a0bc4175858f0b3a158409e89a7088a2b2c31d80bf2c362d2c1c2872d01e2350496540bf8ed2092c15280bf12560e9a05fcab1159e12d443c90d315a21e4c0e98ed0803b124c7808031088a12c443d887910fa1fac869896d220604f47b3805511864ef459180b704c6080c082816908963c04125848707ea043c05880f701fa0ad40c986450836107c27f801d003202fc21a40fd87ea112c923824b2b3203f4152c05d22a6598415940fd8896121c20d866101fa0b14900410fa42e44ec3af83aa81631d7c08740ab8156) (q (ReplayFast.packedGroup 6 0x64c7378e890426091c24581df040a3a320c9c14b216506368cb818c82e7066c7454049802a3a040b980490036005400481931d0e471474485351cde172c39e82c2834f534472641939d0e10fc3318e5e82e7005471b8049002a002400d815180ee3a2209cce4100ee3ac2041c0171c6d012600d8015001219a40248e8725a600bc00c9289223e04f412684ab0006054421f813901050546200869b261e0ae40f981512cc208920a8c5ab0d3610042a7925f263205cca394139a65a3a32024c015001210fc0244119a61e4a5c2a782b905160652024ce370956000c0244083acba4de2024d5292ad6066cb2e401b9cfe005600480150092124c00d903b010600dc08c947d02c2123401b8441081612ac5208595286e4c3443d816b10c23f1492b84108233002400a80490926006c041803728fa124c81d8f110b2a04e42058493088212c443c90d3045621f40ce85bd09562904a1a92c3037e06b47e2816904062e74803401b8f1a005425580090092047c0418037088219a42d2801b02c2124c015936b0962067426d88790b7a0d2c9a781bd0ade434c3ac811922d605442e485eb2c12170c80341199aa650d46bd401b810616943c6801509560024024811f006e1104205849300564dac25884db10f64ffc3f5902f034e1eec0c9801b1d86046417441938956047c0c941a78956047c2b78193827a055c9b38f111d8608a476b415189561a9208ccec3227e2902024c04902a104462cf856e8093020c3ae80490926002401b844102c216940d34049802a020c00480490956000c20581190926122c2d2875d0e7e064c76181111dad064e0d8813d032506c601b84410b4a1d740d3d6730add012600a84ab0006124c04180090816069c789859f0092046608c903a8093122c3ae80490325069e00a8083001211040d382052075069e2498037088259cc249931f027a3be40c9c4412c45044601b8441286a03340b587f7172e59dc4ed4083802a40d400a8009006e020c249947d0012102c25581b88107020c00a8009088250fc0d3902e81070054004844101060444787815105a213840da4151802a40ec004840b09560542088c0150956020c81d8959001200dc22081b10926510c43d88610826044425581928363005425580832076256400481b10926510c0ed8091006e11042058405095604e4a21887b0fd621849b384130a9a2104315827f148106c600480150956020c0c9d03b0816054600181198d52008a088c5c320f5020e00a8009006e1104249808302323c3a041c009002a064c041811107f216ac255800302a241f40d8819a82a349940044111802a3be400a902f0012064c25580030416124c22081512c45020e255819300060054004844103760fe42d582010222110400d81552996020a0ddd02f088206ec10d81511131086e81784ab0006082e173907c8377110478781a78b2214d42e04193802a002420584ab034e0fe40dd8f11032629020ddc4ab034e0fe408f84410b5606ec0aa801b04033dd49198ec28377069c1fc84410106251494a41a78956047c22081a720f648cc78841a7806e59ec8178f75034e3b0a041cf0f297a3b5a00dc19500360662033c1472ad500563348067002a06ec04141df8d361d74acb859d0cbe55b45e7856b0b664cda041c01500ce00243348083040103f613d93508107020c22083b307f604542cf8199027a5bbc9b340838882082c2498037033a4dac26d85bd0956000c253848b013206041d9859f07f6347407e8247042e077c37380831e0d03f607e85c91de9082e255806b2ab6000c1d9925f02e50816013837c840319a40048067002a579c035955b29a20ecc92f82f307f6167c98c8199027a3c0c9b387eb10f6562c830413f82c6129caad845c802b019c00a931b027e00540338009285608ac6638f68827f0054033931b002a019c0048201048a092401b844102c204fc08e859f0822136c2b7872f040a410c1058e6b1f4d082e82182d3119a05047db4205848a09248778ff11cd63e6a100c067285600560338009002a110400b8493091600dc258936b10f6136c3f593670b3e07a6991807c802b019c0048669002a346c68c8d15092600dc22084050956579c766800309163b3c2cf81e91a063b441be87790b2a21ec43c886110e2104420984db0b7e4c8c75e80950a7614e49a2858909c6221c26541e98956000c0758ece82bb083411d82d302b900560338009002a122c02a8493006e11042cf84b126d621e426d90d3264648c476a4015802a3c0a0edd5fd10f5074e82d80d980064172033c0d929a2019c00480150b7244640f4905c81ef1a54987924104f20ae206cc0f701b2005425580031ed1036606c81d30011036607b806700123d9c25580032e8e38bc81291c501b247c209fc497006e1104431886110fa4bcc0ed40f7827e002410080f71ed50806004813f03a71104ad0922281b303647f1413f8012019c09f905b223e074c7c991af1ead074e7178ff6827f584c24b84951f25019e255800900ce04fc220800329a2005a09fc00908823c6c24984ab00ce000c004803728fa3cc2033c0670012074c09f41fba3ee3fea0e9d26503a507b6b20870f0d4107a68d78ff683a7417424a84412eba12c443d87eb00fa4d9a09fc00900ce110409f975d11a205a486d417385e60bd42d5870f02e5) (ReplayFast.packedGroup 6 0x393471b89151cdd0366013804880f3009c74484ab0006005400480df0093005474140278092036402685b7004d01061078040804f012406c8079004e0b1c0798f6901ee19940e584ab03a605bc7db40f7804e01e47b4844500aa00540048f4920c103ce03c8027053e3da206cc0150012009c03c8f69296e3c0a067c44b088a005400482910446261203cc01500120a44024844b248e083c11196da804f0124013804d01b201ac04c82c7002a002406780790896072c85b8b5501f6049203cc489009a01ac253955b01320b1c14884ab0d4a01e43c6818108960b0485b8d7921c202a48d39215273205649ab8ad52255033e06c8049033e009e024806b004e036400a8009094e0a442258d79158a03cc113897106524a8c25580cf088a045c33f910681e7012401380150012112c222820f2841009e06c8015001212ac14886a5019e124c2ca84b3004e418206fc2910421036600a80090522012425580030421020e00a8009124e21e486991b31ec5012600a80492099012e02589b701e50126041911f0091020e00a800901063bf4a5b8f628107005482680150956000c8278495002a002477e844529c25b3443d802725fe1fac828910329ae01f494e904a80930054024904d002a002414884ab0006255c0418f5300aa501c3fc896d0066270a041c015001207347b184451895012600a8049209a00547f9801500120a4411184ab0006083c03584a7052250fc71386b11aee4b24526843b0c92143442b4049802a00242498ff32d264a0477e4041806609ca00dc291041e384a00ac0150306006a00ac0150105006e02484ab00360a4400a910c8037005400d81a7002a01047454015806e00545c980372c1a012400a84ab01bd010606c804105220124255811f01ed036602080d9027103de07b8e4c8273020c07bc015009212ac5df968f01bf0a4497640d984da094a041ce89009312ac00180491d16020c024911f235e39ba041c4ab0006012474580df01b2020c3b4843f007a4cd465e965481b3036406fc0491c6d036621f804902e5020e21f8041009238dc148803d26625952024c049223e020c24984410956000c258887b10c207ea024c0490272020e06c911f010600545df91af1e9903660418015177e06b2041c01501b2037c041822b2855037e2209335006e12549b584db033a16f406c804901be08ac0138f070eba546c9834083892a129c03584410106441a06cc049002a04fc07b814902b6528402580d90956000c0bc8207037e3daa0a4c13f029106b60248ec081ef04fc07b80150956000c0a481ad0956000c00a81b1009204e488f81788363081c11681bf1efd05e62208f5b1736488a0a4c015006e110424a8bbf26d613847b3413f827e50fc2558003029201247824149827e50fc0a4413f827e03dc00a8179223e12ac00190450956000c1168ffa82f3012409c413f81ee00542558003027e0524247822b0522447c8ce88d1015e4e5c1a3817d05e60b741ad9040829304fc0248f00827f110400a933510f221c4148806b094e12ac0018e270876234427a8169029103de07b813f02f106b620b8f9282f312ac0018179092e3daa0bcc179088212c443e896d002a12ac001911f03264efc7fd419380063daa0bcc049002a056e01b84ab00062e4c767413f802a2efc07b8049027e46bc88f8f4c827f2efc76040f781be01ac253801505221104255800301ee036209cc4ab02f1036625580d881ef389c21d88d109ea05a44f1814881bf110400a84952692020e10782632bc1012600a84ab0006012406f80f70106124c17440f7806e110499a8bbf2caa21ec11582331a161da47b040df8092005406f80f7092600dc22084ab0006167c9b584db1a3a4bf207bca430029037e0248015052200dc22093352caa21ec1158d0b0ed21d7401387a681073dac2208497279e06fc43c829324b501260248627095649940e940498882005499a887b0fd6440c43e896d006e12549b580df22c90106024801b002a0024020843f295209240af802f25ae4e349fc83f5010603dcb1e815b1d62205473d4083892651f40d640418092006c00a80090cd204fc020843f0956000cbae8082808310fc0c9975d02aa101400b81b519ca38c43b68e451c861c2404993352b7a090c43d853310c2529c036924f00824ec44eb922309b616f4b468138832710fc125815503621da494e8493032621ec43080412d3d06c671b8173a4663a1a09fc009087e12ac3348009002a006c02481730362000c09f8082836310fc09f808302c61da41258c11087e124c72f819310f621e44308d0b21a65a7c17c8e308327562c25785951d7504fe253806b269258d413b813e82e7006c00a80090326006c00a800902e6012400d8015001210fc0d841b5802e391400b93f31c8506c60d88e4524663aca0d8ce5f0082562cac7887b0b7a1facaf895611c824cb472341ad9d6e46bc73d41938956000c0b9c1511c6d012600d8015001201240c9811d087e05cc4b0808282e73a0425580031c6e052c0b94193802a3a04004843f0012005400d8049032606b40b091f12636397c00a8009036239340b58e6f21de1a1442f41b1802a3a220d6c9b7003250ac115816123e24c6c87e843f1d124dcc7454193802a3a04024801b002a00243348e37087e052c2558193002e000c0b9419380ee))) (q (ReplayFast.packedGroup 6 0x44075407980f2004600484ab004202d400840898d364c3a016c1a3005901be20081188023038c00880892a0e004404481030012044c255808d000610fc0379233204d01be01e93cf10f61fac04f813d10f2434c44088952a9e101401384ab0012002c049806f07ea063c0b493d11fee527c38c406f813a0d142ca877900de48cc8064089892e03dc01d8103011212cc04789a710f208ac8698009022604f401384ab0012002c0468627058e0bdc65583f5031e05a49e88263056637148c54103804e12ac004800b092e02cc046869b080216ac7e692910a9e05a409e936f279e10f407d91bc81ef009c5d290148023009c2558009001655d407b81032a0e12ac0468003202210fc008410381ee167c046848b087e066c0c6854100f903de01384ab0012002c01c9575013a125c0468627058e03dc0818117011e269c11c813d14c237ec8c64117804e16548284103804e12ac004800b2aea023424581130c4e0b1c34d84010eba077c7008fcd160240f46c081d481ef009c7f940e3892e02cc0468027001212ac005939300ca038c2299195017e46f4017804b01ee03ec4fb8f0681f7002401384ab00160854089808d2726189c16380030d3616ac7e69291024e462c915816681ef3cfc77840e38012023401384ab00164e4c00180e31e4a3bd469c804313ee037c79d40e38012019402584530b3e02fc06f80f7087e038a07bc009011a009c255800b2726008c78340e3804e12ac004800b08a646f403280bf022602349c98627058e257415884fb222623541ea8f070ef2165464c40df804e12ac004800b011a189c16380030d364c742008fcd1a4a328205dc2d324c1023600484ab01be5c0c05d96cf00124e940468f0281bf009c826808d81be57e400484ab011a02de9e98020811b009c7b18009016e02ec05a808d017712ac0108008811b037c24b95f7004e177c071800901be023405d802700124654aba802f0b5e4052046c00901be038c01385df0596023405dc453001246f42e2966914ed023601380091b4e402c05d81650226114c80a8fa1239e0234079c157231643e2071c0df013a009c5c140dfab8a012a06cc23b09c2053c09740cf9a22002205bc4ab01070a44010404b8106012a05ad275001102a6bc090468113009c2ca85912131020e9d2800880f720840db4079804e3d8a02ccf5305a63dea025c0271df901263978ccc804f489400440158ef2015a004c009002a012c7414009892601ec00a80090092009c11b809d0522189c255844b094a016424285b709d6183c8b88019005e10dc58585eb2346163c96285dd0a62356c35e86f10156061c1308ccd03ea07ba02cc05900f101ee00a800900f60a4401386270956165402b407b892601e600a80090092079c01340578d4a00aa024c04b00ae38dc02685b70091016e86981e08093012402cc04b0b223a1a024c027002a00240258493096621e48698881106621ec410895f00f201646788cf500923a041278e6f0b8a082411891d5000a0a8414d830f076a09941f28859103a016c0b680b680f3012c726405980963a1a02bc057009638da02bc08900d62624244804d0132009c313844b05822d540c290b709f6072c06a8124809701e400a8009004e012c11b803112f61fb43f5896d10f6020c1078445228e52dc4c189c3124e01ec18c8d5d1ab20ed402b80588107009c00a8009009608dc521404b80f2012c00a8efc80f300540048291004e189c255820f088a112ca9e8a5700fe1a9404582230fbe34a40988ac50f1a06948b881d12242305c4b8832914262a445668ab128ae03844648ac3106e13bc2648315159e0d4408596fc8097012c00a85590011012e03c804b002a3d8a025c04d0b6e0054004855900f23d9c255804b00f2020c0678445004e02a439e81028153112c87084db1aaa072c7a081430389020e22280150012083c244804d00f2009c1a8824f02be25d41158083092e4ee499084b104ca3fdc6ce8d9910f6220443c887d107620cc869896d054215d403d80e32e01020e22280150012009c7b38f4d0106524203cc079088a0054004820f004e02a48e3934904c6124caf040a9802a0024aad804b052212ac0af80c725ae006c03f82970115020e43e896d10f620841078231006a07da03cc07900d62624244804d2ab6012c04b919d2eb6445417a844b058242dc06a81c7005901e605a8026809712ac0138627002a002414886a500f2012c04180a9092a03649ed8957238e083cb7440d9804e005400482910c4e088c10785df17b60364a1340a98152020e8948079809601e404180a881b309b49dc40a9802a413a03cc04b0956009c313801500120a44352844b005602a412780d900f2083c22281af046a410206cc78d004e189c3ba8015001203642ac8f9281b312ac0138627002a002414886a50e6a1114653404b8956009c313801500120a4435280890152012c01540a98956009c313801500120a44352801a8113129c0358097009a112c8ce80a880f3438426d90b70b7a009c2c880888093009c00a8009096621ec445895f0505009e02480271d110126163802700f20bf4024407980f2009c06c8e87009a528422590e109b607647404079804e01e4ba1804880f3009c03c84ab00060054004829101e6164406f40f39caa390473c9771220a3aca06fc0150012) (q (ReplayFast.packedGroup 6 0xb5c2ec82d92b310a3e8d0918b222509e600891c1001509760088241aa5e04fa11fc16b059d041e26d810683d308a4826413381fe0082098d3d51479038e0f08ba3046a038a080c40523590206607810080230044001844f047d0046008904d010200440f48241056e04c414990308263126c866809d14e626d43f490d325863ec40b4813101661d0c82587ef21e20534bc087ed12da098c2d484a10066015421e9031041e451c1328dbf1b82370c828807507b21a4cbb08ac5020a04240ff886d08d62314463872f13ce4f14343825d2a5a35cc54286d7186104c67d8847f0b5201c4aa4813326461c0c36086ff026237a48938bd9052509060f485a909420204019801104820a3c24184bf087a126c13c81532062083c9ef816b1f6109e603897870446177c13c428f80223bf213cd0311fe6083c596424183d216a425080110d2e130c2418efc83d3004409c4037823a4e340c38e6b03c1004601b801101020b0c78190cd088648cc82d80b32eca16a423f8241041e5d7c95c84db03d109062f18df502663f1201bc1bd00230044040803718ae01dc2218278806f09040088081051e0a9427084830936128401b88b50b5212fc21e922305aa219443090f118c6411c0af9540854b0a94b059034854b120c25086972a390a3e1208081056e097eb058ef8848309040088c57027d0906040960b002202042f181492176110c43290f1027e138416a824118c6078414781cd02ca057c12f428f82aa002c093825f84921a542d5806e848305ac70140118022020424d859f2176110c94a8861027a0902008c0812c1600420d1c1612f0d0046a3780810292002c9c6919903c2004405b41338b3611fc250809b0e7e4c8c14193570c410406453828e81d71c3c298408182023a0c0d18101054a04cc0408e7b0dee3ac2040c2a50346040409980810b8603ac11e885b1d0d03ae73880eb1cf1020608082a5010204cc0d1825f047a172c42d82b484bf0ab473c41a3a8de0202080c0ff010103ae27080ac810305641528133057600840d680eb047a49fc0c3808109f61714229819f094a01945c085df022646f48e788d52316097caaf8fcd034e078408081a285770aec0de425f813a55d40f08f6f0472097a15dc1330bbe0a9415d85c3013a02dc11e9648857701dc152c2c702b24e94005425f84be0b4c5fc4133854a0b2415d82cb1d063a2473f82cd0bda1fbc87887e9080a3a1c0a684e1250e04cc60742cd8bda1fc44bc8237094a11fc87b8611050649fc72f42cb81fe0aea164c2bb058f03fc71b82c3890632fa15dc2a1054b0a9415bc6972b010ad634b84a5089e51d474342ad8b864a1a152d27502b10a860108158853f170c2e280ea852f45cc0ac4293806225ec107916327790a3e39a86308507026c2a0847a84ff08dc005427ba7b60782030d35700c109e628b88ba80b721cc02d4277974e02da13ad26705ca1bcc70b4273a34e457a130c85f28ed09661198bf284a7057c124944a848300c4aa040db8286036a00dc071003501860278060836708e40d9412f847604ba0f1c2f303c508fe86c800284531a3c00141b3807206ca113c6131e09089611b81bc844301f404f421f8a8a4af2036cdcf00d9086e8d98158842b03dc05181c480b7127402d4213837a01dc09c4211847e0292104c03500aa081c92641a1806e110c3d8400d8d3245ba000c209046200340008ae2801b082413682310019002600481a0841700249c8420580124e22100c00927e107ee0048bc683ef0024ad241f5801254520f9c00919bd07be00490a683cf002470e41e1801240fa0efc0091a59076e0048f2a83b300246e441d58012387a0e9c0091c7d07360048edc8397002479741c7801238920e2c0091d5506fe004901e837b002482a41bb801241da0dcc00920d906de0049078836b002483a41b180123ca20d7c009214106b6004908e834f002484641a38012424a0cfc0091c0d067600490908337002475641938012428a0c6c0091b99061e0048fd0830b00247d9418380123f720bcc0091fbd05ce0048fa282df00247ed416580123f820aec0091ccd056e0048fc082b3002474241578012371a0a4c009206504fe004905282730024824412780124162092c0091ec904660049056822f00246e5410380123aa207dc0091d5d03de0048e9081d7002480940e38012400a06fc0092045033e0048e76816f00247fa40b580124072047c0091ddd02360049020810700246d4407b80123c3203cc0091a5d01660048d60809700247b9400d95c60a6c006807b1061009e34f89d28023110c0ae400b9dfe00260718009002212ac0c9808c8013002425580b70956002404180cf00b201e421f800900ca114c05f804b0022002c4178f668017009c2558009001600440468071245a023c6be84010d3603ec46b408f80220024038922d265a3d7202cc00900b2114c0138009095655cc005405980b200240328453017e10fc025803d0022023401384ab0016044caba80df239e5a6ca32807d014a51643f5856880b3004401380091ee2419c22980270022357c025808d001212acaba859f01be46f47bd80591ede3e2411c80230b2a0ab45fb404b801212ac041800900963644004808d00964e4c0088f5e8097002405a801100123b0c93a808f0095038e00484ab016d02d69e98ef8811f) (ReplayFast.packedGroup 6 0x7c012849b046e1d0c004946f01cd01b600f8025093608dc3a1946f0012039c00f802512f61fa486992c302da126c11b874304ca09a43f790f1029a14d4bc0814d004a007c4bd87ed12da08dc00480411bb2113c02a8039041e451c03a810900da0f9414a885880db08dc39e806c804b16a422780a911360284a378009003e02cc05a9765004a425a05ac01f0012028422780a92d0a226c86685a9029a4db43f790f1016a42bc03b8025213d02d62c9978123b628b47f48155208502a6004903901430284054801f093a4db43f487ef21e21fb44b6814d274e05a43f985a9001200e4866853502da3eb405a80b9205e5e2c16d903681731e348698db51b72127448b93a702d20154462815507f2041403a81eb127207c481b869916ad02d681d91db0b261de48178155043e1e0c5b340a9803e12749b687e921a6245c13187ef21e21fb44b687f112f205349d381690b52113c02a80392d0a02d4309898f01520fd40cb810500ea080c31682b30456540498085c51ff902d622785a91136007c0599765004a4132050c0a10b52007ca37844f113602ccbb2802520950106020801e8147013c13984e722d1010602094ad23650286a3790348137110c91990348083007c02a8039093a330c871826d0fee1fac020809b136a0a4400f822f00a6028404e8b348143007ca979767219a3e9a04dc09b003e015487187f70fd616a401c89cf0441026e00f805521c61fdc3f5809b0072330c82180a1014602d49b392fe816b11fc2d4801f00fa4c8c26d975f25fd028e02a86df21c5028604d84492a5e01f45f9822f1fe1010601c801f00aa330c82d801f01420104221904a81430a4404e84490d122c7a029c44300a5026e0a5825880a700e448b89430fee1fac430966d26cd007e029801e811f0534302401f82b2023c00180dd003e04e2047c0530072026c33281cd01460564109917f027e053404781130c2600e40fa80a12916043461f81e102e6037c0aa937c8147014c0de409b80a601ce004811880a703fc00f85a91d06009623e946c803f02cc00f802500ee014c00b81c5087a5a14a378eb109c214d404d405380a60094032c69d2b01014e00f8158804b009400f8e7e804b074401c80a303a209b400f849d004a05642d482db1d1a01cc740806526ce1fc43f488b721a602e40298cfb0bce2bda032c14d00fa273c74340259d12007e099801f08a646f200fc1d1004a007c07f8077007202741018065016a02f427083510b92469442f8865219e201487880db030902f607f813e816b05140f04065843203fc20581bf00ca1004158802301bd019607f80b502e6044c5bb816b0b1e164c8e8819901be16f414e4025822600941fa8155031e0a44334845300ca46f405f918a804b007c07f81e1052219a4229806524ea46f405f820323163f340fb8145016a567406f401f81e610f407f957503c2052c859811303a602f4012801f010902f607f957501e602cc21e801703c2052c85981d30b3e044c24e803903be091c023917b2a26077402985bd0baa275420991130566217c0b482630179077e0f0814b216602da0e9c219016d03ce07f957503c2167c08991bd2ae6473c676820301e605140b981f724fd03ce148866901e507460e981d0828b172411c814483a703fc20580110231074620580111d15066e010819a839b008410a819a82772b54b10412d88aa457a094d77f03c1043611e85c521960292085c213001503be11b898281c704e433181848013004400480ab8942536204dd7751d7101b68d487f10fde25e48788daf0c71002600181bd013601b400480a183ea49fa004c009030a0044047806d219a0562047cd9f0041021e866818480f328c41d18b0080db01b403c802100120044894808f0142078407180870a6a07ec39e844b11210286010808f002244a4004800302be04fc04d80a100fe0432050c223040a050c594409b80120612047c0110042002412781e1030a39ac0ac408782de39ac081407980da002400881cd00f600840e994350fee204c0b581df00f2033473591e7116207840d8813d010e1d543b0848509d6272c29e94250116006a036c011054e0024001806d05c2002a036c011225200240e6816b22fe074c275859f090a0a9c00184a508962b142db860f22e200640478437015608342f591a303c2499c962853105a615bc0bd938b16e9002600181bd000601b4008952f04f2026c12e80ef0f1a00ac03f809d26da1fbc87887f112f20154225810b03c24ff4004873d025a013c050410b894a0b1456285ab02aa0fe415540ef811600ac39a8b010eea05540a68a3081370a84036c0110896000c0de827900da07d4008809b0b56100434a854f01de0a44157952f10da1cbc0ac8055027e028601c80a10fde43c43f6896d0fe2209405b85c5041a14d40a68005239a01d2077c291055e0a3a04dc27900da09740fa9723024d01b6008804f05220abca97809b0006129456282c500da16ac2008695043a21b4030846908d604a421085d902161dcc077877d0d0e1f243878c18825354bc4f38695080216ac14882af09ce13bc177810b0d0e1f24077827d2cfd01b613c80112a5e000c03681e1027e049c29a8039025101b625282c505220abca978155048604ec0e885d90ba201b210ec4010b56112c34a821d10d9090e12183f5115a)))) (q (q (ReplayFast.packedGroup 6 0xa5c02a805b000a00242028015036e4bbc0ad401580ba02f402d938d03c206140028405093600240b581412406184c08c4001800a00243138291026600540008056802b0a4400286270012016c0398015000a0a4446e88b90ffa02fa039c00500120a4402d805d033605e402a94350fee1fe4735895f10c225b40f093db011a08c4ba58ce7087a4b9c0ce405b80ba00140048627014202c404f81330d4e05240158001091a167c991873f09b61cbc08c8133000200143098779039e026c02d827b019d00060028009000201ca04fc09f00b902c600280090c4e000405886a7005602cc0dc952f036902ce00080b10266001400480b300e7064c081861300e502cea978138816304748e081a6814301743c680050012189c04f805680b7001400482350232001402d9602813f000408e813e80df0504202920280bb027ca3780c280a711d430e861f0c7a4d8a002c005058602c2002c05d018602c402980b10166030c6fe94a501fe002405081a5000a04c40378e451dc63c9401a849b047d01be05980c3016203fca52806f0169030e00080051e0102ce05081a5016602d405880ff00120014098822301ae3c7411681c30185035e0028efb016a09b405880ff014206941118005026202cc004822d01870a2412b8b848163027c05080b1037902f6000813e8163000409f80b1017750fc0f040b18012046498d814922e608b45d0815881531f940c2803f0175028605080b1017a06f2050c0b10142447c000905b0346028602e8001000a3c0407f80a1015201c4224800500de014c77c40b1816e0b0c0028ee681471a743a34011890651b2000c01105860002049c77914d1004600080ff002101760028f028023028c0028efd00ba02a430980110126101485d871910bd021e061911d2175004602e8005014638f42e1840500123914043800100225a24723408780ba001471b825f0146021a02ec00500ba3c0a051cbfb0001019623e971c80bb002402e800500ca3be2037c00500de3bf2039c779013501960008065089200140398efc80cb000402e813301460014059806504da02c434c822302620a245d440b1800216a402e81330146001405880051e0d02c63bc8593044604c45eb828d063e586c5e98bd50f3a2ed2039c05d0266028c002806f834238da032c0b500bb019400040438d3610042d5808900de059caf880b10ebe017407840078c264602000c09f000e0004a1f80d72512054c0f0807300861384169818502d64a0c93040d78002001c9108138800f001c0de4073800e02dc88f81bc800f01cc0498613000e035c06d840b0e32217c14f91a481b7036c8e0813881b7001c039853503e2206ca40818481af0004ab4813925ae0784039849d012600ba003c001000e101409c40078d6a55a40fd8275016e078439e84610026001c313854905a603b44cd84db026900be29a84050c2600ba061c5c316a502fe13691b324fa00840ae4001817e06f40a480210002078405e820b00e62c7c0ac40bf800207840a480732e0a016e02d88a6805f211c9c14001800205240de848f04aa16b4a509115005e14d40108073017e1fdc10d40bf80e612740498861017e02dc0ac8139040e01548d98209080a46943fc80d70fa206a4a7240bf9e7204e2000c149017e000403940bf816e0524010824f0a6a04e403980c302b102f688f809e81731384331814f1fd204bc7d440b5800a3be2054c0090147001478240a1800a38da04fc0050015026e02a826d0cdd021e0028efc81034b6c020406d844a0522029c69d1345010629a95848073170c9438e86804b4b4421a401f88aa028a008c61301010016036801104da09bc138849d00a60094004801f00aa00e40a48157022e010413b80b7037a083424390cd030a54bc09f814d26da4e9c3f6800502d225b40f0807504960fd40aa8105021207fc08791b110aa049c1f0877916b10106029974300a6013c012801f0072024c0de861300821fa42db813f219a0534a458719030a07840aa88ea800b1fb4401896d0fe22094106823905a643ac0d98005087a2eaa029c0250272014c00f84432466009409f848b0b3e021c99189cf09b64edc0f04087803e0094043406d804a01ca029c011004a002400f805500a607bc0ce807711be06da029c025013a09b4085849d004a007c01c81bb0372026c85d85c30886167c43094852a81004600f8011093a00940368053027101b600f8011093a245c3fb87eb00834db40128039013e090403e401180820094004801f03de03bc0db80770022433492981790fee54bc3f5936d03250046008819c8083007c0508041004a000c9b6819300da0784a778d17033a461404640a1804a007c24e89170fee1fac9b6813f003e127448b87f70fd6009401c806d28660782036c025003e167c4e794a500fa4d9c866818680831fa48699252804b007c227946f004a010403680a126da1fa48699253089e007ca378025008201b4050936d0fda02cc004829110c602d40a687e921a6433496181690b520b6c05440b5a48e158c4ab40a9893e120414880710446083c054892f164a060458940a99f7241947fd815507024112050c0090072039c107849b0012245c1de87fb088620cc84b9247204e08bc14d406d804a01040049061003e126c0048025052202cc11b874300da028462b89568143) (q (ReplayFast.packedGroup 6 0xe403980d7002e00f406185a70d3e040c47e403d8fde43c40a69780802f115406b87ef21e20534bc0801709b645a4027882900ca02c200bc0d7029a14d400b855a8073012c05f8455029a00e43f889791052037c8af85bd020a4b1a01cc105235100de04884052c3e585200fc09f00e60b6c01c80370002033c04f8073003e1f7c3c4844f016a1de4073844315a1007e240849f003d00e601b8001019e027c03984810892088c24f82db003f02d40d58181003e02f201bc037089e01ca01bc09f113601ca00fc20f01250006059801f1d0e028c01c9601003e039406d8159006e3a0c068800108aa30a42de88c08073028c07280d12e4600dc74181591b4a3a3201bc1111d12007c01c80e4803f056423f805480030444744800101ca13ac741807b09b6170c0564001815238dc02d800102b2007c741847d00d2026a000c159003e3a0c23e8111000201a40794001806e056400f8e8308fa01ec309823700d2115446085bd22be000201bc05d02b2007c741847d00d203c200fc05d00f6136c08880a9003e3adc722823718a602a406d8e44803f044474480e5003e136c01e805a803f04f402e805b02b2007c054809b01b6050c01b8e3281b7053402d403782e216a401b409b8152053406b407b80ba136c00f8111015238e474a8e9700f6016c04d8e83147e00f204dc01f01ee11f403480ee807b14d424c86130122101401e81012c3e11943f9885f014a18bc20a407b89b6007c0888e9500ba3a5c309849909d63a0c20280a9003e38e407780f72e66558c730843d109e098202ec4db01ca056402e8da51d061a4c068950928c1017607284db003e0444250802700f603cc06d80ef013608dc02e80dd08fe13ac27684e51d06188c2e1828300fa455a02ec11101e6007c63188930fe60172068c01f02224d0c744407b80f601ac671407b80f611fc25094d90b52042c03594fd19f64d7c9a4407b81ca1284a6c8e83022201ec06393530132009c26d801f015200ec9b4841110d21fcc67b975b023604741f980e91b6208ac06888da823b007c99883111795046e00f8191266236c2051c1111d1100ee0fe834e803f056400f946f1d0d007e059803b29a2007a01dc0a9029a38da00fc0a91c6e007c737803b02223a240868e8a803f04447448e8b0c2602a471b809102b202cc251809919ee33cc08d8e8308fa007c02780a308aa34249ab8e8d2ed245a42c787350ef2283c26d8c2a823702a471b811102a1044e92782bc822305642408055016503ee251969c81cb02a471b40e38132128c23d40bb89462fc2054c2c302b1028e2d38d0880f700f4140406d80da01ea050c78d01162e5204bc5c50b924272034c4552479008601080fa804f01fcac04017808a163c8738069004e5a1434f80d7087a130c00b810280d301a416180d680d301142c790e70b260284a6c80770185011624f804480bb03fc0778237235100860898020808b129c039403f8246302c3cc8c38800b058c23f80050d4500de2518069019258840ca400da23e02dc0878117002a003409c8037027e038c21e83992b5900de0068117030a050400a82d3021e0d444dc8161285645cc98d801902b205241038037024e4c7c49e8223163900de11580cd028200fc169802307ba193401b926101521ffc41890cf053246ec958403789b6044200ac10f091e0054251953708aa5c1c88a4015809a043c247809700060b04253955b0896358c0fc805c801b003402694a1001a078488a8015021e078400684a3091e54e200ac6492a6d0036087848f0c4e025c006861f006e0784251911f26ae11ec39280150cc2333c12681290452411c0228223275e41143bc8121177a2fac3cf85a917ad005600a800c806f187c24782550ea6198400ad11f2a31003600a800d0f0a0782012d50f069e0f34065400d802a043c25180e5021e005425189e5002a043c3c284a3001a411c88f89b9269a2704a1589e90b46058400c822904464cbc32684c7275e15bc09d8519149d0056a1f810f0176005430d8471091e009401b80a3205d00de88f861b006e046c7404037821e52c431f80368237411414880710446083c049801b0d32411a012d32f0f160f4c06440158176123c08784a3012e11ec08d943f024a410401284c1023a0052012c4d30d961aec087911f09461a641148901208e01143c18223275e164c09784bb004904be5d9886b07bd04962478097021e128c23d869d18dd0116022810e823b12ec637411b821e123c04b84a308f6151c08bd19d021d044e9e98072821f0b0c039410b8d96517a082c2370179040e23e80e681eb445409c40138026118408d4001800203d2079c0011cad03c60008e5881df000472740e780023d8a06fc0011e9d03760008e5481b7000467440d780023b02067c0011ed5030e0008f88817f00047b840bd80023d7a05ac0011ed902ce0008e4c816300047ae40a180023e5a04fc0011ed1026e0008e5a811b00046ac405980020162042c0011a8d012e000804a80f701ec13f81da80e70004092402f893200ba02ec06b094e0b7a02dce87026600048e18e8680ab113c91e4045a336017ca2a804502f63034042403789460a1a00ac4a3225900260008f66800b16843e7937d27fe146c5d6400180ba0b0c02e8001017a0a5c0028009225200da004d1290371001602e8001017a) (ReplayFast.packedGroup 6 0x64251804d2d3a16a4a6c81e30026007403b801100c6375c0608191119e416c0b484e1004a534c8e880670b2610f4b42804e804b0024003801d00ee0064251969d011a3eda008c0090032128cb4e8007003a01dc0089043002600cc115806903c616a402682910cd241846eb80c107f6233c10b8169057a1a7c8318059005d00460048007003a01dc00c84a32d3a078c02682910cd200441f880648023002400e801909465a74008800900321a7c1fa80130456128c0f194d92d3a01341488669011a03040c88217115a0b5c4cf8a0d0bb600941d3401d8012004c11580190946078ca6c804d052219a4016801d1b8a030410b88ad07e20b5c3169735141a33ea00ec0090026001c00e801909465364a27402d8012004c00c84a329b25a7459b80068027001c046807d0012001c01680770032128c03494d9209e0024003802d27a6000401880a50fd21fc44bc80770032128c0f194d90b5201341488669011a126430992c7021a16f4aad89870182233c0b480131f42113ca3788ad2d0a5cbc7e94013a19e004c4274033800e023403e402d805a002400c84a32d3a00bea37905a805b002400393d3000200c40168147014a1fb44318563003900b60048019005a1a7c00e84a32d3a001c04693d300023fac221951e805b560400c401d80120064251969d29b2413200cc00929a200241488669000e027404684a700d6556c46881e324be05a408c801d032200640c2813f117e477424c822b1026225c0208127008606f40fa8009003a0a4433483b3022a0fec10b81ed07e1007600488d102d204640f08007011a01f4148866907664f4c0008031030a03349588819102e204c45b87ef112e08440de8009093202340c2853b11a205a49a4826300d6129c0038d1723c202dc11582170112049c3bc867124ee163200cc5350a7605ba008c00700ee375a003c0070032120c008874700122344251817f0095004600380110031001e0038f03001203ec00c40078012006425194d9001e002400c804d0c4e01a414886690946078c04693d3000200d434f8789010a0aa415180070906517405d8253009601ec01d802f00661dd409e817f02f612fc21e8d87018200b4028801d007e01d402e9100803b3fc400e94b32079014631385df0e6e034c01f8aef064e08ec0f285c31fe500b6a2e8627208e1ef403740078012006401a869f00d202349e98001044e001c7938f3b1dca1014aa2400780120214131806927a6000401680510e6a1cdc03980071166218485d8f1702c63c82039cf1d02c63cca028c009005a04f4148866907660214034822704c64f4c000809300e6021c0b18f251e66110ca59402d80120a4433483b3010a01a4113826327a6000401680510126021ca318f24810f00249e98001010e001ca7688b30e9a22b2049d1770c6a3c944538873000d0146004802d052219a41d98019009a00d404282a30552189c034869f0f1202349e980012266014459f8327064a06642d180730eea3022039c62700e62d0a028cf17010e3c72016c009003200d44688175052219a41d9806b010a0a8c15484a303c61cbc39b8efb001202349e9959907560b5ca878051005902169a4800880df00249e9800128ba00cc046904720a2189cae780b920b9013600484a301f900d600c85a929fa0062016c00f0d8e1b1406a802c805f00249f7810b22da18940714019812206f40048091005e002c01a8019011a0134468816901250136004883f222900d6004938d00de26e2017c09100160024437846703c60914ab49199052219a404692d703c2063449f81bd027e061404a8139005e046200cc009052219a400580192ab60024437846703c60914ad580c105ea0fec0424019811a06140048091001600644dc94a903c206f49e98001009a46d409e8275027e14d439e80b7006a033416980ed09b604d454e404d801202440058019137252a40de8139027e078406c80b6803300241488669011a0064026806f271a0fd40af824905720af40578467018a05a404981e7030606b40d793170b1e534a049c185016e04e4993813e80df06f400488d102d2078400c90fd009a023408c81850272184c24c806e81230034005408daeba0022042c00910de091423395ab02250206aad800880f7002425180c50192006415190c880eb1cd401f4073810e3c12034d4d1001101966eb80c080bb573c822405b8e721cd482140598e72126404089d880ab2344004404f809e025c815404f8b86171480d404b8012120c9ca8bef015d00de9fe82851e05005e0358008801f0264004c0730096002425082c30b5203fc06b8001001e01cc00486930096013c0a6936d0fda1fbc43190f10ac607a4bc080c2801f01cc2279763002d002601b8009001e03fc039404f80e6012c055807308a2003a025c037001100f6190831f026d00e60488405136a04ac221914713061fa43f685c70b7e4f0c1da82670a7225b426f91650d6604244214037a8de01ca00fc44b0bde072498c80ea802f040c25e400f819e007c309810f01ae000401880910932005c4bd8237131e26543f887e90fda1fcc39d87330e6a25e445b871912da0404319866b0812003c20385bd174e00dc02c808d025a021201bc031117a21541078983228e01d4135831907c9005e00080cf021e035c00f8017029a440a00bc0d7006e))) (q (q (ReplayFast.packedGroup 5 0x6c00a8089003a11bc0f0803b0466028c1318017009d0076007807f00a6122c0228040803751bc0064015a8de002a007c01b002a003c0934015800600543b4848b003a075c9ff87cf0b4a147429f87c7004a1e2a00ec3f90029006e2458094802b167c4d1800d0016006c01d81e1046600542458d5b09d6461409e856b19b214fc29e85bd01122fcc04087f1259620945f08082803700ec0f08233002a006c2de81390256022200dc0290006122c32c8cd90c3e187427284ed00361b4418281c680370afc0cf81f303aa00e4044401593461d7401d800d03c2003c01081cb00ea052c5f987f11066026c14d8017008a098c034804d2a560592007c59f0051002604b80ab2b01001e16180650272005424480090586006c02586b5022e44a402e805903c2003c0c681d900d6001cb35802a800f001c021401b89120024161803f0076015c3c686b522523b640f087750e6e0f74644817d00c2018a004c2c30379001e17a93190e1e16ac0e080510efa323c2a340058086006a000c001000a019411580f4800b0004115848307fa02bc04c800502be5042002c0010456026424180af07fa3fe40af911080030024036807317f601dc00e800520b6009c6eb9763000100160368007001200746eb80271346021c002401d846e0262004cf0300da2fec03b80731a42348c0048001803a00d403880a9008e0004017400980f60022043c01d00ba0164043407b8bce01ea055c0850cee0022038c01d006a013a000c0ab05160002019c071006500068f580008157535400040a988b60002044c0890001011e0238000806b00d4000401f8096007a01cc039013100f63c6803c80a711ac029401b80360262052d1470131028e4c18098804b009498a407b8136228a00ac01500f50286100803a813f01149cc409b841e026601d80850132002422786770ef5026601d8097889e019a04ac01d269500c6a1495110061024e131804e811b000c036403780ca04e2003c007006d00264578008800b001c002408b800e0282036c00700d9015e00380568113001c0994061800e04ea007c00f00c1021e0c8800880f7001c891402b800e00aa03bc007166901d600387a680e7001c46d406f800e1aa2035d75b001101a691f800880cf001c964800880cb0024003811e80c72394004405faac6002202ed35300110166063800880a3003c339404fa20e0022026c0cb0011012e25480088087001c0454041801e11ea01fc0070d4900ee0038148806b017c0044033800e088a018c0c9001100be0628008805b05c4004402582ee002200ec4a300110066b9a80139af20022008c25b000f002400382910cd2) (ReplayFast.packedGroup 4 0x4db43f688630ac604e2003c00500ae022400b80450896491c050809301450016004878d000a001c006801b002a00140068007003e00443c6801b14fe053450f8a75031629bc3c9853521e9006e001801a803f0244003400d800e00343c6801f0086001c001802325b203e401e401f8142002a00dc031063e01bc3eb4007801e006c0d7803b000e06c411b80050f1a010c53c401b837a1cd400380010b2614d487a800a800b00743c6801f000a006a00fc00b029a004200dc043146100160028011801e04fa002c01d001608ac044813d17e61fbc87880110f1a47d40f082510009004600e800b002204f4044822b161226d2008c78d00b6010c1cb813d0022006a00ec00d000d0046008872f00f100460538a31073a004200dcabb00f21e7c57540118312145456b8a1701c22a62007c099001e001ca378011001e00da00aca7f0f2a1e643c88a7b14de1efc53e4011ad46003c00080150112083c01980110115006602e801e802b51bc00a8139001e0214225860f003200aa00ac00f00ca113c007805f00c9003e00780150b36167402140158102002401080250272007401d801b002a078411980210112003c0218107263d009600784eb263e010a00ec0210ed215bc26d8d5b0112007409c85410036005403e9516804300742b385652d16)) (q (ReplayFast.packedGroup 2 0x16003800d00210006002800101120294003400580120014003400b8896019a003c01d001500160038013000a01540078169005a282c0b74005800a001a009c09d0119001600280030056010c1ec801500fe14d42d580170102112c009801909b6027c024808e802b000c01b4007801e001c09f8089001b) (ReplayFast.packedGroup 0 0x90112001400080030015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42945 : (runProg 6 (evenMask 217) (s42945,get4 s42945 0) p42945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h47 h52 h56 h72 h74 h80 h85 h99 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s42945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z7502,(R u1 Z3 1)⟩,⟨Z985,(R Z4710 u56 56),Z985,Z985⟩,⟨(R u80 Z1652 80),Z5452,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 Z2662 52),Z6524,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z181,Z3694,Z7694,Z181⟩,⟨Z1193,(R (R Z4814 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1934 101),Z5736,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2853,(R (R Z6807 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4018 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2251 108),Z6000,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6965 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4386,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1526,Z5221,Z1526,Z1526⟩,⟨(R u47 Z2398 47),Z6252,(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨Z3252,Z7129,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3489,Z7544,(R u65 Z24 65)⟩,⟨(R Z1037 u116 116),(R (R Z4754 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1762 u97 97),Z5492,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u101 Z2738 101),Z6624,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3787,Z7805,(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4838 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1987 101),(R Z5779 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2906 u116 116),Z6840,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z645,Z4090,Z645,Z645⟩,⟨(R u91 Z1421 91),Z5078,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2267 108),(R (R Z6050 u21 21) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3138 121),Z6995,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4478,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1545,Z5330,Z1545,Z1545⟩,⟨Z2475,Z6355,Z2475,Z2475⟩,⟨Z3283,Z7310,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3577,(R (R Z7582 u21 21) u85 85),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1117 u21 21),(R (R Z4776 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1831,Z5546,Z1831,Z1831⟩,⟨Z2784,Z6725,Z2784,Z2784⟩⟩,⟨⟨Z346,Z3837,Z346,Z346⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4858 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2060 u72 72),(R Z5853 u56 56),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2936 121),(R (R Z6888 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4166,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1477,Z5117,Z1477,Z1477⟩,⟨(R u101 Z2311 101),Z6100,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3180,Z7057,Z3180,Z3180⟩⟩,⟨⟨Z911,Z4558,Z911,Z911⟩,⟨(R u27 Z1570 27),Z5377,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2545 52),(R (R Z6410 u21 21) u85 85),(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3311,Z7335,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R (R Z7630 u21 21) u85 85),(R u65 Z116 65)⟩,⟨Z1147,(R (R Z4794 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u37 Z1882 37),(R Z5634 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2804,Z6767,Z2804,Z2804⟩⟩,⟨⟨(R u10 Z475 10),Z3890,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1356 u74 74),(R (R Z4880 u8 8) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u10 Z2135 10),Z5930,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z2973 121),Z6929,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4278,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1508,Z5154,Z1508,Z1508⟩,⟨Z2359,Z6137,Z2359,Z2359⟩,⟨Z3200,(R (R Z7096 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z932,(R Z4634 u56 56),Z932,Z932⟩,⟨(R Z1627 u16 16),Z5409,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2591 u116 116),(R (R Z6445 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3351,Z7376,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3432,Z7510,(R u1 Z8 1)⟩,⟨(R u52 Z1002 52),Z4722,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5461,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R u52 Z2669 52) u56 56),Z6540,(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R Z190 u72 72),Z3742,Z7721,(R Z190 u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z4823 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1938 101),(R Z5748 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2857,(R (R Z6815 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u10 Z579 10),(R (R (R Z4033 u8 8) u56 56) u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1392 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2255 108),Z6018,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3075 u44 44),Z6971,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u80 Z816 80),Z4422,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1532,Z5315,Z1532,Z1532⟩,⟨(R u47 Z2406 47),Z6269,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3262 u111 111),Z7136,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7556,(R u65 Z29 65)⟩,⟨(R Z1041 u116 116),(R (R Z4758 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z1799 99),Z5496,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2758,Z6666,Z2758,Z2758⟩⟩,⟨⟨(R Z294 u72 72),Z3811,Z7817,(R Z294 u72 72)⟩,⟨Z1236,(R (R (R Z4845 u8 8) u56 56) u72 72),Z1236,Z1236⟩,⟨(R u101 Z2000 101),(R Z5785 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2910 u116 116),Z6857,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z651,(R Z4106 u56 56),Z651,Z651⟩,⟨(R u91 Z1425 91),(R Z5084 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2271 108),Z6062,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3149 121),Z7010,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z890,Z4510,Z890,Z890⟩,⟨Z1549,(R Z5336 u56 56),Z1549,Z1549⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6370,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3293,Z7318,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R (R Z7589 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z1135,(R (R Z4782 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u99 Z1845 99),(R Z5568 u56 56),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2792,Z6732,Z2792,Z2792⟩⟩,⟨⟨(R Z350 u72 72),Z3859,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4862 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2064,(R Z5859 u56 56),Z2064,Z2064⟩,⟨(R u121 Z2941 121),Z6893,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z681,Z4182,Z681,Z681⟩,⟨(R Z1495 u85 85),Z5127,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2329,Z6114,Z2329,Z2329⟩,⟨Z3184,Z7065,Z3184,Z3184⟩⟩,⟨⟨Z918,Z4582,Z918,Z918⟩,⟨(R u91 Z1586 91),(R Z5386 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2557 52),(R (R Z6418 u21 21) u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3315,Z7343,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7637,(R u65 Z126 65)⟩,⟨Z1156,(R (R Z4798 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u101 Z1891 101),(R Z5649 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,Z6773,Z2824,Z2824⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z3978 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1363 27),(R (R Z4884 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2148,Z5960,Z2148,Z2148⟩,⟨(R u121 Z2977 121),Z6947,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,(R Z4298 u56 56),Z724,Z724⟩,⟨Z1512,(R Z5179 u56 56),Z1512,Z1512⟩,⟨Z2374,Z6166,Z2374,Z2374⟩,⟨Z3204,(R (R Z7104 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨Z936,Z4654,Z936,Z936⟩,⟨(R u80 Z1635 80),Z5415,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2620 u35 35),Z6456,(R Z2620 u35 35),(R Z2620 u35 35)⟩,⟨Z3372,Z7395,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,Z7520,(R u1 Z15 1)⟩,⟨Z1016,(R (R Z4740 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1734 u38 38),Z5468,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2700,Z6562,Z2700,Z2700⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3747,Z7746,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,(R (R Z4828 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1958,Z5752,Z1958,Z1958⟩,⟨Z2889,Z6821,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4042 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1396 27),(R Z5053 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2259 108),Z6026,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3100 u116 116),Z6979,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4442,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1537,Z5321,Z1537,Z1537⟩,⟨(R u47 Z2437 47),Z6282,(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3267,Z7160,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R (R Z7568 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z1108,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1108,Z1108⟩,⟨(R u99 Z1811 99),(R Z5503 u56 56),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6713,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z298,Z3818,Z298,Z298⟩,⟨Z1245,(R (R Z4849 u8 8) u72 72),Z1245,Z1245⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5840,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2925 57),Z6871,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z660,Z4130,Z660,Z660⟩,⟨(R u91 Z1429 91),Z5089,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2275 108),Z6078,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3161,Z7024,Z3161,Z3161⟩⟩,⟨⟨Z901,Z4526,Z901,Z901⟩,⟨Z1553,Z5354,Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z6394,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3299,(R (R Z7322 u21 21) u85 85),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3604,(R (R Z7596 u21 21) u85 85),(R Z87 u74 74)⟩,⟨Z1139,(R (R Z4786 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u99 Z1851 99),(R Z5583 u56 56),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2796,Z6737,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R (R Z4867 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u121 Z2100 121),(R Z5863 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),Z6900,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z691,Z4222,Z691,Z691⟩,⟨Z1500,Z5138,Z1500,Z1500⟩,⟨Z2341,Z6122,Z2341,Z2341⟩,⟨Z3192,Z7084,Z3192,Z3192⟩⟩,⟨⟨Z923,Z4598,Z923,Z923⟩,⟨(R u91 Z1596 91),(R Z5399 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2577,(R (R Z6426 u21 21) u85 85),Z2577,Z2577⟩,⟨Z3321,Z7354,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7649,Z141⟩,⟨Z1168,(R (R Z4803 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 Z1896 101),Z5677,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2831 u56 56),Z6794,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3987 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2160,(R (R Z5977 u21 21) u85 85),Z2160,Z2160⟩,⟨(R u121 Z2981 121),Z6953,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4326,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1516,(R Z5188 u56 56),Z1516,Z1516⟩,⟨Z2379,(R (R Z6241 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3208,Z7108,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z964 91),Z4662,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1643,Z5428,Z1643,Z1643⟩,⟨(R Z2642 u116 116),Z6470,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3378,(R (R Z7490 u21 21) u85 85),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,Z7529,(R u65 Z19 65)⟩,⟨Z1027,(R (R Z4749 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1755,Z5488,Z1755,Z1755⟩,⟨(R Z2722 u21 21),Z6606,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3754,Z7758,(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1223 u56 56),(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z5773,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2899,Z6829,Z2899,Z2899⟩⟩,⟨⟨Z639,Z4070,Z639,Z639⟩,⟨(R u27 Z1400 27),Z5072,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2263 108),Z6031,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3118 57),Z6986,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4462,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1541,Z5325,Z1541,Z1541⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6349 u21 21) u85 85),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3274,Z7172,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3570,(R (R Z7576 u21 21) u85 85),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1112,(R (R Z4768 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5508,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6719,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3825,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1251 u72 72),(R (R Z4854 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2049,(R Z5849 u56 56),Z2049,Z2049⟩,⟨(R u121 Z2932 121),Z6882,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4147,Z669,Z669⟩,⟨(R Z1469 u21 21),(R Z5098 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6096,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3174,Z7035,Z3174,Z3174⟩⟩,⟨⟨Z907,Z4542,Z907,Z907⟩,⟨(R u27 Z1560 27),Z5370,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),(R (R Z6403 u21 21) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3303,(R (R Z7330 u21 21) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z7611 u21 21) u85 85),(R u1 Z91 1)⟩,⟨(R Z1143 u85 85),(R (R Z4790 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u108 Z1859 108),(R Z5604 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2800,Z6746,Z2800,Z2800⟩⟩,⟨⟨(R u10 Z463 10),Z3876,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1348,(R (R Z4873 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2112 u97 97),Z5890,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2950 57),Z6921,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z705,Z4254,Z705,Z705⟩,⟨Z1504,Z5147,Z1504,Z1504⟩,⟨(R Z2350 u38 38),Z6129,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3196,Z7092,Z3196,Z3196⟩⟩,⟨⟨Z927,Z4618,Z927,Z927⟩,⟨Z1606,Z5403,Z1606,Z1606⟩,⟨Z2587,(R (R Z6441 u21 21) u85 85),Z2587,Z2587⟩,⟨Z3331,Z7361,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3689,Z7665,(R Z164 u8 8)⟩,⟨Z1181,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1903 101),(R Z5703 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2840,Z6800,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4002 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R u99 Z2198 99) 108),Z5982,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6959 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4354 u56 56),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1520,(R Z5204 u56 56),Z1520,Z1520⟩,⟨(R u47 Z2386 47),Z6246,(R u47 Z2386 47),(R u47 Z2386 47)⟩,⟨(R u47 Z3219 47),Z7116,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨(R u91 Z977 91),(R Z4678 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u80 Z1648 80),Z5437,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u52 Z2655 52),Z6494,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3385,(R (R Z7498 u21 21) u85 85),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7504,(R u1 Z5 1)⟩,⟨Z989,(R Z4711 u56 56),Z989,Z989⟩,⟨Z1654,Z5457,Z1654,Z1654⟩,⟨(R u52 Z2663 52),Z6525,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z183,Z3696,Z7695,Z183⟩,⟨Z1194,(R (R Z4815 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1935 101),Z5737,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2854,(R (R Z6808 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨Z560,(R (R Z4022 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1389 91),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2252 108),Z6005,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6968 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4390,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1527,Z5282,Z1527,Z1527⟩,⟨(R u47 Z2401 47),Z6256,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨(R Z3258 u111 111),Z7131,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3491,Z7545,(R u65 Z25 65)⟩,⟨(R Z1038 u116 116),(R (R Z4755 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1763 u97 97),Z5493,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u101 Z2740 101),Z6626,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3799,Z7806,(R (R Z271 u8 8) u38 38)⟩,⟨Z1231,(R (R Z4839 u8 8) u72 72),Z1231,Z1231⟩,⟨(R u101 Z1988 101),Z5780,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2907 u116 116),Z6842,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z647,Z4094,Z647,Z647⟩,⟨(R u91 Z1422 91),Z5079,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2268 108),(R (R Z6052 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3142 121),Z6998,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4482,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1546,Z5333,Z1546,Z1546⟩,⟨(R u80 Z2476 80),Z6358,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3285 u56 56),Z7312,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R (R Z7585 u21 21) u85 85),(R u1 Z45 1)⟩,⟨Z1132,(R (R Z4777 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u52 Z1834 52),(R Z5547 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2786,Z6728,Z2786,Z2786⟩⟩,⟨⟨(R Z347 u72 72),Z3841,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4859 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2061 u72 72),Z5854,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2938 121),Z6889,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4170,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1483,Z5120,Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z6106,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,Z7058,Z3181,Z3181⟩⟩,⟨⟨Z913,Z4562,Z913,Z913⟩,⟨(R u91 Z1580 91),(R Z5378 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2553 52),(R (R Z6411 u21 21) u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3312,Z7337,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R (R Z7631 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z1148,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1148,Z1148⟩,⟨(R u37 Z1885 37),(R Z5639 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,Z6768,Z2805,Z2805⟩⟩,⟨⟨(R u10 Z478 10),Z3891,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1357 u74 74),(R (R Z4881 u8 8) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u10 Z2137 10),Z5954,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z2974 121),Z6930,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4286,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1509,Z5165,Z1509,Z1509⟩,⟨Z2361,Z6146,Z2361,Z2361⟩,⟨Z3201,(R (R Z7097 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z933,Z4642,Z933,Z933⟩,⟨Z1628,(R Z5412 u56 56),Z1628,Z1628⟩,⟨Z2592,(R (R Z6446 u21 21) u85 85),Z2592,Z2592⟩,⟨Z3352,Z7385,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z7512,(R u1 Z9 1)⟩,⟨Z1003,Z4726,Z1003,Z1003⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R (R u52 Z2670 52) u56 56),Z6546,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z191,Z3743,Z7730,Z191⟩,⟨(R Z1198 u85 85),(R (R Z4825 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1939 101),(R Z5749 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2858,(R (R Z6816 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z4034 u8 8) u56 56) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1393 91),Z4911,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2256 108),Z6020,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3090 108),Z6972,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 Z819 80),Z4426,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1533,Z5316,Z1533,Z1533⟩,⟨(R u47 Z2407 47),Z6270,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3263 u111 111),Z7146,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3530,Z7565,(R u65 Z31 65)⟩,⟨Z1095,(R (R Z4759 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u99 Z1800 99),Z5498,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2760,Z6668,Z2760,Z2760⟩⟩,⟨⟨(R Z295 u72 72),Z3813,Z7840,(R Z295 u72 72)⟩,⟨Z1238,(R (R Z4846 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2011,Z5805,Z2011,Z2011⟩,⟨(R Z2911 u116 116),Z6860,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,⟨(R u91 Z1426 91),Z5085,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2272 108),Z6064,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3150 121),Z7013,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z894,Z4514,Z894,Z894⟩,⟨Z1550,Z5337,Z1550,Z1550⟩,⟨(R u108 (R u80 Z2480 80) 108),Z6371,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3294,Z7319,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R (R Z7591 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z1136,(R (R Z4783 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5572,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2793,Z6734,Z2793,Z2793⟩⟩,⟨⟨Z352,Z3860,Z352,Z352⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2067 57),Z5860,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),Z6895,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4186,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1496,Z5131,Z1496,Z1496⟩,⟨Z2332,Z6116,Z2332,Z2332⟩,⟨Z3186,Z7067,Z3186,Z3186⟩⟩,⟨⟨Z920,Z4586,Z920,Z920⟩,⟨(R u91 Z1590 91),Z5388,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,(R (R Z6419 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3316,Z7347,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3656,Z7640,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1157,(R (R Z4800 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1892 101),(R Z5659 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2827 u56 56),Z6776,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z3979 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1369 27),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2154 108),Z5966,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2978 121),Z6948,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u47 Z739 47),Z4306,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1513,Z5180,Z1513,Z1513⟩,⟨Z2376,Z6168,Z2376,Z2376⟩,⟨Z3205,(R (R Z7105 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z941 27),(R Z4657 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u80 Z1640 80),Z5417,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u99 Z2632 99),Z6462,(R u99 Z2632 99),(R u99 Z2632 99)⟩,⟨Z3373,Z7396,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,Z7523,(R u1 Z16 1)⟩,⟨Z1018,(R (R Z4741 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1735 u38 38),(R Z5469 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2703 37),Z6566,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3749,Z7747,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,(R (R Z4829 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z5757 u56 56),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2893,Z6823,Z2893,Z2893⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),(R (R Z4046 u8 8) u72 72),(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1397 27),Z5057,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2260 108),Z6028,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3105,Z6980,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z826 80),Z4446,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1538,Z5322,Z1538,Z1538⟩,⟨(R u47 Z2438 47),Z6284,(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3268,Z7161,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3550,(R (R Z7570 u21 21) u85 85),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1109,(R (R Z4765 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z5505 u56 56),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6715,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z300,Z3820,Z300,Z300⟩,⟨(R Z1248 u72 72),(R (R Z4850 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5843 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),Z6872,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,Z4138,Z665,Z665⟩,⟨(R u91 Z1430 91),Z5090,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2276,Z6090,Z2276,Z2276⟩,⟨Z3166,Z7025,Z3166,Z3166⟩⟩,⟨⟨Z904,Z4530,Z904,Z904⟩,⟨(R u27 Z1554 27),Z5361,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),Z6398,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3300,(R (R Z7324 u21 21) u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z7606 u21 21) u85 85),Z88⟩,⟨Z1140,(R (R Z4787 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5587,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2797,Z6738,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z450 65),Z3873,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u10 Z1324 10),(R (R Z4869 u8 8) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u121 Z2102 121),(R Z5869 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,Z6918,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z699 80),Z4226,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1501,Z5139,Z1501,Z1501⟩,⟨Z2342,Z6124,Z2342,Z2342⟩,⟨Z3193,Z7085,Z3193,Z3193⟩⟩,⟨⟨Z924,Z4602,Z924,Z924⟩,⟨(R u91 Z1597 91),Z5400,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2584,(R (R Z6428 u21 21) u85 85),Z2584,Z2584⟩,⟨Z3322,Z7356,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z161,Z3666,Z7650,Z161⟩,⟨(R Z1170 u21 21),(R (R Z4804 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1897 101),(R Z5694 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2834,Z6795,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3990 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2168 u74 74),(R (R Z5978 u21 21) u85 85),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2982 121),Z6956,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4342,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1517,Z5191,Z1517,Z1517⟩,⟨Z2380,(R (R Z6242 u21 21) u85 85),Z2380,Z2380⟩,⟨Z3209,Z7110,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z967 91),Z4666,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1644 80),Z5431,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2649 52),Z6482,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3380,(R (R Z7491 u21 21) u85 85),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,Z7530,(R u65 Z20 65)⟩,⟨Z1029,(R (R Z4751 u8 8) u72 72),Z1029,Z1029⟩,⟨(R Z1759 u97 97),Z5489,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u101 Z2729 101),Z6618,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3756,Z7766,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4835 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z5774,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z2900,Z6833,Z2900,Z2900⟩⟩,⟨⟨Z640,Z4078,Z640,Z640⟩,⟨(R u27 Z1401 27),Z5073,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2264 108),Z6032,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3132 121),Z6989,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z852 u21 21),Z4463,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1542,Z5326,Z1542,Z1542⟩,⟨(R u108 Z2472 108),(R (R Z6350 u21 21) u85 85),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3276,(R (R Z7307 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R (R Z7577 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z1113,(R (R Z4769 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z5538 u56 56),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2780,Z6720,Z2780,Z2780⟩⟩,⟨⟨(R Z324 u8 8),Z3830,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1252 u72 72),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2054,Z5850,Z2054,Z2054⟩,⟨(R u121 Z2933 121),Z6883,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4150,Z670,Z670⟩,⟨Z1470,Z5100,Z1470,Z1470⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6097,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3175,Z7036,Z3175,Z3175⟩⟩,⟨⟨Z908,Z4546,Z908,Z908⟩,⟨(R u27 Z1564 27),Z5371,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2537 u97 97),(R (R Z6405 u21 21) u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3305,(R (R Z7331 u21 21) u85 85),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R (R Z7620 u21 21) u85 85),(R u1 Z99 1)⟩,⟨(R Z1144 u85 85),(R (R Z4791 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z1862 108),Z5606,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2801,Z6747,Z2801,Z2801⟩⟩,⟨⟨(R u10 Z466 10),Z3879,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1351,(R (R Z4874 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2117,(R (R Z5902 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u57 Z2952 57),Z6922,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,Z4262,Z706,Z706⟩,⟨Z1505,Z5150,Z1505,Z1505⟩,⟨(R Z2351 u38 38),Z6130,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3197,Z7093,Z3197,Z3197⟩⟩,⟨⟨Z929,Z4622,Z929,Z929⟩,⟨Z1617,(R Z5404 u56 56),Z1617,Z1617⟩,⟨(R Z2588 u116 116),(R (R Z6442 u21 21) u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3333,Z7371,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3690,Z7675,(R Z166 u8 8)⟩,⟨Z1182,(R (R Z4810 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z5713 u56 56),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2841,Z6803,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4006 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z5990,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6960 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4362,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1521,Z5214,Z1521,Z1521⟩,⟨(R u47 Z2388 47),Z6248,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3233,Z7118,Z3233,Z3233⟩⟩,⟨⟨(R u91 Z979 91),Z4686,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u80 Z1649 80),Z5441,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u52 Z2656 52),Z6496,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3388,(R (R Z7499 u21 21) u85 85),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,Z7506,(R u1 Z6 1)⟩,⟨Z992,(R Z4714 u56 56),Z992,Z992⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5458,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2667 52),Z6526,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3716,Z7696,(R Z188 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4819 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1936 101),(R Z5739 u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2855,(R (R Z6810 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨Z565,(R (R Z4026 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1390 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2253 108),Z6006,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6969 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4398,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1529,Z5313,Z1529,Z1529⟩,⟨(R u47 Z2403 47),Z6262,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3259,Z7134,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,Z7554,(R u65 Z26 65)⟩,⟨(R Z1039 u116 116),(R (R Z4756 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u99 Z1796 99),Z5494,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2748 u85 85),Z6628,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z272 u38 38),Z3805,Z7807,(R Z272 u38 38)⟩,⟨Z1232,(R (R Z4842 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z5783 u56 56),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R Z2908 u116 116),Z6846,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z648,Z4098,Z648,Z648⟩,⟨(R u91 Z1423 91),Z5081,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2269 108),Z6054,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3143 121),Z6999,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z883,Z4486,Z883,Z883⟩,⟨Z1547,Z5334,Z1547,Z1547⟩,⟨(R u80 Z2477 80),Z6362,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3288 u56 56),Z7314,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R Z7586 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z1133,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1133,Z1133⟩,⟨(R u52 Z1837 52),Z5548,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2790,Z6729,Z2790,Z2790⟩⟩,⟨⟨(R Z348 u72 72),Z3854,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4860 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2062 u72 72),(R Z5857 u56 56),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2939 121),Z6890,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z679,(R Z4174 u56 56),Z679,Z679⟩,⟨Z1489,(R Z5123 u56 56),Z1489,Z1489⟩,⟨(R u101 Z2322 101),Z6108,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3182,Z7060,Z3182,Z3182⟩⟩,⟨⟨Z914,Z4563,Z914,Z914⟩,⟨(R u91 Z1584 91),Z5379,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2554 52),(R (R Z6412 u21 21) u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3313,Z7340,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3637,(R (R Z7632 u21 21) u85 85),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1154,(R (R Z4796 u8 8) u72 72),Z1154,Z1154⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5647 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2806,Z6769,Z2806,Z2806⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z3974 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1358 u74 74),(R (R Z4882 u8 8) u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2144 108),Z5956,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2975 121),Z6931,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z717,Z4290,Z717,Z717⟩,⟨Z1510,Z5171,Z1510,Z1510⟩,⟨Z2362,Z6158,Z2362,Z2362⟩,⟨Z3202,(R (R Z7099 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨Z934,Z4646,Z934,Z934⟩,⟨(R Z1629 u16 16),(R Z5413 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2593 u116 116),(R (R Z6448 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3353,Z7386,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3434,Z7516,(R u1 Z10 1)⟩,⟨(R u52 Z1005 52),Z4730,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1726,Z5463,Z1726,Z1726⟩,⟨(R (R u52 Z2672 52) u56 56),Z6548,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R Z192 u72 72),Z3745,Z7742,(R Z192 u72 72)⟩,⟨Z1199,(R (R Z4826 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u101 Z1940 101),Z5750,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2887,(R (R Z6817 u21 21) u85 85),Z2887,Z2887⟩⟩,⟨⟨(R u80 Z596 80),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1394,Z4969,Z1394,Z1394⟩,⟨(R u108 Z2257 108),Z6022,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3094 108),Z6974,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u80 Z822 80),Z4430,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1535,Z5317,Z1535,Z1535⟩,⟨(R u47 Z2408 47),Z6271,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3264,Z7150,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3539,Z7566,(R (R u65 Z34 65) u97 97)⟩,⟨Z1106,(R (R Z4761 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u99 Z1801 99),Z5500,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2762,Z6672,Z2762,Z2762⟩⟩,⟨⟨(R Z296 u72 72),Z3816,Z7842,(R Z296 u72 72)⟩,⟨Z1240,(R (R Z4847 u8 8) u72 72),Z1240,Z1240⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5813 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2915 57),Z6861,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,⟨(R u91 Z1427 91),Z5086,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2273 108),Z6070,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3155,Z7014,Z3155,Z3155⟩⟩,⟨⟨Z896,Z4518,Z896,Z896⟩,⟨Z1551,Z5339,Z1551,Z1551⟩,⟨(R u80 Z2481 80),Z6378,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3295,(R (R Z7320 u21 21) u85 85),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R (R Z7594 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1137,(R (R Z4784 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u99 Z1848 99),Z5574,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2794,(R (R Z6735 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3861,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4865 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z5861,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),Z6898,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4210,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1498 u85 85),(R Z5134 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2336,(R (R Z6117 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3187,(R (R Z7082 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z921,Z4590,Z921,Z921⟩,⟨(R u91 Z1591 91),(R Z5393 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2573,(R (R Z6420 u21 21) u85 85),Z2573,Z2573⟩,⟨Z3317,Z7350,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3661,Z7644,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1158,(R (R Z4801 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1893 101),Z5661,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2829 u56 56),Z6778,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3982 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2155 108),Z5968,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2979 121),Z6949,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 Z742 47),Z4310,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1514,(R Z5183 u56 56),Z1514,Z1514⟩,⟨Z2377,Z6237,Z2377,Z2377⟩,⟨Z3206,(R (R Z7106 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z945 27),(R Z4658 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1641,Z5421,Z1641,Z1641⟩,⟨(R u99 Z2636 99),Z6464,(R u99 Z2636 99),(R u99 Z2636 99)⟩,⟨Z3375,Z7397,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,Z7525,(R u1 Z17 1)⟩,⟨Z1021,(R (R Z4744 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1737 u38 38),Z5481,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2706 37),Z6568,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3750,Z7756,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,(R (R Z4831 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z1961 37),Z5768,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2894,Z6826,Z2894,Z2894⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4058,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1398 27),Z5065,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2261 108),Z6029,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3106 57),Z6981,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4450,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1539,(R Z5323 u56 56),Z1539,Z1539⟩,⟨(R u47 Z2443 47),Z6285,(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3270,Z7162,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R (R Z7572 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z1110,(R (R Z4766 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5506,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6717,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3823,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1249,(R (R Z4852 u8 8) u72 72),Z1249,Z1249⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5847 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z6873,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z666,Z4142,Z666,Z666⟩,⟨Z1446,Z5091,Z1446,Z1446⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6092,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3172,Z7026,Z3172,Z3172⟩⟩,⟨⟨Z905,Z4534,Z905,Z905⟩,⟨(R u27 Z1558 27),Z5366,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),(R (R Z6401 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3301,(R (R Z7326 u21 21) u85 85),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R (R Z7609 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z4788 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u108 Z1855 108),(R Z5594 u56 56),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2798,Z6742,Z2798,Z2798⟩⟩,⟨⟨(R Z455 u74 74),Z3874,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1329,(R (R Z4870 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u121 Z2106 121),(R Z5870 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),(R (R Z6919 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4242,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1502,Z5142,Z1502,Z1502⟩,⟨Z2345,Z6126,Z2345,Z2345⟩,⟨Z3194,Z7087,Z3194,Z3194⟩⟩,⟨⟨Z925,(R Z4606 u56 56),Z925,Z925⟩,⟨(R u91 Z1598 91),Z5401,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2585,(R (R Z6438 u21 21) u85 85),Z2585,Z2585⟩,⟨Z3326,Z7359,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3668,Z7661,(R Z162 u8 8)⟩,⟨(R Z1174 u21 21),(R (R Z4806 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1901 101),Z5696,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,Z6796,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3994 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,(R (R Z5979 u21 21) u85 85),Z2170,Z2170⟩,⟨Z2998,Z6957,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z755 80),Z4346,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1518,Z5195,Z1518,Z1518⟩,⟨Z2381,(R (R Z6244 u21 21) u85 85),Z2381,Z2381⟩,⟨Z3210,Z7112,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z970 91),Z4670,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u80 Z1646 80),Z5432,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2650 52),Z6484,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3382,(R (R Z7493 u21 21) u85 85),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3477,Z7540,(R u65 Z21 65)⟩,⟨Z1032,(R (R Z4752 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1760 u97 97),(R Z5490 u56 56),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u101 Z2732 101),Z6620,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z247,Z3757,Z7767,Z247⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4836 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u37 Z1974 37),(R Z5775 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2901,Z6836,Z2901,Z2901⟩⟩,⟨⟨Z643,Z4082,Z643,Z643⟩,⟨(R u27 Z1403 27),Z5075,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2265 108),Z6038,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3136 121),Z6990,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4466,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z5327,Z1543,Z1543⟩,⟨(R u108 Z2473 108),(R (R Z6351 u21 21) u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3277,Z7308,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R (R Z7578 u21 21) u85 85),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z4772 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1818,Z5544,Z1818,Z1818⟩,⟨Z2781,Z6721,Z2781,Z2781⟩⟩,⟨⟨Z326,Z3833,Z326,Z326⟩,⟨(R Z1253 u72 72),(R (R Z4856 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2058,Z5851,Z2058,Z2058⟩,⟨(R u121 Z2934 121),Z6885,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,⟨(R Z1472 u21 21),Z5115,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u101 Z2307 101),Z6098,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3178,Z7054,Z3178,Z3178⟩⟩,⟨⟨Z909,Z4550,Z909,Z909⟩,⟨(R u27 Z1565 27),Z5372,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,(R (R Z6406 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3306,Z7332,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R (R Z7621 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R Z1145 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1878 37),(R Z5613 u56 56),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2802,Z6765,Z2802,Z2802⟩⟩,⟨⟨(R u10 Z471 10),Z3881,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1354 u74 74),(R (R Z4876 u8 8) u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2122,Z5910,Z2122,Z2122⟩,⟨(R u57 Z2953 57),Z6924,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z4266,Z707,Z707⟩,⟨Z1506,Z5151,Z1506,Z1506⟩,⟨(R Z2353 u38 38),Z6131,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3198,Z7094,Z3198,Z3198⟩⟩,⟨⟨Z930,Z4626,Z930,Z930⟩,⟨Z1621,Z5405,Z1621,Z1621⟩,⟨(R Z2589 u116 116),(R (R Z6443 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3339,Z7374,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3691,Z7676,(R Z167 u8 8)⟩,⟨Z1183,(R (R Z4811 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1932 101),(R Z5734 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2845,Z6804,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4010 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u99 Z2211 99),Z5992,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6961 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4366,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1522,Z5215,Z1522,Z1522⟩,⟨(R u47 Z2389 47),Z6249,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3239,Z7122,Z3239,Z3239⟩⟩,⟨⟨(R u91 Z980 91),Z4690,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z5443,Z1650,Z1650⟩,⟨(R u52 Z2657 52),Z6509,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3390,(R (R Z7500 u21 21) u85 85),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3420,Z7509,(R u1 Z7 1)⟩,⟨Z1001,(R Z4718 u56 56),Z1001,Z1001⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5460 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u52 Z2668 52) u56 56),Z6538,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩⟩,⟨⟨(R Z189 u72 72),Z3718,Z7720,(R Z189 u72 72)⟩,⟨(R Z1196 u85 85),(R (R (R Z4822 u8 8) u56 56) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1937 101),(R Z5747 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2856,(R (R Z6812 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u10 Z567 10),(R (R Z4030 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1391 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2254 108),Z6008,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z3052,(R (R Z6970 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z815 80),Z4414,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1530,Z5314,Z1530,Z1530⟩,⟨(R u47 Z2404 47),Z6264,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3260 u111 111),Z7135,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7555,(R u65 Z28 65)⟩,⟨(R Z1040 u116 116),(R (R Z4757 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z1797 99),(R Z5495 u56 56),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2753,Z6662,Z2753,Z2753⟩⟩,⟨⟨Z290,Z3810,Z7815,Z290⟩,⟨Z1234,(R (R Z4843 u8 8) u72 72),Z1234,Z1234⟩,⟨(R u101 (R u99 Z1997 99) 101),(R Z5784 u56 56),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨Z2909,Z6847,Z2909,Z2909⟩⟩,⟨⟨Z650,Z4102,Z650,Z650⟩,⟨(R u91 Z1424 91),Z5082,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2270 108),Z6056,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3144 121),Z7000,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z887,Z4506,Z887,Z887⟩,⟨Z1548,Z5335,Z1548,Z1548⟩,⟨(R u108 Z2478 108),Z6364,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3291,Z7317,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R (R Z7587 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z1134,(R (R Z4781 u8 8) u72 72),Z1134,Z1134⟩,⟨(R (R Z1840 u35 35) u44 44),Z5550,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2791,Z6730,Z2791,Z2791⟩⟩,⟨⟨(R Z349 u72 72),Z3858,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4861 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2063 u72 72),(R Z5858 u56 56),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u121 Z2940 121),Z6891,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z680,Z4178,Z680,Z680⟩,⟨(R Z1494 u85 85),Z5125,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2325 u111 111),Z6113,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3183,Z7062,Z3183,Z3183⟩⟩,⟨⟨Z916,(R Z4575 u56 56),Z916,Z916⟩,⟨(R u91 Z1585 91),Z5383,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2555 52),(R (R Z6417 u21 21) u85 85),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3314,Z7341,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7633,(R u65 Z125 65)⟩,⟨Z1155,(R (R Z4797 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u101 Z1889 101),(R Z5648 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2821,Z6771,Z2821,Z2821⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z3977 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1362 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2145 108),Z5958,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2976 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4294,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1511,Z5177,Z1511,Z1511⟩,⟨Z2365,Z6162,Z2365,Z2365⟩,⟨Z3203,(R (R Z7101 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨Z935,Z4650,Z935,Z935⟩,⟨(R Z1631 u16 16),(R Z5414 u56 56),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2594,Z6450,Z2594,Z2594⟩,⟨Z3359,Z7387,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3436,Z7519,(R u1 Z11 1)⟩,⟨(R u52 Z1008 52),Z4731,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1733 u38 38),Z5467,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6558,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R Z193 u72 72),Z3746,Z7745,(R Z193 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z4827 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1941 101),Z5751,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2888,Z6819,Z2888,Z2888⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R (R Z4038 u8 8) u72 72),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1395 27),Z4981,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2258 108),Z6024,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u108 Z3097 108),Z6976,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4438,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1536,Z5320,Z1536,Z1536⟩,⟨Z2435,Z6272,Z2435,Z2435⟩,⟨Z3265,Z7151,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3545,(R (R Z7567 u21 21) u85 85),Z35⟩,⟨Z1107,(R (R Z4762 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u99 Z1808 99),Z5502,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2771,Z6706,Z2771,Z2771⟩⟩,⟨⟨(R Z297 u72 72),Z3817,Z7852,(R Z297 u72 72)⟩,⟨Z1242,(R (R Z4848 u8 8) u72 72),Z1242,Z1242⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5839 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2918 57),Z6862,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z657,Z4126,Z657,Z657⟩,⟨(R u91 Z1428 91),Z5087,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2274 108),Z6072,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3158,Z7015,Z3158,Z3158⟩⟩,⟨⟨Z898,Z4522,Z898,Z898⟩,⟨Z1552,(R Z5348 u56 56),Z1552,Z1552⟩,⟨(R u57 Z2497 57),Z6390,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3297,(R (R Z7321 u21 21) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3603,(R (R Z7595 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z4785 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u108 (R u99 Z1849 99) 108),Z5578,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2795,Z6736,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4866 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),Z5862,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),Z6899,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4214,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R Z1499 u85 85),Z5136,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2339,(R (R Z6118 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3188,Z7083,Z3188,Z3188⟩⟩,⟨⟨Z922,Z4594,Z922,Z922⟩,⟨(R u91 Z1592 91),Z5397,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R (R Z6425 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3319,Z7351,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3663,Z7646,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1167,(R (R Z4802 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1895 101),Z5674,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2830 u56 56),(R (R Z6793 u21 21) u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3986 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z5974,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2980 121),Z6951,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4318,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1515,(R Z5187 u56 56),Z1515,Z1515⟩,⟨Z2378,Z6238,Z2378,Z2378⟩,⟨Z3207,Z7107,Z3207,Z3207⟩⟩,⟨⟨(R u27 Z947 27),(R Z4659 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u80 Z1642 80),Z5426,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u99 Z2639 99),Z6469,(R u99 Z2639 99),(R u99 Z2639 99)⟩,⟨Z3376,(R (R Z7489 u21 21) u85 85),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,Z7528,(R u1 Z18 1)⟩,⟨Z1026,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1026,Z1026⟩,⟨Z1752,Z5487,Z1752,Z1752⟩,⟨(R u37 Z2714 37),Z6605,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3752,Z7757,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1212,(R (R Z4832 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u37 Z1962 37),(R Z5770 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2895,Z6827,Z2895,Z2895⟩⟩,⟨⟨Z621,Z4062,Z621,Z621⟩,⟨(R u27 Z1399 27),Z5066,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2262 108),Z6030,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),Z6982,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4454 u56 56),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1540,Z5324,Z1540,Z1540⟩,⟨Z2449,Z6289,Z2449,Z2449⟩,⟨Z3271,Z7171,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R (R Z7575 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z1111,(R (R Z4767 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5507,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R Z2778 u38 38),(R (R Z6718 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3824,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1250 u72 72),(R (R Z4853 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2042,(R Z5848 u56 56),Z2042,Z2042⟩,⟨(R u121 Z2931 121),Z6881,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4146,Z668,Z668⟩,⟨Z1447,Z5095,Z1447,Z1447⟩,⟨(R u37 Z2285 37),Z6094,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,Z7034,Z3173,Z3173⟩⟩,⟨⟨Z906,(R Z4538 u56 56),Z906,Z906⟩,⟨(R u27 Z1559 27),(R Z5369 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),(R (R Z6402 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,(R (R Z7329 u21 21) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R (R Z7610 u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R Z1142 u85 85),(R (R Z4789 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1857,Z5596,Z1857,Z1857⟩,⟨Z2799,Z6745,Z2799,Z2799⟩⟩,⟨⟨(R u10 Z460 10),Z3875,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1344,(R (R (R Z4872 u8 8) u56 56) u72 72),Z1344,Z1344⟩,⟨(R u121 Z2109 121),(R Z5871 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z6920,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4250,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1503,(R Z5144 u56 56),Z1503,Z1503⟩,⟨Z2348,Z6128,Z2348,Z2348⟩,⟨Z3195,Z7089,Z3195,Z3195⟩⟩,⟨⟨Z926,Z4614,Z926,Z926⟩,⟨Z1603,Z5402,Z1603,Z1603⟩,⟨Z2586,(R (R Z6440 u21 21) u85 85),Z2586,Z2586⟩,⟨Z3327,Z7360,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3670,Z7664,(R Z163 u8 8)⟩,⟨Z1180,(R (R Z4807 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1902 101),(R Z5702 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2839,Z6798,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3998 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R Z5980 u21 21) u85 85),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6958,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4350,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1519,Z5199,Z1519,Z1519⟩,⟨(R u47 Z2385 47),Z6245,(R u47 Z2385 47),(R u47 Z2385 47)⟩,⟨Z3211,Z7115,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z971 91),Z4674,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1647,Z5436,Z1647,Z1647⟩,⟨(R u52 Z2651 52),Z6488,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3384,(R (R Z7495 u21 21) u85 85),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3483,Z7543,(R u65 Z22 65)⟩,⟨Z1036,(R (R Z4753 u8 8) u72 72),Z1036,Z1036⟩,⟨(R Z1761 u97 97),Z5491,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u101 Z2734 101),Z6622,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3760,Z7768,(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4837 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 (R u99 Z1985 99) 101),Z5776,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,⟨Z2905,Z6837,Z2905,Z2905⟩⟩,⟨⟨Z644,Z4086,Z644,Z644⟩,⟨(R u27 Z1404 27),Z5076,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2266 108),Z6046,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3137 121),Z6993,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4474,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,Z5328,Z1544,Z1544⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6354,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3280,Z7309,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3575,(R (R Z7580 u21 21) u85 85),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1115,(R (R Z4774 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u52 Z1830 52),Z5545,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2783,Z6723,Z2783,Z2783⟩⟩,⟨⟨Z343,Z3835,Z343,Z343⟩,⟨Z1254,(R (R Z4857 u8 8) u72 72),Z1254,Z1254⟩,⟨(R Z2059 u72 72),Z5852,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2935 121),Z6887,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4162,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1476,Z5116,Z1476,Z1476⟩,⟨(R u101 Z2310 101),Z6099,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3179,Z7056,Z3179,Z3179⟩⟩,⟨⟨Z910,Z4554,Z910,Z910⟩,⟨(R u27 Z1566 27),Z5376,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2544 52),(R (R Z6409 u21 21) u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3308,Z7333,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R Z7622 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R Z1146 u85 85),(R (R Z4793 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1880 37),Z5619,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,(R (R Z6766 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u10 Z472 10),Z3886,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1355,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1355,Z1355⟩,⟨(R u10 Z2126 10),Z5923,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2956 57),Z6926,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4270,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1507,(R Z5153 u56 56),Z1507,Z1507⟩,⟨(R Z2354 u38 38),Z6132,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3199,(R (R Z7095 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z931,Z4630,Z931,Z931⟩,⟨Z1624,(R Z5408 u56 56),Z1624,Z1624⟩,⟨(R Z2590 u116 116),(R (R Z6444 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3341,Z7375,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z177,Z3692,Z7691,Z177⟩,⟨Z1184,(R (R Z4812 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1933 101),Z5735,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2850,(R (R Z6806 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4014 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2250 108),Z5998,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6963 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z807 80),Z4370,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1525,(R Z5218 u56 56),Z1525,Z1525⟩,⟨(R u47 Z2392 47),Z6250,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3246,Z7126,Z3246,Z3246⟩⟩,⟨⟨(R u91 Z982 91),Z4702,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u80 Z1651 80),(R Z5450 u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2661 52),Z6512,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3412,Z7501,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42945 ok42945)
