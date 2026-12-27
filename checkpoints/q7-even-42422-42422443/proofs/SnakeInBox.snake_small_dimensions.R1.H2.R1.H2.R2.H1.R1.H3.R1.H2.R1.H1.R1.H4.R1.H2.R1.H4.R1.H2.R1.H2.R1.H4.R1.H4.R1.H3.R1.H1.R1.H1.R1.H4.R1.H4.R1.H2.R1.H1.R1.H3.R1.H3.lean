import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 57349) (lf 57349)) (node (lf 35736342749213) (lf 86871083253790) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685107355) (lf 936856486645727300) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976408625308) (lf 108862657576996) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 84122371432583) (lf 3408231) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229502117) (lf 7822203199355556839452) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 8117306057544056471560) (lf 12953575599) (lf 12953575599)) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 878300893584719896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33538124849165) (lf 1112466082901360648) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489704943750) (lf 8117459182130410602508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980549845)) (node (node (lf 120409073901723) (lf 1135014320159031342) (lf 120409073901723) (lf 120409073901723)) (node (lf 864788446912544912) (lf 806234503990509600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51132995625029) (lf 8117360110635189665818) (lf 51132995625029) (lf 51132995625029)) (lf 3514795))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 98965711159348) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860061) (lf 990906279244038224) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101206689) (lf 8117459201921619902512) (lf 15101206689) (lf 15101206689))) (node (node (lf 1206988891270258698) (lf 3359091) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745419427) (lf 9298185919634883772444) (lf 11745419427) (lf 11745419427)) (node (lf 11806208975238511067168) (lf 108860778528776) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 69826438291503)) (node (node (lf 5704687645) (lf 878307490923020316) (lf 5704687645) (lf 5704687645)) (node (lf 26941189316623) (lf 990890333439754248) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679555) (lf 8117288046444081840142) (lf 1679555) (lf 1679555)) (lf 8523849851)) (node (node (lf 51131384569883) (lf 107214866939962) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916265447589) (lf 1071944680231256096) (lf 103916265447589) (lf 103916265447589)) (node (lf 1540295949585793046) (lf 120956614574106) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3244303))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 1035951069262037088) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399665325) (lf 7231754255613330292744) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604253569890156580) (lf 8781641074365243818044) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 96216999387271) (lf 3391869) (lf 96216999387271) (lf 96216999387271)) (node (lf 10920724719606218129416) (lf 864783492264230952) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12953460897) (lf 7674539165976971395084) (lf 12953460897) (lf 12953460897)) (lf 1007715)) (node (node (lf 14429642899) (lf 107212987891742) (lf 14429642899) (lf 14429642899)) (node (lf 16040452263) (lf 16577036300) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 7231970431693979353102) (lf 1695823) (lf 1695823)) (lf 8389615677)) (node (node (lf 121508719730843) (lf 13087211592) (lf 121508719730843) (lf 121508719730843)) (node (lf 2023609) (lf 12013830180) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 7231970441589584003104) (lf 8255152219) (lf 8255152219)) (lf 3277083))) (node (node (node (lf 11208302727) (lf 3359067) (lf 11208302727) (lf 11208302727)) (node (lf 55528894341157) (lf 6641539521041959993372) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 7231817306008113594376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15503777959) (lf 130855172161606) (lf 15503777959) (lf 15503777959))) (node (node (lf 114909770817679) (lf 107214061830190) (lf 114909770817679) (lf 114909770817679)) (node (lf 12550791341) (lf 9298113870836938735660) (lf 12550791341) (lf 12550791341)) (node (lf 1026937276964839618) (lf 7231916387398939181068) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1859795)) (node (node (lf 101715631349897) (lf 864785690951942188) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362477613) (lf 806232304564568090) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556881) (lf 8781641049076476379150) (lf 123709085556881) (lf 123709085556881)) (lf 17114816703)) (node (node (lf 10551816850933027094542) (lf 711652313672171544) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 3825541145) (lf 11812134960) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 120957017227296) (lf 68725987057693) (lf 68725987057693)) (lf 3375401)))) (node (node (node (node (lf 286727) (lf 3522875) (lf 286727) (lf 286727)) (node (lf 53330676293663) (lf 837764098355052588) (lf 53330676293663) (lf 53330676293663)) (node (lf 16845856923) (lf 16577495108) (lf 16845856923) (lf 16845856923)) (node (lf 193520556802080) (lf 8781587017975575740452) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 6198790635083801870468) (lf 3539303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 9371729701549977747484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325087) (lf 7674638242969750470664) (lf 12819325087) (lf 12819325087)) (lf 1024107)) (node (node (lf 221203) (lf 954870333587488792) (lf 221203) (lf 221203)) (node (lf 11879686309) (lf 806232303356608520) (lf 11879686309) (lf 11879686309)) (node (lf 44535120437257) (lf 114358605185036) (lf 44535120437257) (lf 44535120437257)) (lf 16443416757)) (node (node (lf 981886983818403986) (lf 954870335466537012) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 483379) (lf 792721503333777440) (lf 483379) (lf 483379)) (node (lf 7852433477) (lf 8117414153830718210074) (lf 7852433477) (lf 7852433477)) (lf 3211529))) (node (node (node (lf 873787397950718084) (lf 3162439) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521223381137) (lf 1026922979286351930) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311917) (lf 13959618640) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913024035) (lf 120958090969136) (lf 6913024035) (lf 6913024035))) (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515783) (lf 756691603649003550) (lf 15503515783) (lf 15503515783)) (node (lf 106115691323553) (lf 8781587002582412951560) (lf 106115691323553) (lf 106115691323553)) (lf 1144045712696983758)) (node (node (lf 10182981059645553131524) (lf 1008913529384468508) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 61027123585039) (lf 16577003528) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794255) (lf 6936714440123032567822) (lf 1794255) (lf 1794255)) (lf 8523833403)) (node (node (lf 33537319477261) (lf 954870336271843392) (lf 33537319477261) (lf 33537319477261)) (node (lf 1098979476296319140) (lf 792723702357032996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108003719927611542) (lf 6936714450018637217824) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3178833) (lf 13221601413) (lf 13221601413)) (node (lf 6644080675) (lf 1135032460087623780) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021037) (lf 8781280757807751200776) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 108864805060676) (lf 16443547845) (lf 16443547845))) (node (node (lf 927828394321764486) (lf 3359103) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879653543) (lf 6862999537914772619308) (lf 11879653543) (lf 11879653543)) (node (lf 680003) (lf 6936696424625011425292) (lf 680003) (lf 680003)) (lf 111830139851395718072385586)) (node (node (lf 7895918115861830975622) (lf 878300894658461736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403384938639) (lf 806234502782550030) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 7674728318260832927758) (lf 7449731143) (lf 7449731143)) (lf 16980599005)) (node (node (lf 121508719730829) (lf 1026937276360065108) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564839) (lf 882803945067020336) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 7305793446681575456800) (lf 16846135515) (lf 16846135515)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 6641602571436743295004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 6936696422425988169736) (lf 1564735) (lf 1564735)) (node (lf 1884388) (lf 130856648556636) (lf 1884388) (lf 1884388))) (node (node (lf 114908697043081) (lf 13087408200) (lf 114908697043081) (lf 114908697043081)) (node (lf 102266259734690) (lf 1008901980485648430) (lf 102266259734690) (lf 102266259734690)) (node (lf 8412670172895966150788) (lf 96766418878476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007157)) (node (node (lf 828750302635278472) (lf 1008913530458210348) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751783085) (lf 882803943590625306) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322190992) (lf 7231844337501482516506) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114833121)) (node (node (lf 88521357582479) (lf 774704907478728732) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 1112519961656279088) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 7231916400593078714404) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522857)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 53330676293657) (lf 1026915282704957484) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026797) (lf 936857586157355078) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 103365904662576) (lf 1843421) (lf 1843421))) (node (node (lf 756688309946753158) (lf 3309933) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1368103) (lf 7822257242551085383708) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 7231970428395444469768) (lf 17114325151) (lf 17114325151)) (lf 1024045)) (node (node (lf 14161207443) (lf 1135014318682636312) (lf 14161207443) (lf 14161207443)) (node (lf 11611185293) (lf 846775145363636232) (lf 11611185293) (lf 11611185293)) (node (lf 745551) (lf 130851279847436) (lf 745551) (lf 745551)) (lf 974935)) (node (node (lf 18143888236557) (lf 107214464286772) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532083) (lf 1112496870838009888) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 107762474844186) (lf 121510330785989) (lf 121510330785989)) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3375433) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454621) (lf 116557896908872) (lf 123708011454621) (lf 123708011454621)) (node (lf 95507501207548606221221916) (lf 14765416540) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 8117450201319434911804) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786663433) (lf 1008893184392626206) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557171361) (lf 6051171644292049518604) (lf 106115557171361) (lf 106115557171361)) (lf 1144045712428351662)) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 5838675991) (lf 5838675991)) (node (lf 11879702671) (lf 1112485874379390988) (lf 11879702671) (lf 11879702671)) (node (lf 1925339) (lf 8117306060842591354894) (lf 1925339) (lf 1925339)) (lf 16980599019)) (node (node (lf 6241361933) (lf 107215269593152) (lf 6241361933) (lf 6241361933)) (node (lf 974905) (lf 891811143516471332) (lf 974905) (lf 974905)) (node (lf 15101239449) (lf 90170691190816) (lf 15101239449) (lf 15101239449)) (lf 3293461))) (node (node (node (lf 1543577607) (lf 3342675) (lf 1543577607) (lf 1543577607)) (node (lf 15235063971) (lf 6346391613663047041048) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472885) (lf 7231763262812585050120) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099004218327990436) (lf 8781587035567761784900) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 79724190736521) (lf 3506559) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879653541) (lf 9297969755648862617644) (lf 11879653541) (lf 11879653541)) (node (lf 1728707) (lf 8117288045344570212364) (lf 1728707) (lf 1728707)) (lf 2007251)) (node (node (lf 2214797321) (lf 954870334661230632) (lf 2214797321) (lf 2214797321)) (node (lf 26941189365801) (lf 1112496869630050318) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040730831) (lf 7674737325460087685134) (lf 16040730831) (lf 16040730831)) (lf 16980549821)) (node (node (lf 990895282853224588) (lf 1135024766928781398) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2023575) (lf 936847140595564592) (lf 2023575) (lf 2023575)) (node (lf 1126020867820241050) (lf 8781532972581023940640) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3326241))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 125905424130211) (lf 7822194192156302082076) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523358271) (lf 8117288043145546956808) (lf 8523358271) (lf 8523358271)) (lf 1884328)) (node (node (lf 97317584773257) (lf 125357412974692) (lf 97317584773257) (lf 97317584773257)) (node (lf 128655344124066) (lf 954865383637680186) (lf 128655344124066) (lf 128655344124066)) (node (lf 98530627489893313900199942) (lf 103363488743436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121131061)) (node (node (lf 50031738740763) (lf 1144021519279570988) (lf 50031738740763) (lf 50031738740763)) (node (lf 106114751783057) (lf 936833390257528858) (lf 106114751783057) (lf 106114751783057)) (node (lf 5704933395) (lf 8781370839695903424538) (lf 5704933395) (lf 5704933395)) (lf 17047716064)) (node (node (lf 7010483411371519295630) (lf 85771571232796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416524441) (lf 990895284127760444) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 96768029491236) (lf 123709890928797) (lf 123709890928797)) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516209176) (lf 864790094165835828) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064504349) (lf 1112510067527876678) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304993) (lf 8117450194722365145136) (lf 15101304993) (lf 15101304993))) (node (node (lf 221195) (lf 3441009) (lf 221195) (lf 221195)) (node (lf 6912598055) (lf 9298023790048298139676) (lf 6912598055) (lf 6912598055)) (node (lf 35737953509409) (lf 8117450172732132589576) (lf 35737953509409) (lf 35737953509409)) (lf 7449960551)) (node (node (lf 5704687635) (lf 878296495806578716) (lf 5704687635) (lf 5704687635)) (node (lf 103915728511117) (lf 891811141637423112) (lf 103915728511117) (lf 103915728511117)) (node (lf 876611) (lf 6493974567954688507918) (lf 876611) (lf 876611)) (lf 206716307161204)) (node (node (lf 4093878299) (lf 878307492936286266) (lf 4093878299) (lf 4093878299)) (node (lf 4094107701) (lf 1112510064977739808) (lf 4094107701) (lf 4094107701)) (node (lf 134705007206597) (lf 8781541976481743814682) (lf 134705007206597) (lf 134705007206597)) (lf 3293453))) (node (node (node (lf 4630618117) (lf 3490121) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454609) (lf 1008922874427998292) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557187765) (lf 15972884590) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778806309) (lf 108864268189756) (lf 6778806309) (lf 6778806309))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 10920724719606218145828) (lf 783718698971414568) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12953559201) (lf 5903651734897633214476) (lf 12953559201) (lf 12953559201)) (lf 7449747505)) (node (node (lf 10671562903) (lf 878307491057238046) (lf 10671562903) (lf 10671562903)) (node (lf 105015240155279) (lf 936847138179645452) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 7674638246268285353998) (lf 14027432077) (lf 14027432077)) (lf 16846119099)) (node (node (lf 103914654638235) (lf 117660831105096) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515699) (lf 936838890433151012) (lf 1515699) (lf 1515699)) (node (lf 15034138776) (lf 7674638256163890004000) (lf 15034138776) (lf 15034138776)) (lf 3490073))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 29139809902627) (lf 8412471985918548705304) (lf 29139809902627) (lf 29139809902627)) (node (lf 103915996946589) (lf 8781289765007005958152) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040911075) (lf 114362497499206) (lf 16040911075) (lf 16040911075))) (node (node (lf 88520417992841) (lf 107212853870620) (lf 88520417992841) (lf 88520417992841)) (node (lf 12416589993) (lf 9298023798844391161900) (lf 12416589993) (lf 12416589993)) (node (lf 11953868501719538221060) (lf 7674584201973245181964) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2023603)) (node (node (lf 10330428900450345598984) (lf 1144021519011135528) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3288719401) (lf 9529876494) (lf 3288719401) (lf 3288719401)) (node (lf 16040714383) (lf 8117504219226196017166) (lf 16040714383) (lf 16040714383)) (lf 14093884496544902529086)) (node (node (lf 34636831121423) (lf 1135032463510175844) (lf 34636831121423) (lf 34636831121423)) (node (lf 8120639541) (lf 990888683031461936) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 8781541979780278698016) (lf 53332555816989) (lf 53332555816989)) (lf 3195173))) (node (node (node (lf 9740205143286557491204) (lf 3539297) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119098552453) (lf 9297933718055750565916) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 6936714436824497684488) (lf 4228243487) (lf 4228243487)) (lf 876643)) (node (node (lf 6493974569610265067656) (lf 139651064135806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288703013) (lf 1035933474257174592) (lf 3288703013) (lf 3288703013)) (node (lf 1035945575865442498) (lf 8117450174931155845132) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7852564565)) (node (node (lf 102815008792731) (lf 107214061240366) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751733905) (lf 12013748250) (lf 106114751733905) (lf 106114751733905)) (node (lf 14698586323) (lf 7674584209669826576410) (lf 14698586323) (lf 14698586323)) (lf 3162371)) (node (node (lf 855771900802154638) (lf 85771571626012) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550665754) (lf 16577429564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 107763145932836) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3473717))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 837761899331797032) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845873339) (lf 1112503470323793988) (lf 16845873339) (lf 16845873339)) (node (lf 1843297) (lf 8781541981979301953572) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436549) (lf 8412499009715336232988) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575583) (lf 90169080578056) (lf 12953575583) (lf 12953575583)) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 878304192119652376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094009381) (lf 1112467182413004808) (lf 4094009381) (lf 4094009381)) (node (lf 44535120453701) (lf 108861046964236) (lf 44535120453701) (lf 44535120453701)) (lf 16980549813)) (node (node (lf 837756402579759250) (lf 878304193998700596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864788446912512144) (lf 738678307805233184) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5704933445) (lf 96767358402586) (lf 5704933445) (lf 5704933445)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 1135006071808557108) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221977645) (lf 1112510068198965328) (lf 35738221977645) (lf 35738221977645)) (node (lf 1859683) (lf 108863462883376) (lf 1859683) (lf 1859683))) (node (node (lf 9887652997285959254020) (lf 3391859) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503515811) (lf 9371972895929856196636) (lf 15503515811) (lf 15503515811)) (node (lf 11806208974138999439392) (lf 8781541966586139164680) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 110621361574202983892762670)) (node (node (lf 10182836931263069306884) (lf 107212853280796) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 34637904994319) (lf 1112510063367127048) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794253) (lf 87970459942926) (lf 1794253) (lf 1794253)) (lf 8389615707)) (node (node (lf 2214830093) (lf 1135014320964337722) (lf 2214830093) (lf 2214830093)) (node (lf 846777897163571364) (lf 1112519960582537248) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134471) (lf 8781641055673546145818) (lf 14430134471) (lf 14430134471)) (lf 3260687))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671490523280) (lf 123154966970464) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103916399665309) (lf 7305541231908302716936) (lf 103916399665309) (lf 103916399665309)) (node (lf 15369789637) (lf 130854501072956) (lf 15369789637) (lf 15369789637))) (node (node (lf 96217938927759) (lf 3416479) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318121824421) (lf 1008898681950765096) (lf 97318121824421) (lf 97318121824421)) (node (lf 7121298999747529801888) (lf 8117261023746805940236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1007699)) (node (node (lf 10671546503) (lf 1135014319085289502) (lf 10671546503) (lf 10671546503)) (node (lf 12819226767) (lf 1071955127001006092) (lf 12819226767) (lf 12819226767)) (node (lf 5436465223) (lf 7305757407988951777294) (lf 5436465223) (lf 5436465223)) (lf 8389566557)) (node (node (lf 103914654638221) (lf 138551552344136) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564851) (lf 11006828580) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 8117414157129253093408) (lf 6241869851) (lf 6241869851)) (lf 3293467))) (node (node (node (lf 13355786375) (lf 3539291) (lf 13355786375) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 6420223628153316507676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 84671522357256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143297191) (lf 120960238452816) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 114910844559503) (lf 107214464483380) (lf 114910844559503) (lf 114910844559503)) (node (lf 15772016813) (lf 9298167914032467279916) (lf 15772016813) (lf 15772016813)) (node (lf 954875284410613892) (lf 7305703363693911605260) (lf 954875284410613892) (lf 954875284410613892)) (lf 1859763)) (node (node (lf 10805780617) (lf 878307491996762156) (lf 10805780617) (lf 10805780617)) (node (lf 4362477609) (lf 806234503587856410) (lf 4362477609) (lf 4362477609)) (node (lf 123159329751244) (lf 130851414065166) (lf 123159329751244) (lf 123159329751244)) (lf 17114718399)) (node (node (lf 88521357615255) (lf 774702708455473176) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 16577331248) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 8781641058972081029152) (lf 68725718556701) (lf 68725718556701)) (lf 3424553)))) (node (node (node (node (lf 548871) (lf 3244349) (lf 548871) (lf 548871)) (node (lf 35736342732825) (lf 94567664255020) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224227824150620029082) (lf 1071964475467087940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556703776) (lf 120957285662756) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 684626317392527492) (lf 3178861) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526037914533249156) (lf 810733699665920028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325179) (lf 8117360100739585015816) (lf 17114325179) (lf 17114325179)) (lf 876589)) (node (node (lf 679955) (lf 1008913529116033048) (lf 679955) (lf 679955)) (node (lf 12685025453) (lf 1112477078017802248) (lf 12685025453) (lf 12685025453)) (node (lf 1477224663142154308) (lf 8781587004781436207116) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 991351)) (node (node (lf 981886983952621714) (lf 1008913530995081268) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417827) (lf 1112485875721568288) (lf 417827) (lf 417827)) (node (lf 12544308438262509879364) (lf 103364428267546) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3227913))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 106113677893785) (lf 102264246042682) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311901) (lf 16577593424) (lf 68723839311901) (lf 68723839311901)) (node (lf 106993846205060452603936802) (lf 8781641067768174051376) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 918820095555379332) (lf 3375481) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486285992611741450374) (lf 7822176178857304195102) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575601) (lf 120955406614536) (lf 12953575601) (lf 12953575601)) (lf 1144045712696983726)) (node (node (lf 10182981059645553180676) (lf 1026927927893983260) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 11142328850567662002214) (lf 1071955126732570632) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1925327) (lf 7231862345302922264590) (lf 1925327) (lf 1925327)) (lf 8255135803)) (node (node (lf 51129505521677) (lf 963877535526600768) (lf 51129505521677) (lf 51129505521677)) (node (lf 1098981675319574692) (lf 1112485875990003748) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255893) (lf 7305649331493499338784) (lf 15101255893) (lf 15101255893)) (lf 3195157))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 10699552943005363372067) (lf 138548129792120) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139100906021021) (lf 5682236760618164142088) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547813) (lf 8781541999571487998020) (lf 16443547813) (lf 16443547813))) (node (node (lf 927837190414786694) (lf 3383707) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11342766217) (lf 7084360466799689891884) (lf 11342766217) (lf 11342766217)) (node (lf 811075) (lf 7231844329804901122060) (lf 811075) (lf 811075)) (lf 2023669)) (node (node (lf 1253401) (lf 878304193193394216) (lf 1253401) (lf 1253401)) (node (lf 131404458745999) (lf 1112479277443743758) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 8117450176030667472910) (lf 5302181903) (lf 5302181903)) (lf 16980598973)) (node (node (lf 846764701413228684) (lf 116561319755860) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564823) (lf 1112496871911751728) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 7674728328156437577760) (lf 14832853147) (lf 14832853147)) (lf 3178785))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044227608580) (lf 6862963500321660567580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592315) (lf 7231844327605877866504) (lf 4362592315) (lf 4362592315)) (lf 15436906664)) (node (node (lf 97317584773261) (lf 116561319952468) (lf 97317584773261) (lf 97317584773261)) (node (lf 128654538801314) (lf 95665565270062) (lf 128654538801314) (lf 128654538801314)) (node (lf 1630279) (lf 8781442889593360089100) (lf 1630279) (lf 1630279)) (lf 8389599349)) (node (node (lf 1269787) (lf 1026927928967725100) (lf 1269787) (lf 1269787)) (node (lf 97318524526737) (lf 1112496870435356698) (lf 97318524526737) (lf 97318524526737)) (node (lf 123159329751184) (lf 7674566195271317061658) (lf 123159329751184) (lf 123159329751184)) (lf 17114833089)) (node (node (lf 105014166282383) (lf 783712106733486108) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622745) (lf 1112496872717058108) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 7305703376888051138596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3359023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808796184) (lf 94567664648236) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026781) (lf 936857582130823238) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304993) (lf 8781496952580097933360) (lf 15101304993) (lf 15101304993))) (node (node (lf 756688309946753156) (lf 3342701) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3154452519) (lf 8412553052910864777244) (lf 3154452519) (lf 3154452519)) (node (lf 1581121) (lf 103363220307976) (lf 1581121) (lf 1581121)) (lf 8389435437)) (node (node (lf 14161240211) (lf 1144021517937393688) (lf 14161240211) (lf 14161240211)) (node (lf 12684992653) (lf 882803942382665736) (lf 12684992653) (lf 12684992653)) (node (lf 876623) (lf 5903651735997144842254) (lf 876623) (lf 876623)) (lf 2089207)) (node (node (lf 33537319477275) (lf 1135006070465789963) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466531) (lf 936847139521822752) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 8781532969282489057306) (lf 14832804037) (lf 14832804037)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3408201) (lf 4630585349) (lf 4630585349)) (node (lf 106113677861009) (lf 123154966773832) (lf 106113677861009) (lf 106113677861009)) (node (lf 95509714830349899919622172) (lf 16577691740) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 107764756545596) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 26940786647049) (lf 954849990474891294) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953559225) (lf 7231763265011608305676) (lf 12953559225) (lf 12953559225)) (lf 9372022478413690945710)) (node (node (lf 2080563219) (lf 878296495940796446) (lf 2080563219) (lf 2080563219)) (node (lf 16040468655) (lf 882803942651101196) (lf 16040468655) (lf 16040468655)) (node (lf 1053962173398220994) (lf 90169483231246) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16980598971)) (node (node (lf 6241624093) (lf 1135014321366990912) (lf 6241624093) (lf 6241624093)) (node (lf 516135) (lf 1112497970618089508) (lf 516135) (lf 516135)) (node (lf 15034138836) (lf 8781388857392947822624) (lf 15034138836) (lf 15034138836)) (lf 3326229))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 6641539518842936737816) (lf 1368227) (lf 1368227)) (node (lf 106115557073053) (lf 7674485120582419595272) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 120959433146436) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992845) (lf 3539327) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716168319113) (lf 7084387488397454164012) (lf 101716168319113) (lf 101716168319113)) (node (lf 1859779) (lf 87970325725196) (lf 1859779) (lf 1859779)) (lf 2007219)) (node (node (lf 3825475609) (lf 1008913530189774888) (lf 3825475609) (lf 3825475609)) (node (lf 35737416622125) (lf 1112497969141694478) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448463) (lf 8117459183229922230286) (lf 14027448463) (lf 14027448463)) (lf 16980353213)) (node (node (lf 1302559) (lf 1026943873429831776) (lf 1302559) (lf 1302559)) (node (lf 9076653869361316282518) (lf 936845487502917680) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 7674737335355692335136) (lf 1810525) (lf 1810525)) (lf 3391779))) (node (node (node (lf 22541666164743) (lf 3440993) (lf 22541666164743) (lf 22541666164743)) (node (lf 99517413499043) (lf 8264916049926136627228) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 87970057289736) (lf 4228341807) (lf 4228341807)) (lf 1867944)) (node (node (lf 114909770817673) (lf 126456924602470) (lf 114909770817673) (lf 114909770817673)) (node (lf 1417261) (lf 954868679756546112) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 8781496932788888633356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566565)) (node (node (lf 85231410240267290920763402) (lf 878300895061114926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751766697) (lf 936847139119169562) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 6493992588950267789338) (lf 6107619411) (lf 6107619411)) (lf 17047716032)) (node (node (lf 720663361889681550) (lf 954848892573876252) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 864792845361676440) (lf 12616958003) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 139103322218653) (lf 8781442902787499622436) (lf 139103322218653) (lf 139103322218653)) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 88521357631633) (lf 98965710766132) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570860085) (lf 13289021510) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843409) (lf 107763951239216) (lf 1843409) (lf 1843409))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 11745435815) (lf 8412670146501176623132) (lf 11745435815) (lf 11745435815)) (node (lf 11806208975238779568176) (lf 107761266884616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8523735143)) (node (node (lf 3557007385) (lf 878297595318222876) (lf 3557007385) (lf 3557007385)) (node (lf 103915460010125) (lf 1112497968739041288) (lf 103915460010125) (lf 103915460010125)) (node (lf 876635) (lf 6936696425724523053070) (lf 876635) (lf 876635)) (lf 1693419988264583224)) (node (node (lf 6241361947) (lf 107214866546746) (lf 6241361947) (lf 6241361947)) (node (lf 3825639461) (lf 12013797408) (lf 3825639461) (lf 3825639461)) (node (lf 1098999269653364932) (lf 8117504225823265783834) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326221))) (node (node (node (lf 303109) (lf 3539273) (lf 303109) (lf 303109)) (node (lf 8264866511433774596240) (lf 1026937272937513044) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115557187757) (lf 16577839214) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 8781541995173441486908) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593105864873598986) (lf 3219847) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 10920688686960707141640) (lf 7084360464600666636328) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115288670369) (lf 6493947545257412608012) (lf 106115288670369) (lf 106115288670369)) (lf 663601)) (node (node (lf 10268893319) (lf 107212987498526) (lf 10268893319) (lf 10268893319)) (node (lf 131404458762415) (lf 1112503466565697548) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738501) (lf 8117360104038119899150) (lf 14832738501) (lf 14832738501)) (lf 9372081034554964132026)) (node (node (lf 121506840682651) (lf 123158389325896) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564857) (lf 1112503468176310308) (lf 1564857) (lf 1564857)) (node (lf 15034122392) (lf 8117360113933724549152) (lf 15034122392) (lf 15034122392)) (lf 3162395))) (node (node (node (lf 4764852231) (lf 3473751) (lf 4764852231) (lf 4764852231)) (node (lf 55528088969251) (lf 783709902878392344) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971885) (lf 5903651732698609958920) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007367) (lf 8781587036667273412678) (lf 15504007367) (lf 15504007367))) (node (node (lf 97316511015049) (lf 107212988088350) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879653513) (lf 94566053642284) (lf 11879653513) (lf 11879653513)) (node (lf 11953940559313576148996) (lf 8117306059743079727116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056419)) (node (node (lf 88520954929289) (lf 878297596391964716) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362477615) (lf 12013649934) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 114358739402766) (lf 1712209) (lf 1712209)) (lf 1720444884832141374)) (node (node (lf 17044242358287) (lf 1144039662764933220) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362543145) (lf 1112510066051481648) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 8117504229121800667168) (lf 68725718605909) (lf 68725718605909)) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125905692598437) (lf 9371720694350722990108) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 7231862342004387381256) (lf 8523341871) (lf 8523341871)) (lf 1007723)) (node (node (lf 7674566190327676371080) (lf 878287699444989976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538393350157) (lf 105561169920064) (lf 33538393350157) (lf 33538393350157)) (node (lf 963883583311200390) (lf 107761535320076) (lf 963883583311200390) (lf 963883583311200390)) (lf 7852564533)) (node (node (lf 120407194837147) (lf 954870335063883822) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084346957107568115856) (lf 16577151002) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134419) (lf 90170288537626) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 855771350710796430) (lf 1134992877669023772) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11585104750433446281242) (lf 1071960077420576828) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9298167940976811344028) (lf 8781532974780047196196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 35736342749209) (lf 92368640999464) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325083) (lf 990899682174271556) (lf 12819325083) (lf 12819325083)) (node (lf 53332555735073) (lf 8117504231320823922724) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 92918464454789) (lf 3457383) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 783712105122873372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114341567) (lf 8781388844198808289288) (lf 17114341567) (lf 17114341567)) (lf 2056427)) (node (node (lf 1204243) (lf 878307490654584856) (lf 1204243) (lf 1204243)) (node (lf 3020201997) (lf 806229004821676040) (lf 3020201997) (lf 3020201997)) (node (lf 40136939708425) (lf 8781541968785162420236) (lf 40136939708425) (lf 40136939708425)) (lf 16443547861)) (node (node (lf 981871590655615122) (lf 878307492533633076) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864788446778294416) (lf 1112479278651703328) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327672045637) (lf 8781442897289941483546) (lf 64327672045637) (lf 64327672045637)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 106113677910161) (lf 954865385248292922) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977629) (lf 13959299123) (lf 35738221977629) (lf 35738221977629)) (node (lf 6913040483) (lf 8117504237917893689392) (lf 6913040483) (lf 6913040483))) (node (node (lf 95118293082253) (lf 3473779) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419399) (lf 1134992876326813724) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421873) (lf 8117504215927661133832) (lf 106115691421873) (lf 106115691421873)) (lf 140203773485287)) (node (node (lf 10182981046451145162756) (lf 954870333855924252) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 61026184060943) (lf 12013600776) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925325) (lf 8781370833098833657870) (lf 1925325) (lf 1925325)) (lf 8389615675)) (node (node (lf 4093911069) (lf 1144021520219095098) (lf 4093911069) (lf 4093911069)) (node (lf 9002857885867424759972) (lf 792723697793630244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 130852219371546) (lf 14430036119) (lf 14430036119)) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 1135030261064368224) (lf 1335331) (lf 1335331)) (node (lf 139100906021045) (lf 7674476113383164837896) (lf 139100906021045) (lf 139100906021045)) (node (lf 15369789605) (lf 7674737355146901635140) (lf 15369789605) (lf 15369789605))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 92919941079177) (lf 1134999473396187176) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 84671790792716) (lf 565315) (lf 565315)) (lf 1007667)) (node (node (lf 14429708439) (lf 878296496611885096) (lf 14429708439) (lf 14429708439)) (node (lf 16040583343) (lf 806232303759261710) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 103363622961166) (lf 7449747535) (lf 7449747535)) (lf 8389369917)) (node (node (lf 121506840682637) (lf 139651063988296) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466535) (lf 16577232932) (lf 1466535) (lf 1466535)) (node (lf 12765696388745191374874) (lf 103364830920736) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326235))) (node (node (node (lf 10134610055) (lf 3178845) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414894044227608610) (lf 7084306414808068325404) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697948) (lf 8781343808202534502408) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076870067985174806694) (lf 8781641085360360095824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 88520417976457) (lf 107214867136570) (lf 88520417976457) (lf 88520417976457)) (node (lf 12550774947) (lf 810743595270570030) (lf 12550774947) (lf 12550774947)) (node (lf 1026932878448541828) (lf 7674638245168773726220) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1728691)) (node (node (lf 12416458905) (lf 107213927022636) (lf 12416458905) (lf 12416458905)) (node (lf 11215908654132681343016) (lf 1112485875318915098) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1008921229322190992) (lf 6051252716781923729434) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140204578824383)) (node (node (lf 88521357615247) (lf 954846693550620696) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 1071953475719815216) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 130852622024736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3457321)))) (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 53328528777241) (lf 954857688666898476) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 1112519962998456388) (lf 1548349) (lf 1548349)) (node (lf 1585320401323032608) (lf 8781641061171104284708) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 756683911430455428) (lf 3195245) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526040113556504708) (lf 810733702887145500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 96766150443016) (lf 12819226783) (lf 12819226783)) (lf 1024101)) (node (node (lf 1812127763) (lf 1026927927625547800) (lf 1812127763) (lf 1812127763)) (node (lf 11879686285) (lf 806234502379896840) (lf 11879686285) (lf 11879686285)) (node (lf 1477224663142154248) (lf 120955675049996) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 1040503)) (node (node (lf 1286173) (lf 1026927929504596020) (lf 1286173) (lf 1286173)) (node (lf 417811) (lf 846764694902824992) (lf 417811) (lf 417811)) (node (lf 14832804051) (lf 7305793443383040573466) (lf 14832804051) (lf 14832804051)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 106113677893777) (lf 1135009370343440442) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570810925) (lf 1071971072536854608) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 130853695766576) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1384489) (lf 6641602572536254922782) (lf 1384489) (lf 1384489)) (node (lf 12953575585) (lf 8781641045777941495816) (lf 12953575585) (lf 12953575585)) (lf 1076488969238724782)) (node (node (lf 1237015) (lf 1035935127148740636) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 1112519958971924488) (lf 11879702695) (lf 11879702695)) (node (lf 1794243) (lf 7305649321597894688782) (lf 1794243) (lf 1794243)) (lf 114248139091603012690067514)) (node (node (lf 51131384602653) (lf 1008913531800387648) (lf 51131384602653) (lf 51131384602653)) (node (lf 516153) (lf 882803944261713956) (lf 516153) (lf 516153)) (node (lf 14430150809) (lf 7674584212968361459744) (lf 14430150809) (lf 14430150809)) (lf 3227925))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 5829873772398985314328) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 6493893499862860808200) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369543845) (lf 8117504248913009967172) (lf 15369543845) (lf 15369543845))) (node (node (lf 927837191354318991) (lf 3441023) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101716705222821) (lf 810742495758942252) (lf 101716705222821) (lf 101716705222821)) (node (lf 1614019) (lf 7305631306099873546252) (lf 1614019) (lf 1614019)) (lf 2056437)) (node (node (lf 1677910025) (lf 878307491728326696) (lf 1677910025) (lf 1677910025)) (node (lf 8781505959783715618958) (lf 1112485874513608718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 107761669537806) (lf 7449731087) (lf 7449731087)) (lf 139105067049149)) (node (node (lf 990879889489084556) (lf 1135023667417153620) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023615) (lf 1112497971423395888) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 8117450185926272122912) (lf 14698569883) (lf 14698569883)) (lf 3211553))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552483) (lf 7084324429206577840156) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592303) (lf 7305631303900850290696) (lf 4362592303) (lf 4362592303)) (lf 15436906664)) (node (node (lf 114909770817677) (lf 117660831580246) (lf 114909770817677) (lf 114909770817677)) (node (lf 128655344124076) (lf 864790089333997620) (lf 128655344124076) (lf 128655344124076)) (node (lf 56630687899719) (lf 7305757406889440149516) (lf 56630687899719) (lf 56630687899719)) (lf 8121131109)) (node (node (lf 32437673631771) (lf 107213927415852) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 891811142845382682) (lf 106114751783081) (lf 106114751783081)) (node (lf 123159329734800) (lf 8117288053041151606810) (lf 123159329734800) (lf 123159329734800)) (lf 17114603713)) (node (node (lf 87421577519247) (lf 810733704497758236) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526441) (lf 891816092325429308) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 7674638258362913259556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3440943)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884652056) (lf 1135001673762045996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311931) (lf 1112503470458011718) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305041) (lf 7305793455477668479024) (lf 15101305041) (lf 15101305041))) (node (node (lf 106507) (lf 3285391) (lf 106507) (lf 106507)) (node (lf 6912548903) (lf 9297996768450533867548) (lf 6912548903) (lf 6912548903)) (node (lf 35738356260897) (lf 8781496930589865377800) (lf 35738356260897) (lf 35738356260897)) (lf 1639378441198141484)) (node (node (lf 945853788618670227) (lf 878288799225069596) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103915728511141) (lf 882780301741817864) (lf 103915728511141) (lf 103915728511141)) (node (lf 647179) (lf 84671925010446) (lf 647179) (lf 647179)) (lf 2023655)) (node (node (lf 51129505521691) (lf 1135014320561684532) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466515) (lf 1112503467907874848) (lf 1466515) (lf 1466515)) (node (lf 16443482325) (lf 8117459189826991996954) (lf 16443482325) (lf 16443482325)) (lf 3244301))) (node (node (node (lf 106501) (lf 3424585) (lf 106501) (lf 106501)) (node (lf 123705863905425) (lf 9664659528) (lf 123705863905425) (lf 123705863905425)) (node (lf 95509714816837451367415836) (lf 15972810803) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 8781532987974186729532) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750407) (lf 3506553) (lf 25840603750407) (lf 25840603750407)) (node (lf 31338833158153) (lf 774711499716657192) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557105825) (lf 78074720927756) (lf 106115557105825) (lf 106115557105825)) (lf 909393)) (node (node (lf 5838725143) (lf 878300893987373086) (lf 5838725143) (lf 5838725143)) (node (lf 97318524477583) (lf 891811141905858572) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432133) (lf 8781388847497343172622) (lf 14027432133) (lf 14027432133)) (lf 17114816731)) (node (node (lf 51131384569869) (lf 1144021520621748288) (lf 51131384569869) (lf 51131384569869)) (node (lf 516119) (lf 936838887815667748) (lf 516119) (lf 516119)) (node (lf 123159665344664) (lf 7231916398394055458848) (lf 123159665344664) (lf 123159665344664)) (lf 3375385))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 1859747) (lf 6862900447727854010392) (lf 1859747) (lf 1859747)) (node (lf 139101174472877) (lf 8117206978352254140424) (lf 139101174472877) (lf 139101174472877)) (node (lf 13208400242012121219110) (lf 8781641078763290329156) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 97316511015053) (lf 107212585435160) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524453) (lf 9297996777246626889772) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 8781370831999322030092) (lf 1613893) (lf 1613893)) (lf 2056439)) (node (node (lf 3825410057) (lf 107213658980392) (lf 3825410057) (lf 3825410057)) (node (lf 3288719405) (lf 936847138313863182) (lf 3288719405) (lf 3288719405)) (node (lf 16040714439) (lf 108861181181966) (lf 16040714439) (lf 16040714439)) (lf 139104664395965)) (node (node (lf 18144022454287) (lf 1135030264486920288) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543157) (lf 1112503468981616688) (lf 4362543157) (lf 4362543157)) (node (lf 53332555817045) (lf 8117459193125526880288) (lf 53332555817045) (lf 53332555817045)) (lf 3457315))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229436579) (lf 8412490002516081475612) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341791) (lf 8781370829800298774536) (lf 4228341791) (lf 4228341791)) (lf 1925227)) (node (node (lf 114910844559497) (lf 13087408248) (lf 114910844559497) (lf 114910844559497)) (node (lf 33538393350181) (lf 1008911876090298432) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217821732469624815622) (lf 7305793435686459179020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389566549)) (node (node (lf 85232590831888008332066826) (lf 878304193596047406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97318390276241) (lf 1112503467505221658) (lf 97318390276241) (lf 97318390276241)) (node (lf 102157552558725185994768402) (lf 7231862351899992031258) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17047486656)) (node (node (lf 855771900802187414) (lf 1008892088102420508) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1531963) (lf 12617932860) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 7305757420083579682852) (lf 139103053717661) (lf 139103053717661)) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 1008905282241953844) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064438813) (lf 16577511494) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101206689) (lf 8781532981377116962864) (lf 15101206689) (lf 15101206689))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342766215) (lf 9298113862040845713436) (lf 11342766215) (lf 11342766215)) (node (lf 11806208975238779568160) (lf 8781532959386884407304) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7449927727)) (node (node (lf 5704491033) (lf 878300893853155356) (lf 5704491033) (lf 5704491033)) (node (lf 846773498580074636) (lf 936847137911209992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175328519692063621130) (lf 7305631307199385174030) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 206716307161144)) (node (node (lf 33537051025421) (lf 954870335869190202) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074917) (lf 16577200160) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 114359544709146) (lf 1761367) (lf 1761367)) (lf 3162383))) (node (node (node (lf 565253) (lf 3162443) (lf 565253) (lf 565253)) (node (lf 8265006124671624773784) (lf 1135023663994601556) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187741) (lf 5239505895649074839560) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 114361826410556) (lf 7852564517) (lf 7852564517))) (node (node (lf 81605370723245044522893318) (lf 3342715) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 10920724715757726105608) (lf 837761894499958824) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953526449) (lf 6936669403027247153164) (lf 12953526449) (lf 12953526449)) (lf 202317522141232)) (node (node (lf 14429659287) (lf 954870333990141982) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221903) (lf 990890333708189708) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758931085) (lf 96766553096206) (lf 13758931085) (lf 13758931085)) (lf 2072701)) (node (node (lf 103914386186381) (lf 125357412614216) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515687) (lf 990890335318802468) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 96767761055776) (lf 1794139) (lf 1794139)) (lf 3195163))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 29140078370853) (lf 864774696171208728) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971869) (lf 6051225685288554807304) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911047) (lf 120959567364166) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697059465) (lf 107213659177000) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416524425) (lf 1135001672419442732) (lf 12416524425) (lf 12416524425)) (node (lf 11953940565910645915652) (lf 90169349013516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2056403)) (node (node (lf 10805780631) (lf 878300894926897196) (lf 10805780631) (lf 10805780631)) (node (lf 35737416605737) (lf 9530433550) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 8781587005880947834894) (lf 6510223433) (lf 6510223433)) (lf 1720444884563640382)) (node (node (lf 34636696870927) (lf 138551552344184) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543129) (lf 11811577904) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 114359947362336) (lf 68725987057749) (lf 68725987057749)) (lf 3260709))) (node (node (node (lf 9740205152083657170950) (lf 3457381) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125906229469349) (lf 7084333436405832597532) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 7305649318299359805448) (lf 8523341855) (lf 8523341855)) (lf 16040943843)) (node (node (lf 7674638247921714299016) (lf 878288798956634136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094042157) (lf 1135012667535720512) (lf 4094042157) (lf 4094042157)) (node (lf 1035941177349128326) (lf 8781532961585907662860) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7852433461)) (node (node (lf 120409073885339) (lf 1026927929101942830) (lf 120409073885339) (lf 120409073885339)) (node (lf 864788446912544936) (lf 1071955127940530202) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8043744303020015894674) (lf 7231916395095520575514) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227907)) (node (node (lf 1318945) (lf 1144000076923781148) (lf 1318945) (lf 1318945)) (node (lf 12819341499) (lf 891820490371940420) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811278492) (lf 7674737337554715590692) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 53328528793625) (lf 810742500590780460) (lf 53328528793625) (lf 53328528793625)) (node (lf 16845889723) (lf 13154803780) (lf 16845889723) (lf 16845889723)) (node (lf 193520556802128) (lf 114360215797796) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 92919001391241) (lf 3506535) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113757855906) (lf 9297942725255005323292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325103) (lf 7231916385199915925512) (lf 12819325103) (lf 12819325103)) (lf 876645)) (node (node (lf 188435) (lf 107212584845336) (lf 188435) (lf 188435)) (node (lf 4094009357) (lf 1112473779482869768) (lf 4094009357) (lf 4094009357)) (node (lf 44535120453641) (lf 8117504218126684389388) (lf 44535120453641) (lf 44535120453641)) (lf 16443547829)) (node (node (lf 981886983952629915) (lf 107214463893556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 434227) (lf 792721498770374688) (lf 434227) (lf 434227)) (node (lf 6241820741) (lf 7231970438291049119770) (lf 6241820741) (lf 6241820741)) (lf 3178761))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 123705863954577) (lf 1008908580776837178) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311925) (lf 13960110160) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181492323) (lf 114361021104176) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503581351) (lf 9372080982320913285148) (lf 15503581351) (lf 15503581351)) (node (lf 12953575613) (lf 114358336749576) (lf 12953575613) (lf 12953575613)) (lf 140203773452463)) (node (node (lf 10182981059645553180690) (lf 963877533110681628) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 61026049777679) (lf 9127780360) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695939) (lf 6493992582353198022670) (lf 1695939) (lf 1695939)) (lf 8523833435)) (node (node (lf 6241394717) (lf 107215269199936) (lf 6241394717) (lf 6241394717)) (node (lf 1098981675520925874) (lf 806241101328810020) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 118211661586583) (lf 6493992592248802672672) (lf 118211661586583) (lf 118211661586583)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3342667) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 125353990226020) (lf 2617548835) (lf 2617548835)) (node (lf 103916399599773) (lf 76974940848136) (lf 103916399599773) (lf 103916399599773)) (node (lf 125909316706469) (lf 8117459212916736180292) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 783713206245908614) (lf 3539325) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11342766245) (lf 783720897994670124) (lf 11342766245) (lf 11342766245)) (node (lf 581699) (lf 6051252709085342334988) (lf 581699) (lf 581699)) (lf 811091)) (node (node (lf 14429642887) (lf 878297596123529256) (lf 14429642887) (lf 14429642887)) (node (lf 16040452239) (lf 1112477078420455438) (lf 16040452239) (lf 16040452239)) (node (lf 5436465167) (lf 8781496933888400261134) (lf 5436465167) (lf 5436465167)) (lf 14020088513050675216444)) (node (node (lf 121508719763613) (lf 1008922877850550356) (lf 121508719763613) (lf 121508719763613)) (node (lf 1466519) (lf 1071955128611618852) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 8781496943784004911136) (lf 14832853203) (lf 14832853203)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 756690504137375772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 6051252706886319079432) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504023721) (lf 130855843250256) (lf 15504023721) (lf 15504023721))) (node (node (lf 97316510998665) (lf 107215269789760) (lf 97316510998665) (lf 97316510998665)) (node (lf 15772115117) (lf 864786790799114286) (lf 15772115117) (lf 15772115117)) (node (lf 1026937276495052932) (lf 8117360102938608271372) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9224480056518695862450)) (node (node (lf 12416393353) (lf 954870334929666092) (lf 12416393353) (lf 12416393353)) (node (lf 97318524526761) (lf 846775146571595802) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791199888) (lf 6936696432321592819738) (lf 114912791199888) (lf 114912791199888)) (lf 1148555360443678910)) (node (node (lf 105014166282395) (lf 711654512695427100) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 1071955129416925232) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 6936768495413189017636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3506473)))) (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 1008900884195442732) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026805) (lf 936857579513495603) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305041) (lf 130852890460196) (lf 15101305041) (lf 15101305041))) (node (node (lf 756688309476966532) (lf 3244397) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412526040113757855876) (lf 9297969746852769595420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325167) (lf 8781442887394336833544) (lf 17114325167) (lf 17114325167)) (lf 827437)) (node (node (lf 10403111059) (lf 107212585238552) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 806241099449761800) (lf 12684992677) (lf 12684992677)) (node (lf 1477224663142137864) (lf 8781641047976964751372) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 974951)) (node (node (lf 2214830107) (lf 1035935128759353396) (lf 2214830107) (lf 2214830107)) (node (lf 1482931) (lf 846764698862321696) (lf 1482931) (lf 1482931)) (node (lf 14295916741) (lf 8117450182627737239578) (lf 14295916741) (lf 14295916741)) (lf 3326217))) (node (node (node (lf 73733) (lf 3342663) (lf 73733) (lf 73733)) (node (lf 123705863938193) (lf 1008911879311720512) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570810909) (lf 1112519963803762768) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 7305793462074738245692) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828892453732493) (lf 3424633) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 22542605918217) (lf 864777994706092062) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171377) (lf 130851011411976) (lf 106115557171377) (lf 106115557171377)) (lf 1144045712696787118)) (node (node (lf 2080579607) (lf 107212853674012) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 1112477078286237708) (lf 12819243183) (lf 12819243183)) (node (lf 1925315) (lf 7674584203072756809742) (lf 1925315) (lf 1925315)) (lf 17114833147)) (node (node (lf 4093878285) (lf 1026927930309902400) (lf 4093878285) (lf 4093878285)) (node (lf 466983) (lf 1112496871106445348) (lf 466983) (lf 466983)) (node (lf 15101255833) (lf 8117306070738196004896) (lf 15101255833) (lf 15101255833)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3342673) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 7822122132363240767512) (lf 1351843) (lf 1351843)) (node (lf 106115557138589) (lf 6936615357632695353352) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705543946405) (lf 114362363281476) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927837191354310790) (lf 3473791) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318121808009) (lf 8412526040109193527340) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630403) (lf 7674566187574735667212) (lf 1630403) (lf 1630403)) (lf 2007267)) (node (node (lf 18143619768329) (lf 107213658587176) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 882803942785318926) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 8781532962685419290638) (lf 14027448519) (lf 14027448519)) (lf 16980549853)) (node (node (lf 990895282853224602) (lf 1144030866671910996) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1368215) (lf 936845484885434416) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 107762877497376) (lf 16846119067) (lf 16846119067)) (lf 3277089))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063587) (lf 774704902646890524) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592287) (lf 7674566185375712411656) (lf 4362592287) (lf 4362592287)) (lf 15436906664)) (node (node (lf 114910844559501) (lf 123158389719136) (lf 114910844559501) (lf 114910844559501)) (node (lf 128655344107682) (lf 864793387868880954) (lf 128655344107682) (lf 128655344107682)) (node (lf 98531217821735768226848834) (lf 8117414146134136815628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8121131093)) (node (node (lf 50029859659795) (lf 1135014320024813612) (lf 50029859659795) (lf 50029859659795)) (node (lf 97318524493969) (lf 1112497969947000858) (lf 97318524493969) (lf 97318524493969)) (node (lf 5839167571) (lf 87971265249306) (lf 5839167571) (lf 5839167571)) (lf 16980385985)) (node (node (lf 105014032031887) (lf 837755302262030364) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526425) (lf 1112497972228702268) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 8117360116132747804708) (lf 139103322218709) (lf 139103322218709)) (lf 3522863)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820312) (lf 837765197866680366) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 33539064504365) (lf 990900781685899334) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890896033) (lf 7674728336952530599984) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 122891) (lf 3309935) (lf 122891) (lf 122891)) (node (lf 6912532515) (lf 864776895194464284) (lf 6912532515) (lf 6912532515)) (node (lf 35738221944865) (lf 7674728314962298044424) (lf 35738221944865) (lf 35738221944865)) (lf 1957999)) (node (node (lf 5704458259) (lf 878294296783290396) (lf 5704458259) (lf 5704458259)) (node (lf 97318390243469) (lf 1112496869227397128) (lf 97318390243469) (lf 97318390243469)) (node (lf 745539) (lf 6051252710184853962766) (lf 745539) (lf 745539)) (lf 2023639)) (node (node (lf 1946378253) (lf 1144021519816441908) (lf 1946378253) (lf 1946378253)) (node (lf 1482805) (lf 990890335050367008) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 108861986488346) (lf 16443416773) (lf 16443416773)) (lf 3260685))) (node (node (node (lf 2483134469) (lf 3457353) (lf 2483134469) (lf 2483134469)) (node (lf 123708011454617) (lf 138548129792072) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714830349899516968988) (lf 15973376110) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6778806341) (lf 8117459208518689669180) (lf 6778806341) (lf 6778806341))) (node (node (lf 9961593097067773902854) (lf 3539321) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 31339370061833) (lf 774711502937882664) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559217) (lf 8781289767206029213708) (lf 12953559217) (lf 12953559217)) (lf 909361)) (node (node (lf 10268893331) (lf 878304192522305566) (lf 10268893331) (lf 10268893331)) (node (lf 131403519221927) (lf 1112497969007476748) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832771277) (lf 7231916388498450808846) (lf 14832771277) (lf 14832771277)) (lf 17114816699)) (node (node (lf 88521223397517) (lf 116561319460936) (lf 88521223397517) (lf 88521223397517)) (node (lf 93696104730989123072213014) (lf 936847139790258212) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14363033752) (lf 7305703374689027883040) (lf 14363033752) (lf 14363033752)) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 1351717) (lf 711652308840333336) (lf 1351717) (lf 1351717)) (node (lf 139101174472861) (lf 78074452492296) (lf 139101174472861) (lf 139101174472861)) (node (lf 13208400238163494748198) (lf 130855037943876) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 114908697059469) (lf 85771571191836) (lf 114908697059469) (lf 114908697059469)) (node (lf 11342749833) (lf 864785691287486508) (lf 11342749833) (lf 11342749833)) (node (lf 55531042054213) (lf 6493992581253686394892) (lf 55531042054213) (lf 55531042054213)) (lf 2023651)) (node (node (lf 31338296188937) (lf 1135014319756378152) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416622121) (lf 1112503466699915278) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893165199) (lf 8781541969884674048014) (lf 13893165199) (lf 13893165199)) (lf 1139548161054572732)) (node (node (lf 18144022421519) (lf 125357412778084) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639465) (lf 990888681219186736) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057755) (lf 108862389141536) (lf 68725987057755) (lf 68725987057755)) (lf 3522851))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 99517413531813) (lf 774704905868115996) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 6493992579054663139336) (lf 8523341883) (lf 8523341883)) (lf 909419)) (node (node (lf 114910844690577) (lf 138551552508028) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941055082509) (lf 1026926274868215872) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 7674728317161321299980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8389566517)) (node (node (lf 85232590957988797898440714) (lf 878307492130979886) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751766673) (lf 990890334647713818) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 7305649328194964455450) (lf 14430150867) (lf 14430150867)) (lf 16913268928)) (node (node (lf 855771900802187406) (lf 1026906486611935260) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11585104751533025091634) (lf 12617441340) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811344076) (lf 103365099356196) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 88521357598865) (lf 1026919680751468596) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860077) (lf 1071965574978715718) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843361) (lf 7674737344151785357360) (lf 1843361) (lf 1843361))) (node (node (lf 1206988890263601156) (lf 3506545) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15503532199) (lf 1026906485001322524) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779502624) (lf 7674737322161552801800) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 8523735087)) (node (node (lf 5704687641) (lf 878304192388087836) (lf 5704687641) (lf 5704687641)) (node (lf 1433647) (lf 1112503466297262088) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 7674566188674247294990) (lf 1695949) (lf 1695949)) (lf 2056315)) (node (node (lf 51129237069837) (lf 1026927929907249210) (lf 51129237069837) (lf 51129237069837)) (node (lf 93091568025198314593337380) (lf 1071955128343183392) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1540295949585891350) (lf 8781587012478017601562) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 1008923973939626070) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472891) (lf 6493884492663606050824) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 120958896275516) (lf 6778560549) (lf 6778560549))) (node (node (lf 87420906365063) (lf 3375485) (lf 87420906365063) (lf 87420906365063)) (node (lf 10920724719606218145800) (lf 7822257249148155150376) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953526433) (lf 7231817308207136849932) (lf 12953526433) (lf 12953526433)) (lf 1007735)) (node (node (lf 10671546515) (lf 1026927928028200990) (lf 10671546515) (lf 10671546515)) (node (lf 11745419407) (lf 12013633548) (lf 11745419407) (lf 11745419407)) (node (lf 14832738445) (lf 8781442890692871716878) (lf 14832738445) (lf 14832738445)) (lf 8389615709)) (node (node (lf 121506572230797) (lf 126456924258376) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515671) (lf 1112510065246175268) (lf 1515671) (lf 1515671)) (node (lf 6241869907) (lf 8781442900588476366880) (lf 6241869907) (lf 6241869907)) (lf 3244315))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (node (lf 55528894308389) (lf 1008889885857742872) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905906333) (lf 6493947543058389352456) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911015) (lf 8781641079862801956934) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773263) (lf 107213927612460) (lf 97317584773263) (lf 97317584773263)) (node (lf 6789194545579406164104) (lf 8265096202707324796972) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377182341) (lf 8781388846397831544844) (lf 125908377182341) (lf 125908377182341)) (lf 2056371)) (node (node (lf 10268893321) (lf 878304193461829676) (lf 10268893321) (lf 10268893321)) (node (lf 3288703017) (lf 16577052686) (lf 3288703017) (lf 3288703017)) (node (lf 1513262256791076936) (lf 120955809267726) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17114816751)) (node (node (lf 10551816850933027127318) (lf 139651063988344) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8120705081) (lf 12013928496) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 8781587015776552484896) (lf 53332555767837) (lf 53332555767837)) (lf 3309861))) (node (node (node (lf 9740205152083657170948) (lf 3359079) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 125905424130181) (lf 783712101901647900) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575611) (lf 7674584199774221926408) (lf 12953575611) (lf 12953575611)) (lf 16846282987)) (node (node (lf 7674638256168252850316) (lf 878296495538143256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288702989) (lf 806221308240166920) (lf 3288702989) (lf 3288702989)) (node (lf 1035945575395639430) (lf 7674737324360576057356) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16980549861)) (node (node (lf 102815008776339) (lf 107214061633582) (lf 102815008776339) (lf 102815008776339)) (node (lf 797232803100295312) (lf 738678303241830432) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 7674638252865355120666) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 18144022470681) (lf 756691608480841758) (lf 18144022470681) (lf 18144022470681)) (node (lf 105016045559963) (lf 1112497972765573188) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298154428528259072156) (lf 8117459195324550135844) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p34728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102a65cccb90352064c0d68cc2a02b0d1c13f4cb9a02a06d40d08cb8a02b33440ce8d6ca02725144b1835712b540461c8840aa01f0d1c34082eaa01b133429a84e2a0171f3c10950098d0a1b9a803c2e70a6540161888ecea0070c44800c24f05dd220e45888829fff1a041764ffd835e06cc6834ffb8a92399a7fcc5770dcd3fde18e83471feb1a047b348a391461b227f9c01f05113f461a386811fa13fc67de8e069fdf18d43394fed8c6a3fae15686728f571e2403fc8bb0f5501f603f800100f93fa629a85629fcf0f2c2614fe58f2e1f3c10c4835916220d23d6c8a90f593f8e45788728f771eec45c881c90b322c442c4fe1849e0a2a7efc6850d061b9a7eec1510a2a084c3dd88b90f953f6e02e80d101953f661a38f969faf017402080d101191f4640887d09fab14cc7e9c67f0cfa1b9a7e8c2f1003e033a7e7c4ad0eed3f361fa82f09f97133402284e49f9339647e3c5451cc13f1608481229f8709541784fc18d9e1b6c3ab4fbf8c4215aa7dec0471f3d3eee26986e69f731a047dbc3111dd13ed612782e89f67054403b4fb1849e0a127d5c1b71f5602aa7d7c3ef09853eb625682409f57148c0c24fa98a6e185c2b44fa7802e06227d2c53105e13b661888ed89f47011c7c8c24f1f213e8602e80dd0ad9203644a880c8f3720443cd4f338b2617e228ac5150a223cca7cfc31101613e763af86ae8f9f22543e74f9b8d023da61788f6905d93e6645d88669f2f1a043574f95868e03327c9c6810a653e4618882849f1f0334067805d02053e361a38f8b8d023ba27c4c05d01a203227c2c4cd0a7a01247c24f87826a21527c2c64d09c93e0e34082f09f0314fc0698f7f838a02aa7bec02d013d3dee292833f04a60baa7bcc24f00513dde292851f1eeb19743564f7381be3dc619e80ca9edf0e5c1454f6d805a01ea7b5c401030d3ca60c88f4f02123ca23e0c8950f813da6127831c9ecf093c1784f65808a023a7b1c74b0ea21b9a7b0c06309f93d7e292851f0cba1aa27aec30f1eb7093c14444ad895a12fc1e94f598a423d5e1ca839300513d5632e84fc9ea70d1c06547f390e21fca7a8c84f10de157c28885e69e4b00e47924f4f812a00d40d1809c9e9b07a40f583d284f30a5413c489190e222427a5c53d01613d2602584e69e8f01142734f458e421c3434f87589e870e3c1f583a68f3b01e43ce88b90f0d211e423851c9e83207c4254f3f80723cf604f855f1e771e6c408884e9e1f027c3ca807b0f1722a43c548c99e1e2322446c8bb11190fe61c4816d07f13ce61c483f89e6f204c79ac8cb11913cce08481749e633c8c04f4f2f8f3e207e45d881e9e5b023c07e4f2b8b26138a794c1751e4f3a443c84f25813a1364791c79b1022209a790c82d11521e8278fc70f04f1201646588049e3b058c0454f1b8b1a1b9a0fbc70b07b207da78cc48f0d59215638586ef0ade1c6c78788549e2f0ae4750c3b71d421f82768c1df076e3b443e34f1585263c1a429c8c310a53c4e0cd8d689e230e3c22883e70e060e9a787c8cb11553c1e1f1870b1e0d3c3678282be8fcb22743f24f0b902e22be45888ae9e1305643c0c78111690eae1c783aa9e0f0afc38d8f058fca22744594f03871e0f9c1d34f0187c61c2c1c386f104ba07de38d839f0fee22b20f9c1f3079607da77fc19b19713bf63c9881991761f323c1c7831031228622e85f68f6f1edc0ac488590b6227444247858f0a228436447f791861fda3fdc7850ff60eda77dc8170fc722c43f1487f919621fa3dbc7b71162205a44dc89d11353be639786e69def1c1c1d44ef582c6023a3dcc50316311e063c087b89de70e4438987370dcd0e961c783a487530e3c1d4447388e63bc639283f787120fda777c87f11961f82776c7e11dd7232c42a4ee9849e0baa773c24d05551ebe44a87ae9dcb172c0c243a3871e0e8a55dc3df07b22aea771c7010ead3b8623684a11dbf0edc75088129dbb071476dc04901553b660238e8a9daf12f425583d29dab15146ad4ed3911e208645488208b431c442d04e7f809239fa768c8b10ffd13f626784fc9d9f012429e80ac9d9b0c5c0564ecb872a04fc74147f18f2622ec3f84ec987e23a0a763c3330d591dfe04f87950efe208426d4ec58f2e3b0e44a886a9d83131431f84da9d7f131431f803f09b53af601f84c509b609a475dc8250fbf21c43ef4eb987fe079c0c14eb7864a3ab275ac5530acd3a2601b8e89013d3ace3a28694813f025404f4eb181de3aaa757c03f0566141402a807a9d5b025c05c4eab861a3a2a754c33101953a9e00f80191d4b0b6c0464ea38b3e1b2442b88c3114520a645c88289d43232c3fd4e9f859e023274ec15104293a6e02d80b89d330b5c0464e978aa2159a74ac7911d2722e43ce415b82b60f4a748c8b90f753a3e3de88bb0f3d3a3644888710f313a2e29c80ac9d13099c743c7950fb722a43ed456d8aa6032a2b5c56b0a3e15b243ac87710e93a16235838908220fda2b7c56f0b3d3a0e38a829f07a53a062458737081509fe2ac80ce84e309c413f80289cff14f42724e7d88de08242504e7b8e261a9c73cc2a70cc939de34e8299065539d62d4813d0b7539ce052822903a139c61ba80a5063939be1ea838704c2108c1cf4e6d85b20b241e94e6b87aa103c24d42798c4a1952136c26d04f200a238cc70b0e31) (ReplayFast.packedGroup 6 0x43a6084819b02e91ce639c840aa1cf0f4c872c13f028600a2871ce93016d43863e087a3016d437e32e8668a1bb1cf434a50db8e0a166a86cc0eb061a434c00c80a89e2f18dc78b50d78f76426286ac6e10ca1434e186903aa1a3197427c50cf903a170c3fe50cd848a3e0a865c4e509c643262c787050c861b9a863c14d00ed431601d90c4817b3a3c05e50c584d604a431a857f09d1430e0318028a183045401450bf8b5a13ea85ec2eb05da09141fa877d0f7e05da85dd0031dd20c7c1fa8ead1d1e05da7e6c2451f9942e683d84daa16f04240ba50b582c60242859c0eb215d42c63d988929db714f476d50af861a3b3a856c04f1d6d42ae19983829fa309447e850a98b3a429e30f85b8a14b16742d950a3908a2202850c0f105b60e0a403c8071029427e18f907ca13b146c2f4509b80320baa323c6470c9e1b9a84cc58709b9425e0aa8076847f130411f50958ca613da849c0630119423e74885c3211e05d2848c1b10141423e00887fca11b170c845c10902ed4226016809ca10f0fac1e94fc79f9e1d247e3505d8d023dd62aa8f74a02f0cc41c14fdd809e02da7ecc2ff1ef93f4632286590c653f2606f833d0ab203327e3c7670ee93e760278eac9ef314ac1754f558aae01a47a94f498aae01a406742ab8cbe0aaa794c035013d3c9616b808e9e2f092c1db4ed5864a3a6a73ac007016d39ae03488109197155c03480c89187013c3c88e931d59230603184cf1ef122f64218746917715647e848b98662033a458c02d1e2d22a604a8f24914f026479448a5831e3f72451c54d1da91dfe01c877e913b1c5c73a41f78de207da43ec309210d21ee262905c90ef156480b48718c36158a38ec67f1f3909e638782788caf1c3c32b46558e1e195226cc4c509b1137626284dc89b7131426d459f8e22167a2b7c7110add1c2e385871c8e371c2c38d475b8e1a1d6a3aec70d0eb91d66386875889ef131c27b43fb87120fea0b9c09902e505de04c817689df131c27744f5898e13d2279c4c709e505d604c81748177025c05d439f870e0e7a05ec097017902de04b80b689e3131c278486388d639aa04ec0950139028604a80a081470254051481b90363f22430c5591fb1206e2a18fc6902315547aa47d390361f4a404c81b10111fbe40d87ee8fd3206c3f447c990361f223ebc8b10fad1f1640887c48f6720443d947a790221e9a400c8bb1001004e45d80128fb322ec3ec485d90ee217241cc8771071092e44e824a90a3227443e4837913a20da422c8c311451dee461877a9087230c46048079186201a41fc8cb107d1fae46587ea901f21c4407477d91521df2416c8a910591ff645c87fc8ef322e43bc472d917a1cb2364c8a70d91210645286c88c5721ec31545c590c6171241fc8610b8915d642885748a3b210c28e483d90821472400c83f0a391ffe422851c8ffb20f428e43b790020eda3ebc7ff076d1f563fe83b684971f5412547d38fae092a3bdc7d30495004e3bd80128efb1df400947798ef2004a74dc54b012e3a6a7a3c4cd1e8d3d1623d8f449cf313347a44abb87c62aea280c4cf0a0113e626784f88ecf1c4c3b3457d89a215f2271c4cd09c504561ca8114874f0e3c1d34e6f8e2a39e2332c7150cc91bee37d8e6e89ff133c27f44fb899e13ea319c4d30c65138626684e089d3133427444e7899a139a272c4cd09c916a638b85a8a0df133483750338ab240ca73fc4cd1cfd421e06f833103ca03342958ee8a10b16f4841c57f0bf1420606f907f80d2155c75442e580460b940c4507d86123ba283dc81f0f1141e61848288a0ef196c3735075850a1c1c781507385a20a22838c5cb20d941be025853b0b32193c274506d8c263cca835c5550a65171e2e485c69ef3010c7bc506985b60222799c53b1e65419e28f85290bf1225e4388896a0cb0c2414350638c861924373506186120cc412782e91dd214ac342840b0199417e12c81229ee315647b8505181d614fc828503f81e240fa05cc05b012e131c3c4879f105601e403d80b7017213c4098847905263c5a82ec039060a18fc3bf505b8e660bba82cc0970f121e7c03c80b70296074c11d504f80be413a82bc4a920ab0cec1c1505381d614fc0e29051861a02ba824c0e52091413e03083d29eff03ac29f8f7e9e2f3db403c83e11e2d3b7629d80eb1db941361db87ff11621fb4195504b8e7a16f42fb4eef9dde0ae2824c53f038a411e02080aa8f1f20443c750458a763b72821c59d029616d2820c1bb1dc940fe0b1809385b602460488015012540f6266853b0b26012c271503b8d020ccc17550398e8a17a281bc0551ed940d635d8e3c851f0b541e94287851e0064143503380ce0d2406545d18dfe1d5a2bcc5790ba13fee0f683d28b8f171c3734fc99ff63f22818c2dd07a5200e1db881b100540be0a585ba8f7b22ec3de502d86223e327e1c3ed0985219e3418fc2903320644334ec98b7619cc7648668a05719cc338862d0cc93cae266853b008a3caa814c6150bf9359e6b38cc9197a06546774d679ace06440d58d889acf370c0cf8d66a04f1e243c9c8bb0f2540960a590238afe16ea810c4cd00961392740c15100f122561c88e8090d721ac44a8822a03f0074064501da03a34340d08cc4a03b06740da8da0a03703847df501986860f4a80bc76306961aba205c3910912)) (q (ReplayFast.packedGroup 6 0x19743385257828200a292ac7c10f2e028a929c5310a521c5438986b2a4a31c241d44de7860e0c146f3524f8b8e1d3c2ca85faa49b1d3c38285faa49712342448f82857f11b41ab8293057d49262ca85c6a48f0d5c1498ee0a48b00f426c524394ea1a3453c51958de2465244cc8af1131490640288bea47f00e479884d8a47b1c5438986a8a477013c03d52398a62148c058801905dd48de03584fc8eff13143bf523585be09ec1775233a09e023a918c5510ac548be34487fca1c7013c8718790a45b0104072808aa457485428192299096207c52047eb86561fac3f0460180b613ca2fdc5fb0a4618028c4c18f2311489e29c85668287050c09c808aa44b00e48e652238116023414d9176a443154c2b2521f83920c64057521d866212d41c044f180b613c2874c5c321d121ae43585eaa4371f14437521989b221ac2f35217805a013c7ce80b71eda01e423c812f06a20a4c45852158a0646f23d2c7990f4a027c00080b6a427149429184010312008c1775211806a06c404e520f80aa13c2906c0390139462e0a8818f021204943d48e931d22462a173c015003a172c0df853303120b9c05842bf87b60afa905c401031148262ac8fdaa40f1bb438c4f0780ea3c1a150c0291eae0a841e942bf857e3bee77d84a0843f087c06181f8a40b11ec3ac434b869607ac066520380c62042900c5030abd47fe266853b0a6547f626285090efd47ee340907ca02311fc80851f98dea178c3a351f780d2155c06551f58e421d623c0c7810e351276237849ca3e714d47e551f188ba3d0a8f7c179081547b61ef871b23d73c2c24e51e981de02ba8afc0eb015d3b063ca879310423b048af84daa0e7012c127864d20e5479e01b9061860a027a43ec87d20c14796184824f0a62172c2e48ee905de0cbc80851e3862e02c28f0c4910ecd428e8518654a3bf1cf42fb4ecd808e3b328eec88310b2476e32a86c70b3d457e02a8789105601e403d84f307c2457a2c2c0550b091fe63f287f8a3b306ec8ebc5cb0bf147560328ed6a3a71c6c785849a9d0300bc74051d1a39e3cec8de51cf805a47360d5809ca37746ec2af51cb82ca05741e951c9a1c61e1a2f2c51d1d8617928e3c245002547163be8794a3871304121484f89820e123d3c7a7109d47064248e931fb946fe0ea80b6a37b18142af51bb8f1e213a8dcc055228700b48a151b7905a21328dac5c310013f562678fd4a3673a4c8cf51b1803a023a7b7c6351edd46be019854b0a0a3f74797cf2f09b546663839198a2571a0489551ad801201ea757c50500663aba8d5c73320213aee75d8266a34b03548d251a9855a0dfa8d2c30d2349469e3c7807aa34b0cc405680cb0a4a468e00f82ea9d5f3abc31f90b88fff22443ff51a1807e18fc26e519f80b6152c05b519d8b4a13ea2c2c5c10b7e00cc28284f100f204c42c2519b807e18fc34a85db09b9161626c84db09e213cc2c286251d45466614083a49f133e242468fda9fab15547ea517f808245fa75bc54d1d6d465e29f81bf015546561ec871aa327208c41387af0f1e46468c88124a1e300f402a850521e11cc62fe85f90e021cc43735191800e01e28c7c8750d9143c6740907b148300f48784a3f946628fc2768a409dbf3b7c24d518d8f4e21ba8c5c04f0a294626017804f1d021e243c387bd1d2614528c3c1d51fb94616326828aa3070c340584119823209a28c0c0490a7a45fe073830d015945f6024853d22f7164c271517980ee0e5c1568284a2df01748b75031859640c28bbc16702be0f4a8bac7b310dd45ce26b89aea03305e4178433f867e40628b8c04300ba036c74f516f81b63aa28b6c7890f2642228b5c275005145a63268e78a2cf0eec0fa51658d2a1cf48b1c6110bed417e82f8778a287068c8a144f58b3e13d27c7c34b1f1d4586032806707a53fee0f78ffaa287450c04e515f852a3bbc13c515b8116456c047515d9006217c2cf856f0b7e179a870c5c303aa43840ba515b85b603fa8acc01f0515455e3fd87e1057d455610a91538f9e1e8a8a8c06d07a514560ea8515016d453e0848124a28b45143cf514d80b6152c0ea8191229702dc74a809ca0f3093c83c5149809e01e28a3d135013945163c98f4ea2871e543c58e80a283010407280aa8cdb1974336513f9e46426289ec7af0f2d44ee17b809e8c6709543195133a2663a6a044c043011144e619682eaa26f036402e8f538ab23d4a7b9c5591ee544d679184daa2671e7c3c9809ea2631c1c1d5512f89e60c7c896c6530d594476282911ca2570d1c17851298b9e10240c451279cda19c2892c0230511448e16886729e4313cc7908e9aa2433df48138f6ca233131488c511f8b9a1b9a7e4c0df1f920cf481981eb03d23d3473684bb070544762639118a22f445c04e511b85ee3abc8138f7ca23306c42c388a8a22f1e543c58078a22b161c09251138d5a194c888c4f70b3a16e2887ce951d3543b602290eca21b1e7c3c980a0a217187c3bb51098c3e441e3bb87750e5e1d9a882c48b0e6e1d9a881c0c900ca0f4a856c54d2159440683d84d8a1ff0fa41d350fd8b1e165c37341618b8605da0adc16102b543ee41390f98f360272243c487202143de41590f58f260272879c14b0afe0492878c58709b1435e86b90e8a1df011c18b80a881130b5c04450ed80c6022a875c61f0b75) (q (ReplayFast.packedGroup 6 0x7de1c381f6a65f14d49b24fab81a63eaa971c0eb25c518062a58600a57f0c3c95f525b8d06496a92fc61924bd487e29f921ea0e70c2483951e98a7247a21a5c559069542360cd908ca64714fc99152a3889e4cba928c049254513a629e84e88c671a0c31951f187d649427e8c70323e119f633e8fd0a74b1de43c3807a9d3f018c74f4f419e82136a9d1c1e71ed54e862a792b6869b12041a6539781e64e5a9cfc2d701214e7607a8ea6a72b0c149ca539b81ea3a9274fc0431d3d4e6619992cca38b0e341c58039238a483278ccf190d514d1e0219346a72f153c7d4513f807244fc908539587160e1c01b8268a1074b0c841920c9153131445453938b0e46829c8c38d070e161c0944f4b80923d2a9c7c38d070e4e360a88122a7170e241c381b50e8a10d29c4c38b070e00dc131538780aa499a914d22923794e162a185072575488629b9220a707172c0e085fe9d7306e475c538186160ff419782e8a6ff0ff41764e9f81ea3a7a95ec53725794df60e889e8a6f73c8c8485379a2ee023a78ec05d01b23c729bbc0451d494dd634387fca6e7153c27d5371804e0baa9b7c5031d7d4a9e07492a6a6db010418680e701514dae0c2852901914da60279058a6cf1e1445f87469f7713447dd5007a00e06228c8c0d51ee13d4630285090066161c0a887b3834e3d443c787b32321453e0c7914ea6cb153c2b3530ba6163a6a9b1c0770012099a8d4c31f23513b1e3408ec6a6c319348d2535f8c6a13829aec5cb037641b29adc0ed24e5475e02284e2a2f714ec8bd51c18a8e47048de47398a7e475a0c0c1810e713aee75d84da89e3141427853598a8e46f28d3d1a7104d1ac602e80db1ee11aae358852b0d5547ee19991fa9acf1c943a34cb99972359a9abc7091e854d5614c869d1e3d4d4e1f1871aa6a30f8c385533788ee4cda3dbc12f07ba1edc24e4ef1900a3bc29a7c3db0de31bc48e9534d8dd61c6a9a5c29305714d2638183a4a68f0b3c14453458e4a3ce23adc7210eb54d0e2a390e3a1c642229a0c8131e6a1d6299fc7f7073d4cf642188aca0c300e48308f2323413a1e7438268a3db1bac8f6533b8ea617f28b6c02d009e45b403d533987d21c1c13e83a8a66f1ca43ad533585ae03e277dc3db1df60ae2897c54b225d4cce4068796a6630c7c1c1532f8e123c0a996c78b00ed20f6410883c91df23bc0144fab83ca06dc7d580ab003a147c0645223891a488a0a1c08d028640c2745c0e91d154cae1f883d2a65306ac0505209868e4822993c04307420b4c142532586264952991c1c922a54c860df80b0a63f15dc2d4531d873a287289dc03722754c6e1798f8ca6330b1c3308ee6a62f172c90552978eaa1b9a7b5c5cb03823daa910c60f24410436086812f02e901460289296a62b01a4014531387420b54142531181c24882987c2b3261b00c47d9530b863e3ee2452c19903aa125c0a888a4a61303b4981c313015d454e0239302914b229410991531fb94c1e18980b0a60b14e407680aa9db3035c76c5303863602c2980c05525ff141c7404e9d834e3a7297ec3f105bd4bee3a486e6a5f30f3c16f52f787d60e8a359c6810d654bd620282e8a5e70c344f452f18a5e00a27bcc30d1ef1015e02b81d7016d47268e480789fe700547f952ef808641e2755c0f500823aaa7b0c54f1ec14bb617492eb80460622974c14b0c060902973c39d14453a2e0208e8aa5cb062c01182e8a5c7070c18c80a8a5c314fc0df904683c7043c0f18184a5bf0fa41d150bb862242ea96ec31325b7070c05452d9861e3ba2762cec501414b5e16780f107094b561c4847510051d7623e875ca5a7189432b52d18ab20cf435652cf83b23f72966c40105d9469629a9020a25f016c7498829225e3ab27bcc0d506624694056801500323de406551a58662147c292909b23494b2e29c80ef1d994b262e1819502e94b1e0d480a2a58b01740688f899fb63e2491152c380721362960c59324ed4afe127840105dd4af62a7860f0ac94aee02a84f2a5730bfc04f5083831a420a95bc53710e14ad630d856aa5671b3c2cd52b18c3616ea87cc5e921f221ba957c0f70ad54ab637086cf255a14d42cd52ad8dc21b3c31684e50b354aae089857c895f12bc1668384a55304d42b752a78a72411a952d24b03f145460359150a54714f427151d7837e475a950c08707e205a294fc54f0b514a3e188928e89d30124274529d809e151c8ddd1bb00f14a6e44e85b2a53301542828078a52f014c3fd529585a20a1a949c2b925233c1438d528f849e0a32946cfe106394a2e1b882eaa0d7133c835528980d2155c27d50d18aaa4342943c3790ce54a161b782e8a50714242af5281873a27b28acc01522b149fe0ea8172a4fb152c278527b8a8e157a93cc311015949de29d84e0a4eb27c44f984d713ed49ce29f81c5015d49c6377871aa4ab14fc0e480b09417283c2ae8a0a95b3191c02584e895ab013c8e4807a82ef042401a925502ed2b2e3a7877695932b2456c8ad1081e2b52564cac915a6106c5654ac9882a109c564526f912a1aba936d0b900f149ae01990b924cd49a625c87768fdf1fbc44452678a1200cc03c52658072027a931c5471d591e76027879d1d5949861a0834507a5497e0e3925d8ea617ea92dc6430cb218ca3c0c78102b1310e027805b1885451e01c9146a4b3) (ReplayFast.packedGroup 6 0x1efc40787ad086e04a439e857f0bf5506e00a8f52a833010478e5415a062056c04848bb83ca100445d54139fa63c62947c55709f93f1644a8f9a88cf119c170846494b34d5c1d387030bf5099e3a987768113036402e8163011105fe1338a59282605fca0a41e1860600cc0a8839d034a078475e4ed3832605441ce8fc482ff05fc71347c99da61a520bfcddd194e3aeca0c8e070f9238f40238497006605440d2817f0f121e3403f881f0f9e136426d82190afe18d430187391b3a0424947812282ff309c6158e81009a01540bf8e58a8333aec70393230f93464c73141e1801e048a086ca4110463b0c3d7881d1d22161c0cd81090b861eec84681250bce043423a81e10c161f2443c528f872e4a3aa0bc6770a921ff28d6c6770a92200275dc0331d7e18fc17c82b3104e3aec3c791aca32700cc0a88a410b0e069c8c954159a12504e52c93dd0d763f6c35d93e31cd636f48168df11c463bbe31f805502a249aa13cc0331096207c26d884d0f162124414805525764e1c03d8279052a055c7775411863e1aaa0bfc55702fd503e1e78168a81b01a44088e0e9f6f14947db54038e9e17daa00c3f508653d6e02383111eb5045e08b8778a7ef2114440827897df21343c58e8094b32fbc52c8bef0d762f8a359c5590e261c541a386b297df2fbc7138bef27ee482491c53f797de3422792c0431e492fbe1338bef27b94f560e987baa58b120c22984c2a16f043c01442bd9e0a0af25f7c04100ba3f5c16b86bb17de4b142ac8fdb8d6a38b25f7c4d50da61b8c7ab8ba70ca218fc4de4bd18a86388a5e6c27707d211641d14bb38f5a048a59dcf050e150b4e02e9014858b0b4c16283d2966f21742b74b1b82720f4a13fc30f1f19099e133827f166a2c6c58f850518292c6e284850316352cd62ab93d484ff099c13f8a5996762f5435b9209185d09fe38b871500ba13fc36b86cb078213542818b37179a03447eb82d70ca22ecc1d4863f05f2287c508839d06262fba133cb3504fe099c5e88b1d0a0a304473586b71859099e13f8b35280e42dc13f8b3514b2209c3c788250fbe3f6c7138e6b0d6e377c6548e0900660acc31f82f904cd3f6e2ab806902ff13f432d84fb0b4a168c0bf427fa16e2cd4020805d04fe2f447ab85270d6e3f6c1a38c2ca16f2cd46844f89831e42da59ac5090a062cd47c48ca0a7e7170ca014f89966a14247358c8d0d6e32ba59acb351f124fdc7c485031a053e262ab8b351f1239ac67493df8d6e344252cc4d527be0f1c1dc83c50da61b8c59a8b3917a22e4c9f98b1d0a0a304426780691eae011c5db865105be05a4159863f02a229629f9c6e30da60e3c26a805d01a201047eb8f571eb2411c16b8bb70ca2468431f898d0b0e0e74a008c20966b14242818b250dc61b4c26a805d27e62cd406880411fae3d5c16b8bb10ca2502e31f88f0a7e701742678f5700822cfa9efd3df27e609fca034819843220642f65409851e4492866c3f521994d8e3ef878b26c5501e72c8505194d50160078128a80706542f340bf803a14fc0df8ee5017e02aa9f3d3e70c221d243a78f1b0e714c8629f932084ff4fcc13f8f890ab23e3aa00c1c91c793e3e91c8e268557094c155427fa7e634220f7c05d0ab20d1c340827f05d607b40f7801904a640c47c7808ea7ff0b2c9fec65f0ce149760e0861124b94fc612793f0851f0b1c14753fb821e062a9f9c5030a124f7c9f98ca0a7f306fc2e585fea7e74f7c9f993f79f1215642818e230a064fd635b8e60a7e7140c9ef8d02a7e3100418782e8a7df197c7734f8f82ce45dc7fd8f8ea7bf4f7c9f750c1808e093c86053efa7d6389a9f6c8910d294fae73592398d6e399a133c26700123eca7d3c313080206f490992391f4e02c29f4c1bf0b96061a9f3c53f037e4f963089248a7bf14249ef93e38d7632320bfc069099e0c44023824f02fe00a419f82d50512192c37381150d0a4f8a0bfc069099e0c44023824f02fe00a29f1c311008e093c80182d508120a2432586e6a7c312240fa53df8aae3e249eec6bb19d105fe7a482e9091205fc0fa4f8980ba03440208f888eab49242fc87550b8d49262fe92490bf54f6e19c80cd09060e026b6c197034606c46b6516b850645aa892c01722494f662e1819f0bd14f5e0d48dc2a7ab1c5438b80690a014f4e0f281869b8706c40d78dc2a7a3371c0da8de2a79f037c19c81eb018d4f362e18c628f7729043dd90e8a79712ec16c8384a79331c49bdd37b14814f1e38a8500a78b052c156807ca7870544740800702454f062e18d9ca77f17a42f6851109ae157a9dec395072206229ddc6030eed4cce05193330861407e0dd81e5203e3b929dcc7071e85447e2e7911e890f0bbc24382eaa76f008c0c153b58b461b9a9d9c01b004e0a129d8c7070749440e7a69102a75f1c5c0a283d2a75b118c0bc8466a7571c5433553a98346451a9d3c55322dd3aee01f8ebaa48f0f6c9234515831e1452870c19521c1435e01e90d6a11f0264847534f86c64d3a3dbc2050f6d0b9e29f82e6a42b150c90a526b8a1249aa0bbc19702ed4e4601e9390a71f00bc9c7538b860e4e2a278c54b09e14b1e376871aa31700b49635099805e462a6f3c2ff1bcd21f606f887c843f123410f462b899618aa3e9c38b0fa5092e1c5824a8ef70e2c3bd4575899215d21c3c03d2131)))) (q (q (ReplayFast.packedGroup 6 0x13043bb87531c7a1ad46a3423d8c32130456590d70072135404f87990f2a22443c588210a0214242828c13009e42ac8fd87770eea427c3b182ad05920b6403b814b0b76429c2bf85f5234208f45db93aea6370cec3b186aaa157013c01c809f0f2a1e2c3c88e930f32224430c84c11596135428987750eee1cbc84f82ad00ee052c2dd85f523c208f284fc6730ce218b4328451385a21ddc339873d0c6a1a5428986751abb427c7ce4c139aa21ddc39e8c0f0d2a19dc9e28d5c981f18d431f867305a234ba280c039013e48fc28087950f1600e402780790afe186481748b1809e1e543c587911d26303c6098e5b0a9a02dc7ce85a7825e11e419388b08a031dfc31a887b0072027c3ca878b0c32130456590d7069e42ac98d869727d634bc5a48b4b185a34b42aa865d0cd60ab41b7807b0d5a1aac0268fd30ec614042d38e6c985b00e461653eba3f64c6e43d90d726360b4426093eb28330c241be53eb8c324f56260936b8eea1ddc998c72f091e1d9a855c87b0072027c3ca878b09824cc49b590ab055a3e5469693c58aaa1974763536ba3f64cc643d90d721824c6e69792fb8d6a34d2860c4c121814b7631f8694a5b71e4c939c81f210548be02787890f3e3db47ce91f7855a4cc286bc621255d430616890088ad3149c2908568a0130c241c24f1b8b2a3c6a30ac5370c2a48c27d6c06909f53eae2e581c10bf937ae249821890b7186c6f5477b966a306227ac2f110ce4022218c2d71eb90b4e1cb8430821b43743bb40c5821a389c35b810d018a399a158c61f0ee90316735810d1cb2031417f82d30a0a1dfc31b803925721e543c58f9505623abc3c886b7018a141491f803900aa01e44148095098a045c2c1814d04961dec42d88810caa13d27cac505206d045e08b807885a70b4c0868ca685a70b4c086913724710b4e169810d27d53e067fd8f4885a70b4c0868ddc97cf16a42db42d3821a2f9c169923897cf031401c92b90f2e1f3c0868be7034648e40a581d3042a084c30184931856309c3ba93ff0ec645da5f3c05d1e4a03140868e070c7e44fc731861117cd3dee5db8bbb20613d562e5818a821b1aec7ed8e6b02193bb691785e8821b043428186bb1c453a6637f86509c271c2c6c2c8c90eb12f9e2dc85bb028a4c7a5e8c5030a123282086c0c5021a1aec5f386b5191a21ec5e88df30c3e3a64183868f1c26451c3e184b91b0a1ddc0cf87531c553a6601c91fd013e48fc31a87950afe1e2c6f5c5bb278a19ca5e8c87b007202542628bd11d321a3c34584db1cd620744138deb10521ff43c79385206e4e1c907829507c204c42b982b91dda167a74cc039013e1ad47608e6b1c4537ae98d8dea97a339ac5e84d9f9f1a31da6b9c65327092f9e35d810d018a026c0818fdb1eaa21ec5f3931b18ee369c8dc8dea97cf1a5c01c8be7013d30b62a18ec097cf00e45e88c8d1d82388a5d3c68505d51f0e0f294248477472c11e41ef87ce0f4a086c6bb021a058c06c80c5013607bc3e1809105960b7446586b517ce2fa430f8f4d141608ec12084530639232e1828df08f8744dc08641ef8112043606286bb021a07bc35a868f275236fa0f7c87b0efe18d435a87bf1be5043604d887b021a1f0c17981ee8f8721ec3e1877e83df3e345d58ba703de35ca086c87b02d6232c0864bb38c6a1dfa465c87b0322451c3e1c6350f7e37c2086c10d1b4d1efe16b867286970e441c98f828687010c74c410d868e093c7c68f83061e225443040c5818a0434713417f8afe43aa086c17f26d607a40628d9d069605fc086936b2832034c06287bf194e14141a180471cb2232c0e98e631766381a1a1d4190f7e329c28280d306861f0c46581d30d6e38247328bb38c7e170c86b434381a64b740f4824f062202b47bd851f0a4214947749003090e0d0c1c886d50dba440c1df90c100d21f0e35b8e5a8f7f50640698f8124e614fc30981c50056006c02382f30626329c71e85051cb2155c46591f703a60b8c29985bd0f7e381a205c04725b50d2e0bf936b01a6506c0bf936b01a640cc1a5855903d213547c086b3068e3d4c96e80cd23ee007c0328f830722102c8e586dd0d9a16a42cd85b683d74bec2cd41e99f5a3eaa086c0c502fe4dac06981e9021a1f0c00a8fad019235fc2ac81ea8f8704340bf936b018a3eac6bf87c303d504360bf936b01a607a406281fd0166367c00a802b018e03242ac8e27185a04345d94c2d81a6184c0e2823b0d6e05940ae8c2d185e0cfa6cfc7c302fe4dac06281fd0166367c01e810c9b3f3e045d9ce650d6e38923e1c17f26d6034c0f485591f2907a60bf936b01a603140f287c31afe07a400a86b71ea6367a0f4c1e503d207ae35b8d9e83d307945b98b7503d207ac06985592066472c1a386811ea64b7430f84ad003e090c178871d23dd1f0e3e180c51f1e00540bf941d26d51f0e0bf936b018a4f547c08e628f7f04240cc839d02ea1f0c3df814b1765509695f8401284706e42988186a6d70314684521ba842486c87440c582fe4f7406286bb1fb53eb600a801701a607940db936a818b034ca0d86bb283a019400f8fab01a640cc1a58be317be472c30f8fad095a031412187751f06070c44a54218b86161c0cd85e69f5b187c7d6541f903a290296dc31b25b550760698f528f870664084823b0486074c24981750f86) (ReplayFast.packedGroup 6 0xc1c1798c6718f21ad46428681278a4e6463e914d18b92d2e62b87e7869e00e404a84c510f62d2c2a3804f1e5e327c8fe888f1efa48fc79f8f0f07c21e443cd868705260ae474988470fce02dc2ea8875040e182264fcb4b1162026c08680fb05e62d2418382f30a8e21ec086803927d60dfc25b82ad1b5245b456a8c53040649ea629c5471096212442687931d261e2c8448fdd03fe45225a5c8b10136043407d834f00722d2c35a809f185a35545a591fd0c6a1ad46a382d10cda358a5a5c2f316920bcc69484b707012d26168837e9163026c08680fb063e2d245a588b118a6327c6378c138a96016c8a28eac91630c7c1a78039182621ec68f888f1efa1e447498e9b066622c268fd4391827043468f91b91aa12d2e5a4831f0136043407d80391a8621ec7f58c1316961ad404f87911d263a6c8fd8ca29fd71ad41998c589a872d2418f809b021a03ec1a780391e5e350c35a809f185a0ccc6ab4d4390f60c7c797810d05e60c1c7f5943b096e350c8dc8d1a9fd70ccc97d4b499692329c5a4809b021a03ec01c82c9009e51047be877f0f2a18d43c58feb00f5510604d810d01f62d241649439a88250e2164c2c905a250fca20c2f3060e50ec25b8e3c9693026c08680fb169221ec5a582d1182650fe7f7877e982721ec5a582f3060e50ec25b833318252d2e19986b519092d2618f810d1e5e2d2416886710ce61ad432e8635275234925a4c87b063e3cbc5a48b4b11264beaa1cc87b009e04348a18dac9e5f00e42a38f2f1186027a086c10d2872187c7b984c10eea1ddc39780df220e44148f093cfa79e033400f852b05e1428626090a0a87b0e441c982f0833b06d40ce8d9aa8770b441c2543986620432a1bcc110a0a2c72949c3e3252550d6198837ea8670cc483e4f739ee6007c19e86b31f920e447c1543187921992848c0df10fa12d4198837a9e4742447918386a85f0c541be542d866650ae185837ca8530c2c81d542790461ebc095541da07e3212337c6510cdd506e00f801901154ed603184fe8c67191432d8632a5df0b3c97750cfa19e2902161c2c3065a0dea9bdc1af1c79472602791c8a6eb1c4c35552d783a605ca694c305060e34a2917c7890f3e485a697c66d1a5e37f259bcb37110d43067be8793245d40be184837e9a5f00e46974ec189b618d483c4e0980723df443d8bb51772144c7044d2f8a963b02447cf7d204e4522316c5131ef9169e38987748a27153402787910f2a3a4c3c580b71d5a169c03c42c990f634ba11ec635227d043681f8513047a130431682c9021a0bcc1828c7f01ee18841c0832f220d043630f90d718fe0b2465486770c7e130401c809f0f32224408642c98982135486b8b1f163a187c3bb888f0eea1cbc16487631cda472c2dd85b90e0215dc0a286e7048209541ba903a9127155432e9259246e4c6c736462d8a2608f4316850311263f1a811c30519053f1e35a8cae9127224c18293c518f9224e260803909aa027c3ca882111260b2416c861f09aa1ddc3ba87130ec63f1c63e8b192342472c8114fc78cba204433491510dfe1b8c32848938982223e30f8b570eed18b6289823d10f6320a289c4c1111e144c3168619255e1304168823d007240bc58f8b1d218232a433b8fc70eee19cc39e87530c6a38f434a88930f36497e0d780a29f8f13041838fc71c79430630c84c115960b4433e87770eea19c43a487630cbe1b9c8e5858d0b7540be30c84c115960b4428191fb205e0bcc9b5837ca157472c853502f85a200e404f879510421dd43bb86730e261cbc31a864509ba1ad42bf8b2b19464ed42d9462d8982223c3165009a23e062a316c51305a208f48fd90c101ee18b46528c0f9fde44fa316c5030d6a2cac596862d1945144e168823d0982144c60782f3060e4b5c1c280f723f63f1c6098e3c9f8f18641334c138d6a3252607c51323f618642608acb05a21dfc91f86350afe4eac92f830906fa0a1c197832d071e0e9c1df8fc68a270b4411e84c10a260bcc96b838501ee47ec88c8ca50d6a32b2289c51305a208f42608c0f0982223c8fd8c1326f63292609c039012a13142a3809f0efe48fc35a8f3f0f2232b42ea9374981f03dc804488f86124b5a289c23d0a0340fc62b423da1ae08f42808509111e144c60783051c0d303e289804f098200e426a8f7d0f2a1e2c30f877716ae0ab403b814b0b76429c38085770b352d5e84f86ff0ce5144e26082d10a260bcc1be91fb0c3e4daa289c4c11efa1e643c888911d26187c289488f8a021414284823d21ae13046ac8b5516ae354430f8c0f0c5a34bc1828c13111e20841c3462d8982187c3bb87750e5e0b4433986710c5a192c33086e70eae168c18a90a706fa123c8e54501847a435c2608501215621ec81793eb223238120bfc14b02fd42ae2808d469ccb0c2c1c04d4790f634ca280d1fb05a208f486b84c10a0242ac17993eb06fa0c7c6a391191cc9351e01c854d1a8d42ae280902f809e00e47be923f0f2a15fc3c580790c3e40ba280c23d21ae140435a91191ac1140688c8d58847b435c2608619047a0c1c28085092155140611e83070c32435c260850121564fae02782f300723cbc18f837d055a01ec34790b8a157099c71e4f2f8072151c6a3cf9d0d1e3cba280c23d060e0c1430c84c10a0247ec1338d288a0308f4183861921ae)) (q (ReplayFast.packedGroup 6 0x15146b14d658072027c3ca882109b61e444148e931aca48fa760ce9310523592732c25305e13826168884e9aa348f46a84e038c1e419c95b4df58a9638e26d9c1d5259135962228d6a9a43080c10691c898f33a4c6904b81a47646a47ce44af809e48ec2a391a91d5909e613c82db18f2010c25780f52736344c030805f17020bcca1f4b8196923b5c1c244af84f231e402182db095e00e45c0937b1c7a0c1c6b24d718ca650426b5c60124fa467c74d82991e3e22149544b8198f22e041838c79095e09e408691fb25de18d435a91470346371a6b2c0a30f2a20847604d5187a60cdc1c18d29890a1aba5c0cb8104f131e663c877f0c6a2ecc13c4337866e354263cc10d095e0c141838c791b5112be13c84af0efe18d45d9c2db0ce52e065d992ee96930e3c1c98284895f09e4257805d01b60bcc086916f066214ac06392cd05d60bb400c83fd03ea04e4834437b865e12941bd44af85e609e45a48b81059e010c07a939d27360e14257828500c2017c252838f07a6344e38a8670970309e45a480f509aa0b6c5ab8691146d2d265a48d131701099e25b82669a2709e469492ee97032d241798b8104f2043401c91fb25de18d426d9147103a3a4c6898ddf2232065c2a68ddb1ad64fc46b28f6a9a2700e413c92ef0c6a136c40e8e93228e0b3c08685470d6a344c3f38d6583a6348618f80ba97030bcc13c810d25de446431a8d211702451a6a8c33b07a52d2663c830505e604346d69119169236bc0c681971aca172c2008189004640ec68dc6b51b6531a6199837e98b73cec9124b0b9d360c7c3f34b09896e50b242dc1c1262d111674d869d0c0109e65848d1b007209e405187951042216c26d42798ada043413c81a3279109e60d18d1b061215b413c810d088a06bc6344b0998f204342b68d1b05e60c1c6348279223231c45a4844596122c2c0c6819718b6111495f85cb0802192c32286850312044c3734d4781c64ad26a1ce6d06fd346e6a18d1b0ada00e4051879510423afc6414d1b8ada043443d8d1a9a8715b408683051a362d22696c54f09f9346e0d18c669a2747ec88c81971bc63dac6b84b8f88024b34174853125d52e362e59006970739b43394b7f8662399242dc635224507be1c781ee8adb09e42b6885a96970ccc7c1485b8072027c3ca878b247e15fc3bf863510b515b613c8b4b0ad9111629b85cb05a20a1c8928189088a40a25a5c2d116fe0bcc01c8b83013a451c3ca86350f161eb45a54b8383462dfa2b6c27905e62e0c2a980e3066215b400f82eb0a4a159a5c1cb7f10f62e0c02791429707450c8c980551a624e846964b7f85e62dfc5c180e305a250d25c1c10d10f60c1c5bf834f007247ec5c18b491a26371c5c68b8f1b861534289853723ca48bc40f860f2105344e5bf91fb05a204346899119032e378c6b892bf0a564ada689c18d16fe093c179810d1a260c7c9f8837d20fa0ba46b685250a6210fc8144d138a9a00e47ce879d0f3e207c5c2c11d09b12e0e18382f3021a346c88c8d2116922e061279381168a2d1c0c681971a264fc420085cb065a062400b810f26260f4a5bfc2f310f604345c08b8516fe345c071855306620dfc9ed80cb00ca39b25bfc10d10f62e0c5bf834f007244646d785370c1e4adc91885410a5236cc917851324e534be04f879310961e447498547111e347e7ee8c5d840e49ea164c3331f2d09e613c82c9194d30b60d180a2859330b41648d1f05a200e404f87950f5a1e2c62e877e96970a1c1cb8b4a9a3f21ec13c8e06859321ec13c82c905a2381a164c2c904f2347a694c6352751347e1838e3d05e60cc43f34c9f90521e42642c2151dfa0272616c279185931f61988f48985b04346ee427984f23f1c43d91fb190518b635a8c7484f309e443d80390d6a0d3c04f8c2d0c5a321463e8e0098bb18d462e4c858c5a00e413c809f069e1ad4616887b021a36ac8fd8dd894df019c9f7462d84f218b45378c7da3fa18d41688039013e1e543d6878b18bb068c9e1839720c92d2e0d193c294df0b2435a887b281918b616482790d6a21ec086862d06623d248fd830920fa093c1748b4b0d0a47bc6e381af14dd18b67358db284f30b241a782f3060e18b462e8c7d06621ad413c8f8d20fa093c71d852b05d24fc41fa8d991e9e068c8a181090f22013474892d7019d31f618382f306621ad4086834f1f1a371c6ec93f1185a35c40cb908898bb317463cc0391e9e1e54410868f09b53176164862d060e0bcc08683310d6a2d2c7c68dc696973d240e98e6b049e4fc41748d7107ea04240cb81731e4e4222458cf1106f918b6183887b069e18b445886b504f2380c5a58df484f321ec2a1805504f230b494190890d1e08349354b4b85e621ec34093991aee06445a4c68f228d22c618382f310f604341a78dab1b521ad46168db321121a049cc81971ac918b69e2862c8fcf12dc1be462d8d6a21ec70742c98fce0b24086809b01f622c443d8c7f05a240ba164c7e70136043407d88b1059250e43168039009e3df43ca878b00f60ab4817462d8072013c7be87950f1601ec156877f0c6a21ec1a78bb5177238243168d2e8fcf22c404d810d01f600e43f3887b16962d243bf809f0c6a1e444148c8305a2317433586530c02328262ec77f0c6a21ec35a8c8305a219b46574b4990f6043401c82f31692) (q (ReplayFast.packedGroup 6 0x219410a86b50bce052c5a1857f24062f9a28ec3c3078e05ac0f881d50a8e025c0c7810913ce18142e190e12592002c3e08e910a3a21942f449e783aa151c4f38e93230e467c5908c1714a7010486149e7831e07540b58787103a294c59080e70082430c4f38c17039e0c647678b97180a4dbc5de4a53809e054484c92670afe49446024a519f32151c04b8605032a170c40085e98d1217a2526c54703aa3f743cf8f99009e025c30281950b8643842f480110d1220024f0c3c3078e05ac0f88b3f0a7e487c0ea8a4d1d9a45fc1dc83c7071e05a44f0815116222c341868a60949b063c0ea83b907260f1c1c880e702d2293418b8047250a2d22526c0e707220e3c52680a5155a2984586815114aa294420b8a52955b0e4c86986b517f529861ce8303155929361c78a61149a0544588839d1619487e1c98391071e487c0e4831908c20dc41744b4b87260e445a554419d263a4473a53ef87860f1c1c8839525cf07e40c151b3a3661e42567c6e30da60e3c12b839d060618fc3288acea3cb1d1497351b986122e5a8c2c393071e46125c0c02d0a8e1e443ca8e930f162e025cbc2cf23c92cae5958b9a96c306340d88197172e4fbc5b04b2b97be51045954c7da4221e5c3e78c7d1d392cae595855b1cd60ce461b4b2ba3722cac2838c1a9657156c595543f9d1a1a52595d43f1655445e0a5818d222d46e660d91b901b62c928dcd1b9167d51163dc8b130a0e2ff23dcc5090f71510e9eb87b904f151067bc8bdea87f0e4c1c8943e9657036c5958067163150fe19e8f82a1870e4c1ca84cf218550e60df93eea86b018c96b542b8dee359aa10c3ad07ed50460b581cca81b042487053ef8b964ef29f5c0a503a14f5e2848278a5d306b497453c9860e1a5219cc6b5067149b625b942a8673036c19c8ca6908320dc4204339867234227d6c7070dcd31f60e98c7c86730ce40338e58917339b481543399e9e1e5c3e781a302a201a461385571f5a169427e8661166a1a5c76b83390c0622e219cd1070eea0ce42488f48a24b069c67c4f3b86163cea45cc21503a622e284acfef1e450a1e2d18286988b3b5c88345c59006171252cc50304f122c684a86708d630b445a44251897a1dda126c57f24a1019e7bc86b501b60934622802f00aa333c0a8806720e633dc28282510c6a49b2143c11322490946033830900ce0a1c128456d87d62962143c2d1050e1a5c198824f05d2441430888b10ee1094635a824d01b631146678d0704a243c467b4251a0e6019a126c6b500ce13ac34b80db05a209341288b1f18de15b48918635007218448158267079e0ef471e8169060e16ec358857f235346a43ca456d81b6329411ec23d2245094612680db0a0a15b2126c0670d6a036c1269073192d09369e481a302a21ad40338f4f0f2a1eb4126864d1c9d093601684eb1c9e0b4434b804b09ce15fc09583970516094412686650cd54f2603386b520e6372a8efc5c723bd41ee326867280cf019c26a86b520f54f0e32982ad0cd54e76308826680cf019c35a8e0680cf1ad46ee80671a11426e27084e70a4a426a848c8af240d019e9ce9091060a05440d18095006201542a484c70d2e028c3c8879510521e2c3d68077055a417c08284cd09d6036c68986730ce240ac32983cf077a019c15184f702d200a42ce84df0b6d424635a9090a7533d8c3bb53a787ea10d29ced37320f633ec97d8dcea6e7036c64d52fb8a0e46e297ac5052371424606d8ca693c7281c97b89e28c570924315507ba5ea41ec6a380db18de141413c9090a0f7351c06d907b18fe141413c8f7919b141ee7bc80db25f6141402a8ebf20f63a0297dd2fb0c7e311465283051e454c5e18592cca5f718fc33b8c45060a1ac43cc87951122208434a91a10c221cf42bf87770b6616ec25e813d02d14bd66a38e4ea5db0f8c15c52eb83664ba63a285eca1233de466741e19d7e208c3d7863f03c13cee2e581c11e753c7638183aa985b0c2484846b1806a30b219ac0451e39085e7bc8d1081b7085c06d805d26ed085e19a82170d62395a96bc4cd008a3d5a94bc529031549ce01d81a5249b0e74091433581b601749bb8335042e1ad47275201873a09a2743c1af073a3a1c05151fd8a5641f210bcf7923fa1ac410b8d10a3fb4e9c10b86b51a1147960218b48a353208426e517183a206128b7c5b1012136260cb8d8898b7316c90a4fa1827207d210bc279274e085a19acfa1066a036c2a991710d620b6c048866f0ad640ac2d78fac8e9b003c13446d78e9a4a5a10bc331042d19be38a86cb0dae19ba10bc0db042e017475380cb0a5641fe18582ea842f036c83f8331042e036c81f917109aa017406580c70a560b6c048815f1d4e0e0c25582f10c2219cc0fa8179249a427a10bc0db207e45c402e86b10662032c063852b22de074c16d809102963a9c01c84d506fe0e0c179849305e244145ab87710c06028c3cb87cf042e377428186b51bb145be9bd8dc327ae06ac2818e36a28b013c7405075859e010c127907525dd44962c6857ca1070cbc97a4e7583aa39d496447bb9482208c76187af0b0e1eec084942103a64ba40925069848a1de2832c06326e540a6307900781ea15aa7f5c54324013e5e6b192031aa93cfe20084609e7710049764f2f8802062a793c54f0ac53c3e689806120553bf629885fe8a8b) (ReplayFast.packedGroup 6 0x40f48be84e10bee37dc67886350e7a4adc2a88e430cee0c14a1f91e6971b4adc3079059274238e45c68dc50e7233c497a8c930aa615446a28e4322023d3a82cd3a11c722e346e2857f256e154c2a88d451c86416467881a325ea483464991018f223a4c76a90291c21416601e93a11c722e346e281bf254e324c80fc50502a244048a44b8d837641c40dd85371c664d0c649901f19e203b498280af002e006c0238b8d1bee153c1868e391d5e384280fc1bb2686324c80f8d451c6614dc2e586170bf215fc5f98bf720b203dc70893a11c7237d4282911b25b648bc91f5059a0b214147d4854f1c714166027803d0c2e14dc96d9059257a37d280fc55301c2407a9a1c5370b96185c2fc81e3272e058c2c693158b5216e2981c10d1c654b861859398a5af03cc7df47bb807a1eea800c30f20014b2650a868d14214a3e21e82eea50b18fc79151a98902123412050fb807246a40514731807243ec26e4631899e06fc2e5860f050e14cc17387310c6213f2910c0dd24414a0e1898f4aa08b034c822526781a24b82915c1b7228148a67bc80c4822f00bc08b521f818a03f290cc06309fa199c04645138f223a4c8568512a403070c9814e8d9d1a4ca28f1c0ef1d2d461601680a2a25b07548cf50f581421e643cb88911d86427684e8694a08f039476d5005840a1272312c70f0c4a4fda09dc1390276032265eccef033632f27abc0cb091a0322776c72907ed35ce1ae849a8a3b00b4283851d05e634ba63cc5070a8647420a0c57b02820452629c04723c5307e186915e982f184499d4c0b814e3002602c39307220c241744bf180960b448c24bed8d6a2d2c61b4bbd82fe17aa5d8c069251d2eb62a38f9c972f065c87a4b8180aa4e1c93587870c6a20a46b9866a96fb0e4c1ca84cf26292dde0b190a696db16a48534b6982c643aa5b3c0db01892d8e028881288c30e441c7831908c12cf629e81b7208d2cae2a1912d09e52c862ce814b214d118625a846086970c7c1a54b19878e16a2589c67523fd2c461c9839122552c363b38770960b39ec3384a998c0a00f491485870a22486252ac54324551e96056852520051b8e0de93ee814f1aec05346d982024012358c51b0bd5029e5ef8b2b014e2e6a2f4c4cd00923d5a053c0a716b50a2e18b80470d61029e2a380a7051607540c886d90dc617a4179839307222e5c3d2806314aa0ba496b831f175a02ec74a920c94ab0bcc1c98391006e02743c88c7905d11e961828bb08dc7151c053828b03aa1b6417983c3078e05ac0f8809b0ab613ac02d914d14b2000c015803721c21b8c5cb8bad1e562ef2371c3c5078e03ec03786e28db30a2c053819103aa151c05087911d263a448cf8e750bd21b6413c8c07286a3cac60b46d9814e0a2c0c880a10bd2151c0ea87911d2602dc000804d0012467c3cb87cf0f2a20843d287df07860f1c0b581f10db2011436c804314aa2f0435a8a991816480c5fe4a998c7e468408f82688db31b643718375011e052c52ac55d04291b8e46d8f568db324cc7ab45e985160754053819126862c92150c02d0a0e34ba145c0a705160a8402d84c716f2151c04b8391072a4fbc0c680a10f221e5c7498ec3016e074c4f0818b0bd230c2150c28b09d6029c179851d05e60c141508b9716961ad45e342a1878a0f0c1dc83930db20f1c1c8839500de510c5868b1305d2012c26682a08a3b026c2a3855b00e200b428380fb18a62e042af8d2121110a2e5bc828b014e4fbc0c68f4f0f223a4c28e8b248bd316f43028eec8a3b151c1c8839526863e740e9831f031614c460d86b51eea30da145c51d0bd21b8c4f0943516d213541458bb293c30e441ca8f548dc70f0c1e381f88bd32d2c35a8c1e8a3b306c03192d7014e147435a92031815147628e863f2186010c5e0451d81360f0c1c983c707220e5428e93ef03a207e40c5853106160bba28ed13f16ed0a2e37186d3072a230432840a78dc61b4c28e8b3f13c20a2c05380e70082430c54c85e9009a016c96b8f5717621944a058bfc8bd301048618c1b0a8e3a4c05b81d3153217a452a884b103e2d8c9b7918116d12a6618b8b968bd30e441ca818b0a4645fa053c51d167e27842f4828b0a8e0e4c1ca8a99037a2c14026805b009e2c6458884cf0052012402380a716262b3c5864b059d260e4c1c88395016e3ab40e9831f155b3e940c54a998a3a2cfc4f085e905163a4c2a3839307222c140278ead063e073c18c82e88bd34fbc5bb8b050bd23d445b445e996ee1b7c3698391071e3b6c7a5831906ee1d5c5b38745035a2a54547840f15310a2e4f08b3f0a3a151c3c387a91092219414585e927de2ddc582860526b21ad4941850716fa2da45b6865d1db63d2c1ba86708bd306342f48b77164206f40278bf11d0205440178509180a49447c2857f177a0e7409545e996f218140c683c3078e0e441ca81bd155a49442bf85e70b7a17a2556cc070c0a3d442c392e916210a2e424881d13c22cfc28e8041218629549f781bd23020a2c4328547180e1814915858725d22fb2145c393071e305c602803d0a06136c75f863505b60a2c5de4a618076480252ac0412186039c5bb8b6d242a2da44f3cecf1db60c640e749e1967e1474a1c8b788f9714fc8bf45e983f2062a28ec54703aa278428e8b3d032a170c5268aff2882181437283c70f96))))) (q (q (q (ReplayFast.packedGroup 6 0x152c05c4e39813242f2719c03b20bd3846159802d22763a243ca8009265937de3af86a89b8b03c49bb4d8b8c9a3d1a6b5d0fd21d52c869078b2100f135162c9904299e304240094c5d9d2620a46b54bf98d5e1aa418f86531e412fde07792b497eb131ca0b4001833e15340ea908f0f224734000800321c12fce26685351f2503ce07987b39c7a4f6c71f8bf51b8a18146c58cf1035631746a291d51c861ecc9018e3900b6131c9a18e330a8e02545f98bf724221aec3c8879b1c223a4c41482db0ce63f3c02b907b0ce218d46fb865321ea13dc344873f0e861ff431585bf1d452fd662e8d4523aa390c3d992031c72016c9a18e3327b638fc0798e3d0a8e362c6788bf917ea40fc0b192110f223a4c414925b1d36429c875831f0b3a43f47cd84f70e6e194c3554c5d8f66036c62e53db8f664d0c7958e32a687362c67891d51c861ecc0798e3d240638e42818279268535962818d64a733018c16b864d1eca42fe7e58f470a3e42fa6c5d1d51b154c0e0318342a33703940b1939e9b1703cc71e93431b1647ec7214d8b9bee390c0798e3d26861ecc6c591811c6541568bb8ed19dae41526c5c0f31c7a1ecc5b38d45240638e49b78503103a1aec4148e110c020b6c5c0c6530ce12cae23c83e10526053476847b3965603cc71e8d8b19e21ecc7198df51a8a151c5c04df581aa03125c0cb8118bb37d47084b819b1633c459580eb1b8a1ecc71980f31c7a324c62e8df705a247547218bf917ea224c71c81511701317664987b31c6600cc0798e3d0a12362c6788b2b1d763afc708881d104e208407580d51d261e3c4268dc518ba35123d9cd8b19e22cac0798e3d0f66371407593428f67362c678919b01e62cac0fe810126061eca9acc605005e05445cb47b38092324c0798e3d22f6494471f802f02a215fc30287b2a60747547218d8b19e22cac64980f31c7a2fe45fa85071cfe494471c86490b1e3f4c981519b81e638f45958d8b19e203549a14d8b81e638f46498d8b05fe38449eb8fcf1c65362e649802d01e638f45fc8bf5013e1e443ca88290f161aec35a8e111c86362c4498e39270a40dc860c653055a19c281ac67f21952cae64980f31c7a40d49a180f31c7a2cac35a8e429f9f0c148cd4f778982442a595d3591c6614f4678802d2182351402780f31c7a151c292851f1f9e027c3c88e931d5a0c7c5958f771c712cae0168b2b013d4d668608d4501e638f4292851f17f22fd4284935919e214fc71f8df51c221ad472188931c724e5e897941ea6b303cc71e93d726871aec70850c1a3aa390c292851f01e638f49a18cf1005a43047198df51c223dc419e8fcf009a01a404f8e3916571e44283882916554d0e079853d245238ca6a1cf7100ca0cf49ed8d42a3ab03cc35a8e3ca1834f5c06250359bea384464980f31c7a1ad472191d51c664c446a28d8b218213046e28fcf1a5e33c47668df7006245f471f81510c0a4a72697c02d1a5d3f3e81a8fcea183324c6fa8e1101e638f435a8e431b164c446a28547268633c486082f3060a50ec6fb4d8b81e638f45fc8bf51b154d0e64980f31bea384471e86b51c8647548578e32a62315649a151d581e638f4284803304f233c47668df71d7e207441388211d261e3c42691d526223de46a253118a8e013c75691f7247547560798e3d17f22fd42608dc5237635142a38c5d809e02dc62e9148a3773dc481991d4a33741cc6fb503585e60c147678cf09b17141c6c54fcfa3f637da7afd3c31ed937d60799034972f150c28391ba81e703cc2a8919b1c8503ce07988708d633f2c022863509c61a542bf86b081e7466c721853919e214d471980390a4a147c5cb80f317f22fd495a861b25721e446fa92d701c2324c6a293111c72204432e8f5f00d601b4334875f0ba23f3a988c505225d37d629c8cf1172e14d47198039256a4ae43ca878b2336390c17f834f1bea324c07c8e6b1c7214147ca8fed0efd37d629c8cf1172e14d47198039256a4ae43c888291d26186c8cd8e430a4a147c1a78bf917ea037490193ff1a8a38e46fa805b1d360c7c7cd86ad0d5e122c3299111a2ee44428cdc6b7172f03cc71f8e1121ae371495a80ef01c603d46788d45192602548e787990f221e544488e9310422e5c29285351c66131413c85051c724c0c72186770a9a1ff47ce831f20fa37dc182919aa60719747ba836f0ce12e5e5cb8fa91c85440631a90f49f5315444384d8b912638e25cbce11256a03d464980ef19e2038c6a280f31c7e435c6e291cf0f223a4c5cb8e3326c237dc2a691871b16013c05b81d30f2a1eb43c5802d0356025443881d10a52153c0a881851c7201dc08284c720bd2e5e95a80ef19e203d464982790a0a38e45c6c54f10e103de2c784e281e744046e280f719264124678935901e64c0c70840f3a202371407b8c93209233c401a93971c7203cc30b8b8d1b1614dc7d493110aa235147218ed5172e1e7a9acc0f71e56324a07bd1011b8a4d6407b8e1101c235145c68d8b005e03b46788b970f3e42b472193878c2e14dc9185359a2023efc6e253439ea61a041a3801f004214cc06681811f05440682c8d45220233c401a8b8d1b1645349d08e38a2032e346c5917d1c664adc2a78e392202324c917c0e9256944062829188a017402c3d150598aa64ada5c6c5cb0a6e183c5c68e330b26) (ReplayFast.packedGroup 6 0x8cc50043f988ea0fe2464d34724e20eb479c816d13fd231e1f584ab03060f242618233046e2914139880909560fac0c183c9098608cc0fe83a70dd2177c4f58a4a90130fac25581830792130c1199357147a0fac25581830792130c11b9357046628e413983eb0956060c1e484c304420a949ab85e111922acc578847502da10843928f391012231c1d386e913f1232613985e107d612ac0c183c90986088415293570dd6232411985e10dd64d4c4568843144a27e62108d6691932aac55f847502da108439292411acd09ce1f584ab03060f24261822b04664d5c4f983eb0956060c1e484c3045608dc139823313ea1cf446481fd0bba27e44f5c719057b3f8c30442738956060c15283eb0792130c119822b26ae27ec3b582bd04e51be649580288adb248c01442bd93e61bbc4fc41839e22060a13bc69f240909ce4f789f9152227f20c1c3eb14d646646e08273057a060ca0b8469283e4b9c25582a526ae29c42b68a8115122a1454186f904ee38bc531427784ee43dc04389ea8adb0fac9ab8469233229c453a8aa315362a7c7a288c90ad929d61f5846923321a34538ca95154e2a1c5508aa50e521a7c549875894d7370413982bd03064b9c1528a7501e64d5c53886f9203a1a4c53d8a6b152229da80eca95154e2a445524a93a122233253ac0f31b8209cc15e8183283e0a941f5901d14e9232637786f5154915b64648718857b08ac0e54273857a14fc139822b1e864a4438392f7008650d2139c2bd04e608dc2b64273857a507c0c18dc1152614fc139534787c649c2717d35311563cd43ad426f84de09dc1744d699c7a32442838e2e857b37041c79417079a12b40e78a931ad109ce1f5816900e20e9c37492f7008e095c9a380b1015609cc040940b123624bc48b82930e320f8c15e4dc1a82e120c15293571b8214942988187031608ac7e88f43002e1c1c97b916303a250d67ad934784ee4a840564fa58b9617da548c71911924cda0c1d4170906507c152818d0306061c97b85311ecd060e0c184ab046e1dbc0c6941f054a4d5c5498a911ad3370429785251ad202c400a801928153706152941f05da35a697b83eb233209dc3394a91831a32e45488f68832b06546b48dcd0326363a0cace311b0e06546e04d69835a06846b441839f4a505c241941f054a0fac1d3870703063626950867283074bdc1f58169008606341d386d126ae060c05580a90a42148c13981871526502c031929a830706340c18d889f4b0634a0b8483283e0a9411993470307060c0c380231f494d1e0c6856d25ee32f43d2c0470f493ba60c693471dd150ae0d98e3ca82f0faca0b541f87d61204a0bc1ef0d960e9aa05c3eb00524bdc0218168a813088424181f495270fac549529392360a4c48b529187d6502280ecfb5276136260c6856d197b407465e81b11b1132f680e8cbc9dfb0a4c9494c6d85264bb41f186ef25212a760338c6c9523149477e4a7194e22a4420f8a9c89573d0c38386cb071e19cc2558e6ca5cf1c4c24281ee854f120438a82a703dd07c697381f0a81308ac0b453f79e8e05a27aac1d11eaa072a549c3a70da2045253acaa11526107c53a42a5854a4bda9a3c5e30bc228e2782d2ed0dd63c1438c42a587d611fc15284c3049e0c249a353b58e8a43d2808cee913ea17744f94ee993f628f42ef8a449dcf3b9c70e86b51c2d3b9e35d86b71ca1223e017888e854b4d5c1f583a70d961b4423f82a505c209dc0f782371dce1984774485587c62152773cee700da3ba62d485b2854b11fc1f583a70d961c1c1c79409044208ac1f583a708fe1b2c0f786cd20221b4411b9357030a14a42988ee9054e0a949da85b294f30c1c17e8ce894e729cc53c85dd14e14ed627e85a8a68f0fac1d381690e0e4d1a995c3f12542021c97c435388da0d4a982c047260913d61fa84f4a26b14d443850698aa621c2819c53910e11a6634c92ba9fcb00cc89a8f7c97f3016c2a58bf89eaf473c0d58fe494a3006486940b78a8e075487080b7002229443cf413b8ab20174819808b011a3d5c09d932a9d0b41a4178480786663ffa251c27709450d4e1a98e85100e126a3d2c3110f492e9e31f93b48e9b0e7401d874d02512b66025824f20fa0c245d385250d06191c56c86e70e120a323ddc19b0f7509ae818808e84cb00c403b400584d60014132509d9f32223484e53ef8d9a1b6c328489991321c6a9edc7290eb1285e235846d142d28863818a20919f1a5c737489b8d3e1d6435e889b119d43de1e483bb05bd1e9e8cf87a71fd53b0601690f70c012e5e02a8b96915300f404e88a91d82451a9dac30521f54e9621386f09d833b043c8534d812202349a1c06122ed40d62929034a65b003c08c44cb899609243bc52e18b9e1734831489991321af2920d2411e714b1636d86dd0b520f3c33244a387d24d2224fc4a3075a127a8f1c2390985475620484f4a17b0ef4a07508f80c60114876808d0b5a199c9da507b898e015428393a4a0bf0114821c063011d401620d942a9f9f0f748024a6f83fa019a163c2c714dd0dee185837a85870c2416142ab86820aaa790c21d25890b9e01082e697e715445f94df581ae37d259ec0e5167911860e184609d4714e48f14b6183462d82143c5cd050d02fe00a80be9c871a049704e3f87c64d3210fc139043d2e4e0538b928173)) (q (ReplayFast.packedGroup 6 0x3ada65dc19703623682642c2f71c2130862e385911fa647fa60dc5dd20092fee09c84911d052fc61f885b8957f0c441278abf1eb52fb694780b0978f11fc2408f82978311fc24082f0976f416c3734b9b8a86141c8de4b7d837a0c647a548538a7e02c2361c29306b24bb2350c2990d423c7a2c5c85310861b0c2c54b79890607e25b9c29306ae0ae25b0c53509c112be413878f103a3a4c2574b5581ce2d2e16d8b39861a31a258dc2db01e2415c5354af18afe4d7a556c405065e2ab2571c3db1ae50fe639283f895c30fb414d82de84ab0bac1768255080643f256fc58f20192b3e342840320012b2638183a6957f43fc1464663806642e491d44fd80da198c27e4ab381f24ad2555c27b0cd12a9e29c8b8c954b03a429c8e96954714d47d449e781ce279a550c5591a852a7e1828f7c9537488c064449d8402127237ac6f502052a561ef820f23d649c2549c48d21cd2a262468b1a950f4cac12b81f691a3116442ec22f27d51d6e23e92a90eb621744684a8582f2030c0f94a83828e495a540c44b23551b0e361874694f70b6c8494a6b94d6018402f941494d7022c04682cb02b5294e1458393180d211e28292ba8dcb03bc913428b85162f7c5fb8bdf0dca09e459f46e594921b94592850518351b9614593a1108e29241c986d307721b941e381690b364ac2423cbdf21ae0a2a230c6770a9a211a145cc2717be029c08686b514d6029c1c98bdf051611845a5830d178e2b3c5fd4a4997be46e41c986d317be0b6c84f49e19672294c60845e981ea3a5a1c9cbdf072a0e4a2dac57f1e8d0e561ca903f14910e56022900d01ea15ac16d916e87272f7c1c98bf117810e4e5928a7b17be435c1ca839317350e561dc83c702d10e4e5ef839314f617a45b083c7078607e44f083c717be29ec2f483c3072607e429a8391072a180c2b185410a52062c2da91cf0f222d6c5bc8e93230d16d653d85b51861278601b8a8102a227822dac6e5078e183c95b8593253e16d24f0cc8516b630c40ea89e116f12a068e787971d862a042bf92b0950306ac1c883950bce16f42e1818b16f117a629a85e894f72f7c5f68c2694eb01d40024a71838e41b2524c0a7184d1b8e26090168bd3038c75a439394e22cfc7bc83930bd214f41e283c722fe01ba1c9c04907260e441c78a5316fa29d418690af1d620ba458e8b5517260dc41b78f91176e1b8c53b8b728dc71b7c3698391071e50e43718757149238f253bc24d213129d636f86d3071e03ac2308edd05164cbc3ab8c211c7a47945db4a73a2f600544084a71967e42cc0534a6b96962d0a525c331180929261818ac8948f03ac76748c391863df2522c1c3261128f679490271f2928ee0e18eda8cff204400a90d10a4a19fc27184e50aee418a51cc479025e1fea515c04f24d50a9e11981688443149434290ca8307060c5158221089a10e413e82a71f6928de26684d30ca1232601c8f3109b90a0e26884cd0a4217f42cd4275850609d4383838f22d64bc44648a2d8e763eea515c3eb1dee0882514c4cd0ca1283699e89f8940738fc1f18f0c918f1bbc38c42a7854e19c2428c03d070e161ca13469393d6449466545fb9ada2834661818f19a112ae65f819b19f108860c183eb0d26060c22682210bf61c242554693897205a22fdc22123e2060c1f58233254205a40418f5c88a3069c789423781ba2d9a110c183089e113434983eb140605a44fb85fb046e34343498183089e1134228885107d6280c34981690306113c22689f727ee08dc2288691118e08844fd4a0d834e3bfa4ffc19b197527de02080a893d706c40d18dcc917f040c5b380fe846f08dc349c2331b1108de0c18451089e113411b8851036227ec34989f690a328544f485e314191906182928484df141413c423784de08dc2fd8183089a113c21c8451081a0fac4f5864113ee0bfc1828169034636ec9778dae8c83060c2068451087211344f586410d26292a320c183081a114421c844d13d61bb490388510c821a4c51b48518d2628f2320c4d7060a1902137c183089a113c21c8451081a09bc4ff89ea84df060c227845104de060c2fd88bf060a0bfc1f58851096e28aa428ce7927ee12d46f74641916622b442888530c821b1c2c548bf8306113c21c8451081a49d44638693148e28ec51486eb0e4a27e446288bf115e2014a10927094570bfc70c4a118c721e12255c3eb09560ea24f5ca11142a284c4f586f3118a22bc38c4a2580e205a2504c5390161280e25c818293ff29cc50189ff15c5280e2f185e115bd280617f82f919b527fe2ef8ae093d728545048a130dd6359a464c52d005120264048672918f28f452484d7146d17ee30885fa90133a0c33445fb8306113c22885fb23e2113c2288439101217f42929000901314c480046f581fe020406744ab85ae0a967f9834284df3ba48084221834e332a0c1c2a50306088414d826f25ed0886788822084e723841ac88dc84430fac25581830792130c11982a51012088451683eb0956060c1e484c304660a94515827307d612ac0c183c9098608cc1528a0307d612ac0c183c9098608cc11b82a5144e12ac1f581830792130c0fe85e3057a4d1a304c8750c11088640483eb0956060c1e484c304e6088411988c70bc61bd4210872513f2231445f88af100a0fe446484ab07d6060c1e484c30442) (q (ReplayFast.packedGroup 6 0x94a1086510cce1c14365814315360d34354876d0bee3cbc0e69408a8434d2c47b541fa83e23dc3798ef0a83f0d2447b82e126bd1be6013801b0042009434686f8a82f134c1b9827d0e0e28a27d6c4d309a20e3c7d651f192c6109c4ae4fe39fc647c2778cef111cd50563898772a817239c1708ef0a81317ec46c53f7818a3b9a8e9c4771b0b1ca4441cd8523290d26293852f06921abc91688f711f223844798f45119a220c457935511e223d48ca88e304fa28de3838a3686930d2424291d311ed0d261a488f6a7cf2dcc2dc434991c223d41a4852f0a4e4f9a1a4c6eb09a613343b391050d9a239491688f30e3222ac43f880526aa23c41a488df27df09ec328522d89a6133c91651d391ce23841ad846d0a5e149c47a91d327cf1ab4333934aa3a70f7c375910511ca10548e9421d8a5a00940c5821d03114e961f2871aa71b1bdc3758990a6e3148400d80ab23ca08aa99dc29b069949a6013801b0042009447388ef042223521fbc72508d610541fb4ef191ea23941ef871b08d6105477846ed87be128440b88af0e361bac37689d89ae713442678d7286e70dcc934896e86e71a4434789d886d311b41ef93a486cf0da41a784d3099a23dc16888f50dd61c6445b878326961a4432888df0e0e0dcc1b388e311ce23841ea84271f692c1626984cf07660a4c14a933d11c223cc47c8e6f0d2e47d21b4c8f711ba23d471f88ab1e6a4cec582877311f23d14470836926bf1a4446f4b0589a6133c3b68b0507054d2e34688f0a68f4fbc3b3533d89a6133c149829511c239ec479533b91ee1ddc25b8027004a006c01088ef11ba23d429085270ace23a42ae8e3f116a21d471e87450c0d1bce26984cd0dd21bcc375865113ad4cbe0b481cf02724fea5bcc13916f14a6612b8650a04322dc3c18e869fc7109c20a89829d0f0f6c23584151fc5226e4a48427129911ee23d889a8a3b07f428e4daf80763a1a516c48514592fee019929896e70fc45fd4a85838e36ba10dc21b150911ce1ed8b72884300e426d441f8c9a40821fcc42107f10d2620f8472858f0d24163531980da4c6227ec55509f92f261458bc8961f292458745858a22161205cc02d0171144e01685128a3b02cc28e4e8786023a1a7bdc2d71ef5471626291c4a64f344c8154a99834e2a62984c02f27190ce60fe8338a0eb0c2483a4ed380623b4a983d43927cd46b626391aca5ab031408049c78a5e009c1bb82ea87af25444bd896707ae26223fcd2d5138d0f5e1eb87f8a523133426885f125214bc614c88e084634bc4118823911b14bc6013801b00420094494822d11dd10e62e9859a84eb10e413a4a2d8a5e14b41e6847f14594b9e4e684d713b1273e4e289db09ae273a4bec97d09ae25ea7d0c93f09ae24f2111c49104463e8296ac4d713a54a46384859aa51f262c09089c69b1f363c4c4811b12114a16012818d0a5a06244d189d502da250a905c52d004a482a93ac935024224f2938c45f004e488a694c52f0a4e120469452698d1a25aa65ec52f26e10ebe290801b075d32ee65e88d8895732ec25543af816208b405642c18e02166a15dc2c1075e0aea77ac01b00423bd221fc43f08aa0bba92bc7130e5e3eea924c02d0a0e3df43c980b8a483133464c84cd099e39342838e46a2b7006c010915a9b8714b46e1492d8cce4de2276c92d09da249a222ce93105211123cec02d0f3948b614f8664a44f23cc34d88f8a447112c17752058c963eea8f8c985083626628b9d173135147b68f68411082a25ba8f6c963083e26ca8f5c411081e257287fc52f21fd105e20b895f085a268a20bc417083625ba8f2c521003602b422980aaa37b148400d9306a373238c20788e4a357239c47b842711c545be00782629153140c45443f3a3960fca8b0c1632459055602a85050066290440e88271d2620a43c78e9b233e180403d807908f204bc14a81552099455e660819b1a0d4496245848f05e143fe01382ee9b8700940c28447031533266e181a51991439e43583868afb005400b85a30afa14a427d50b98ab20d1c7894a8987e22a224ffccbb13fe339a10ec483043a130a85bc72123f1424e1ef92c721233c2c7da505b89020dc480e502786c60ae41d984a0a03b08cc7d75017849e0c3c9934dc39b8633240d98cd0a0231ccc3ab50018dd647b438d83b51e11332666481a3034e33ba664cdc319913fce02f90b69e6304bc23787fa8ff31bdc12e839f0ff23cc2781c16b1e712b862278f0286db0db45704fe386c6126a778cef111552316462900495030f7c385448982f2122454044a388b6128a115c22b1f5d3f4e1f683730985098613081f69f6b11b424d4f9587ce11342614f919f5e10340fb4f8b87be128478592c69e630d449a54f13a2c2033a6fac8fb123a047c4924d8f82420474480416d82da080c6b744518bf637d42288dcd031e363a786c0231f0523164628eff915e465277bc12f25a93ba618c8e8a9dbb00dc180809e9d6b11b414983db22ad3ac609c94089d2b0bec07942ab85564de273cc045201938be38b85b88acb14a429185649c2301ac78c828e95130a6c5444dc180724ae26d7c6192675362611a808e9ae705142d44d6d832e068c6b78cbb035e350e07987558c261d4c93446d7a4921d542c686d699f30c3c7c54cdb8e2e16ca661c7170e2a13e265fd2b91d2a) (ReplayFast.packedGroup 6 0x220c47c922708e2233c24d840d0cd61b9c38f87330eb223944668411115e237c96389968cd70f045f4934905a250ec140866a919f205c4578a95150223d2441c7e5152a050c13988ce8fcb083c0a1876911f223d41308653152a083c0a1876908e21f9458288d30e52238c91388828fcb23d43f288e311b23bfc46648d9952a11c447a83df04c2194c10781430ed2489c4728759232a1bc436088ab084621fc46f865505c24bc23f2ca9508e223d447183df0beb103c378426184c223d21a4c38f0e061b9a130c8f30e2a17d41308a95041e050c3b484d309a223e447188dd08e246549a788b3084646e43f288df07221ccc17086e711c21bfc79786c284c317d41a48715152a083c0a187690a5e134c2688527245a199c3578a531ec6236447188f111be108c13048d9952a0b848dc80f286932a5410781430ed209cc1a48b05245a234c47c88e30d2e11ac6c248cf8692128c58245f5841e050c3b48a950e2a1c0c26984d1071e1b9c3998cb90e3e133c2fa88ab1e6a23e413b8759119e23822faca811529083e13988e7041e050c46c85f511d6134c268874f0e9223bc47183d511d2103c472839109121b9c46d871711da3e1c47a48e98286083c3a980f291b3083c0a188d90ea623a4477c143041e1d243a7875309a613441c786e707822b2246ac9a504ee25d2121c9db27b6267a107c243004e009400d802111de09cc0a188d504e6239c10781430036148405680ab08be15a44694243931e090a4cbc3a311e1263e0138025003600844778273069e050c10788d591c60e3c38192570ee9083e13988e711ea0f7c0a19195116e1e0c73e886311b6239424488d9041e109424f4751932e134c26782770eb225cc34b869b1cde263a2b4c40f01e5090e13988e70486050c54d845f01e6090c54d875103fa15a4469814308be239439984890ba2236c478846f1f1623d2469c8e505c20d6c4704569881e15a40a182431536117c3ab872f0286090c54d845f063a095c207875103fa23e447193371fa2128c46688d311aa23743f1878307ba409a54dc2730b4e050c26984cd09a22c145e48f631bea1c0c8088a9a9beb1d440fe8243160a134413985a70286134c2668bc91ec603cc8f5877524ae1bfc6fa8f1112d63c1c2378f8a9e23108c347898c9e0f257c24489329beb2644211896c997726942088970997311c423589a497270f7c7c34b0586c2237a54dc0f311be104447247518486050c0e8852f24e11be622f92228ad3050c38188e2848709cc0a186f9048615a438087510e0633246fa456984e61be493482430ad2050c46c8b9d09a613447b18cb90dcd15a62b48b92952b09cc47346f98df214b426688d9152a2f249de85690d7635b48ab4a95804e009400d802111de2a6c13988e711b210340a1925711f223d42388a95087e23aa54dc75102851be6139852d004a32ec9de912911ce236437c88e991c6109407946f9804e009400d802111de050c26984d126ae1c0c47586e70bbe30ca15ec8b70e1509ce0a18f11004e009400d802102861be4475870104e610fc2f788ef0ba6238c0fe82bd153510fe26684d10b3509ce0a186f911d61c0458288d911d2148400d80ab0a5e009c21f84d309a232e478386e7077209ca783c3c1079a130a474c52100362c1405586f9028614bc26984d10a4e0d3c3b584c1096e294c47588d90e0232e43738715247a23a265cc52d004a1ccc3a4818919713bf63809256960b050c37c88eb13ff1c044ff4a9ba32a23d24ffc4cd09a217d42cd48f7a51e24a2474d22718751be62bf814309a2133c3b7929a83e3120c09c81f084e70f0c261422b8bae20020a1c14309a61344115827311ba23dc47383db0ee623d438588b70f063a1c4728ef30e0e50821d1c281146d0d9e37c893084e708ac139844d153509ce115836707ce09cc1d183a711d2095c37488e11dfa23d21b3c22b07ce0d9c24084c304e608ac0a184d3099e237447b861f0ee223d499e8e7b1e0a19ac12b93b091d3050c46e42738286237447b822b02860d241f3835f11be11348cc934a845708ac47b938d02860d24296802511ba23d4471935306be22b446f884304e6479425c8453087623640c488e50bf6174c80242738286237447a822b11c623a41af88df04e60d2417088e50d6e1aec8e98e3d11f21db42b448e98456050c46e835f11be09cc47188f708360b84472422b86ce23dc47a88e3271a23a446a89ff081a4d7c8d5841b045611fc47249ffa6e223d447b814311ba238c12e8e3f116e1e0c46f83e306ce134c26780f30ce227fc3b988e71cf63ed447049ff8a5a148401291e508a610ec46c8189182e27fa474c14311ba23dc71f88ab1e6a2c1478388e8a817226434b9346a813031469f53718286237447b88f511c646544558f35160a3c12675c6b519d54d7e47b88e3085e236244dc89b12ad3cbe46e88e304be23c21a4c8dd06c6239a0a1c8f702860d2454d4ef18d1a275c0fb898c95374d7c47b46f392ba07dc4b6434984f64d2a0a1c8f70692148400d8a9b06da1bcc0a1940b0159050e47b836702863bc254dc14311ee0d9c54d8ef1863a4d7a54dc8f706920d9c290801b004202b417086f301163bc42409370828723dc26984cd02861b4c328934a8287507c1a4836d23ca12e414d8367090214bc296852109a6133400d80210a4e)))) (q (q (ReplayFast.packedGroup 6 0x1c1432587251306050c348895d06ea111c48e8d8f046a4caa350c40d09a61334348895d04f61944382898923f2247422383f7130515b64c884d3099e252433883631cf612044b944bf881a089424483538e263eb43af922d099e134c73d873706a625dc4bf8975128e408471f43538e263eb43af922d06a60d6c1ac894c86a7133c26987131f5a1d7c3328291245a1d8439b871f099a0d4c4d8894d0dd60f8c5018f050a12095ca054353890226844aa83db06a60e8c4b644818dd60f7c848871a883b1c4c26984cf13ba26547d6841d13661d7c1ef8481081a122473d922d1302255c1ad8fb51e164d42240c48109131c1c2698a2904fa19c2240c7131f5a1d7c39b89a309a6133c33283bd233247b4079441d8e263eb439b89a30e0e277426984cf07ce120420683a52332095c13e896f12ae19c420e835f1cf624c44c092a318da2732240c2250286148400d85270eda27542b1855d1c7a113625b84b9089a113c36144578e0a0a0a1e6c99d09ae267a1dcc92509ae24aa1a6c4d1099e4a6a113c6ff24ad089611282270eea0d3411282270eed0d361a68225134e089c4dd89c107be169c269802700361344010802524ae3d8c37f8703137a261c8ca88ad116e1fdc3c186fb12ca15a44cd82e112f20d6c8498e7d084a24ec244856c869b08944d389c109a61334267838f07221b4c145898713360d6c20789791cf607dc12b86510cd108961a6876b079a0d3411381430a42009c00d80210a4e00942b18455044a0e3c1dc83c3130e40742618907045a1a82112c34d138a27042978527090208944bc86af0d3e0d641aa894f12ca48b425189bf130e0a648ca88ab10fe3cd432a86c104ed08961a683cd0a4e089c290856308aa1c3425f83ed044911560a185210036115c22a84b90d8702c445f44bf8e1a0d3411385270a42158c1e6814309a6006c2688021097d12061a689c5044e149c2908563079a050c269801b09a20084361870d090212fe6898f63018a416c112808f097e0402386c4d3099e1a5c34d8e6f137d12061f6852f09a6134429382251ec648f45f44225890227040a1905b0986241c11283e50e1624ec4558f350eb91b0e1a689c5044e149c29085630e1a0f3429784d3099a13444bc86af0d3e2fa45f28f63018a34fc36182ad245a19a431a86ff0cc6194416b8c8e8d8727040a184cd099e253c9938b5705260f8c1de83c904ae130c80e86c3044a241c3f08a3912750f361e68142869b050c1a683cd86e21f921a6c75b079a089c38984d309a2133c3a389791cf60d343af889d0b520f1c37387050cd10d3611383cd0a4e14842b1874712f2133c2698e7b069a234e14d8670869b03141a647478eb6270c1e689c10dd612140a18747203a241c9d288ab100a234c46684c291a7050c2968027003600840128225045a24ec2b6818507f222544cd48cd89a2133c1df85a88e8f270c1e68485097223344838747119f1a444b248cd8eb6270c1e689c10a4e089c2908563090a26ec29684cf029616b409e849d136e17dc0c1894f0bba261c1ac82931c4238947c8825f14060154935475b93860f344e08527044e14842b1814309a6133c3ad89bf1cf625e42dc8233093a253c1ac8293140601c496a87e5938e050a3adc2270a4e14842b18b81093a16e23a3c027003600840128f9508a6261c350c11b0ad912760a18379010e08cc96a43cd8ee2089e3f289c1044e27141e683df07ca0f644d38907130e1dbc2d88183138626dc09e813913721d6c49d43cd938227140a180270036008401283cd134e0de411c876f07da270c37587210e3622ac45688051e6a210c7a289790902130c20687470d22259421d8453133615b423b819b1e710f364e089c509261dcc38588ab116e21fc4028783093a1034466899b07221ccc35083cd130d1a86466899b0e6610344e2852f004e006c0108527004a1094211856d12ca17cc17085d10d5e25e44de922d0d4226fa1e6c4d309a21c0c1f493490dce09f41e883cd101123362078411130e128c4b2449d88e2126c1ad836112f225941708eed1335089e3f289c10ed21db44e189a70dd60f7c38d88b70f06233c4668143004e006c0108025045e089c2b6893b08561272467c143069e0dd41b7896512f210a47da48cd919a1f943b489c31106050c348896504f64caa466c7e50ed2270c48388cd136e220c4e0876913861bac3b689a707be1c6c45b8783115a210c45588050c06134c26887051de6266c39284151ace11ac79c8fcf2435233648389c3023e261c99c88838d1a26f23f2c9c10ce6253c3f289a70ede1db44e189c51c7e1c8445588ad1e6a210c7a289790c3612040a18371138608e4013801b004200944418691117e259405283110ada1c148fc89b686231334188909e9107050c11c801b0042103480e808f25a91f964a783e309a613441b1828b0cd6270c37f8769138a11c438588b70f06126c68986e70e92103437f87e5130e0e8c80889650822266a3f2c40d0dfe103c808899a8cd7124c26980270036134401080250e7a38fca0a8773116e1e0c743899b0e6e3bcc7d68705130e26dc213934f1e02048423789650ada24ec22391ee84c309844e54273925e10944c842619382135c4eb420f920e135c4864143841e09cc0a1852f09a613442938769152a098432986a911ea0f7c3f2838f0e06) (ReplayFast.packedGroup 6 0xd2401080250c3616ac06288bf014a20240a481f3275a05e40798fe3082e26521a4c6d3099a13441ec42278ed2089c397821b0e26089429084d309a2149c2b1834906a63bf47b182610ff246542ae88b51c7a21d42078425079a0ee48f78fa10412182a1a9c5270a42158c10d8225099a134426783c70ce616a41a980a716ee51121a9c2250286133c6088505163a021c2dc4349844e1c4c39782310436089426984cf131a135c4c48efd05160d6c3348e7b12e5089e389872f0462089c3b589848463134c2688348844f086c11282271dfa1dac8b94227844a086c290852707221b4c3b4876b0ac626b44cc91730aba0f9a10dc2310436089c14587130e5e3eb437f852109a61334293835306c60d843b485630d760fdc4ae93ef12910fde11284cf07860f1c1c88c110a0a2c741fb840f073a3dec4a543f78dfe134c266842686a70d4c11282310436089c1c887130e5e3eb437f85210a4e26144cc91950ed222d42b189ad10ea15741f389a90b0e181a1f3c4cd09a2166c4ff87531242106471e43538ed6086a118c21b044e0a2c37f84d3099a1dac4d8836306c225549f7896c8437134c26684d106a60e5c118876d07ce107410d89cb0e0a3bcc23285f10b35086e20e8231099a134410d89cd0e0a0f66308859a84370d4c118876d07ce103420e844d07b2465445b87830836465445b8783115620140fb8257072e050c26984cd099e1944382897b1cf619c41b7842f1212363c7e78925127a086c1fb899c889b134c26689a90e0a109e94c81f6883b0f9c206835304621db437e841d084e26c48ca88ad0b0e04844218d6712422664348844712c5109e1a983d504621db41f3841d081a0e5c21384bf0de21204237846b023e0484348844d0ada18342238467123518360a18975043e24da2b6c14312b6087c49944bf87aa1bf4206811f121e12fc40a88430242161c4978d671342111c1eb44bf8286106c24d897f08de087c4a0442786a608c43b683e7083a050c1a7835b06c60d84213896d12fe255414d827b08ae047c4874457810e4bf2213c6fd081a050c8ca88ad0b0e047c09088431ace109c217844d91fe23ec2238902885f08d45434427928a245c223894a883b10340a189dd1366231c45b811f02421e0c4888931046a10741a78363150e255a20ec3d9136610341cb86f110c611bc4d18943088e4eb4111441b86b63ed21f3c22506a608c43b684d309a20f9c20d89dd13660f640799195081e109445588b7134624c477587830e6e3bcc17091ef0e0a26044a189cd06b611b4250820512224aa42d789d088371db420d89b1084e186c26784cd09a238f428186111c6e161c86d89ca88371bdc1cb81430042149c0798427085e3f8c490873705c247bc11780a5019e25dc30d80ff01f60d3c1ba80711e2a226a1f3c35304621db41f380f3082b0e5c21691f087cf26cc4b7842301e508c61a98225028614b429084cd0a4e00942b18777046227542ae83e70972106c229843b126217f420a8189250a11440f8441b93ba10343bb84b9096e149c29085630286006c4b788bf1e0202c44ab843d093a10721f3c485028614bc269802709a238f41f384171de61c1417589cd20b6047c48843e782860ddc80e83a507ce16ea1d2c14306ee407400d8021097d08c63bb84850a4e14842b18353044a050c00d8021074a115c2b68377203a242c20d842f125208c4226441b85e60e5c31a8143099e38f408f8503083623240528cec8adb25a421680f288af0e5c20d84530d2225a220dc3e711ed0e963bb84850a4e14842b18353044a050c00d80210aba0e9422b8e3d085e106c216892f134225b411680a50e6e0b841bb8fd3020647bc37a808e88af15743bb852d0a42009425c83d708a610ec2fe8189125e17846ed818f1b350f5e348896c874b08942ae87770a4e14842b1814300360e9425b84b907ae10ec21e86c287af0d4c37b8225232a22b43fb83d90aba0e94206839f04ae210c3bb85270a42158c20e849d07ae114c1f38457133a24942f0900488af048460d891e87af10341cb84d3099e28a438286711cf60f5c60d869112bd10763bb852f004e105422982ee882b0e5c1f38d8f124a047c47d43e78a5a115a1d2c777090a149c290856306a6050c00d80211c7a10bc20d842d074a0ddc80e83e7097e247a1f3c4d309a23bcc38285ba874b050c29784d3004e134420b8ef30e0a0bac4b3905b023e23fa1a9c2250a42149c20e8353090a1db42b183a5271a262c4c8855d0e3222b445a884310ea10541f38143003600841bb901d1202083448e84bf845a11360528fd3011e040a106c5e1041a183220ac3e708a610ec48e89830bc227e21f3c69112b90e96293852106a61db42b187130286006c7d6875f089a0f9c38384cf074a09f42449327258a0f3c0c185b886a710743898225097e10544c28fad0e6e1d7c4cc856d091247b41a9456d899e1a8220ac4bf083a10544c8841d097e15b420ac713099e3eb43af84150d430fa48cc44158e263eb439b822509120d4c214841512bd0fa61de83e9264d15b620e83df0dd612fc112814309a61334268856d01e610ac7f1891d1de6122c170864b12e639c41ad89490526280c284940a8adb257421480f2897f10743bb84bf130a26449c683df0e3622b442188ab100a103426984d10ada1a8439289831de6)) (q (ReplayFast.packedGroup 6 0x8960f98237046a1c1c1a7828b09a613440a4826b1a261b9c38f8a3704ae19c411281430a5e006c0108527099e0dc43578665079e0a440c1808f066e277c4bf890f0d3e11ec03a850319450cde1f18b3b25d908de0a481f304d60d3c145822f044a134c2688237128a25544ac87071a2619c437383370d22255a19bc71f069e050c399894b066e1dbc1b88953128e157423d433788ee25141a784d3099e0df44a68e6f07be104434b9341093509ae0a184d3099a0de43b986ff05a2194211bc4cd004e006c1428b5704d508d61178149028614bc266802700360ab41428b5725161dca117c1f309a6133426882350dfe194413d8d13045e0d3c14586e70e92166c0f982350dfe134c2668149046e08bc267865104f619c4293852f02860dac35786650522344c268834f05161b9c399871f04ae0e8c0588337129625342b48948866f0cdc4d889a918da25da19bccb907b60ae43f087e31e6a205c46a88630ea10c464d889a913560c4449c422f8a42149c438822e86232aec7c3427d86b20d8c4bb427592a226a41ab897a845f052411b877503e6134c11a86ff099a194413d8311045d08de0f984d3046a1bfc266865104f6344c0588149028614bc290801b0042149c267876f06ee158c0628237264e1abc82d83111e5908de0a1837709a613441e283bd07921b9c80e84c30e9210fc8754235816205240a1852f004e1dcc3b88239046a2f047e94235828602c40a487730ee20ddc11a82390a42006c0108527099e19c4113808f264e21844388100846b0ef41e491e2844f050c29784d30a4e133c82d8faf0d5e50c2058c1f30292089c3b98771016208d40a1823904f612dc2538f950876009429684530312134c26682750ca108d63b984b7081a050c2978527046a192c33386a9197a4cec11b836c846b134c514825704fa1bcc0f881f707ae27720f8c691132902c60a482270ee21dcc0f984d30036344c05886d303e22d2451441f1871e050c11c852d08a64ef41a4823503e21bac37789cc816305241138773096e129c3b88143047207cc297852d09a6134401280b108a63e5421d81890e761b9c13ac6e90e0a07c411ac52d0a4217fc49791bd0bf507c621d845303e226244ca8983123a231c2f18a0c83e3114c012852d0a4217fc21d8189081a050c2669195115622b44028843046a04846c78451133a27340f883f924e908d648f89251262161c6b340b18292089c3b98771028608e420681f30a5a1484269801b046a28dc514870521fe10f42ff80b104ea482c2fd892f122e3c0448e427592ce2574090891884d7255c348894484c3050c30d92d4846b008401282752765089e0f984d3099a009c00d84cf0dfe19441218227069e0b4418a87e7051619c46899313066e39ba113c149046a1dd40f986ff09a6133432885210a4e21c4113424389a613441e383d11ec5089e30f80c50286148445f810122a60c6c16b8226846b1484293876f096e158c22a422f8286006c01088bf1b12487a113c45d27650876192820b807244ca0f9c52703e6148443841f3829208743ba81f304161c0426684d1044d087610e820b0286148400d86730cd2083c1f68379053e34a422a82df098608b47cf921e843b087438a8668843b08740f9820b03d71c0426984cd09a207aa10ec1f304161c040a184cd09a219cc043821d044f17bc2cd421d878e13442679314841705243b881430a5e1484013801b0c3e089c1058673018a22fc11a821d06262fb2113c1490ee508760a1801b00420314080808f07da130c694820e8437050c1f7901d08fe28b410e8595039d07ce0a489cf04c20894297852703e6086c8b983df08e2083c34b923d0d5e089c26b92c7115622b479a87f70eb21c7c3948231079a262417086fb12cd089e23883df1392231c4558f350eb2090c38f82e1046225ac4c6836108461bc210dc1f302921dbc29385210ac6050c297820f0d5e0dc422a905b0b75083e339922d0cd107ce3348261044a4b9c0a489cf0ee21dcc0a1867307da0de491686971a52478c20681f30d1a27220f9d2e7118e22ac4568f35108647d485b847d06e60ee47908fa0829308bc10d814904c2089411387130286134c26880210a4e133c33986691cf648b434b826b019e3e843b6875f22e60f7c237897d06b60a2c37686e703fa0814374820f1132021c2ad81f30201083e1078908846b08d4043810084d708bc30d8d730286086c33486730292089426785b7010e2dcc3dc9436845f052411385210a4e158c1178777093a16ea106c9d7121a274c49f83e5040e1e020a4c7130292089c1a984d309a208bc10d8669245a1d7c37386e90eee121429385210ac61274112837304d60e444eb890d13a64e942ae88b510ea0834495845307490e46346826b8436089c1b9871302920d4c26984d1045e19a4916875f0dce1c243bb84850a4e14842b1849d13ba276448889950c7e07dc08d840d074a24c2117c21b0ce5082e9438142829314bc01381f3224a05220f9c21b044e050c339837506e505261a4871302920efc0a1801b0042186c2d8861f018a09ac08041498eda086c11381430292186c2d885ab0c3e0314080807103e61a344ee89b312622744488920707be04c41058f0883e727644d789d7121a24ac1ef842b041640020bcc7451de105262d89291028608bc3b6821b044e) (q (ReplayFast.packedGroup 6 0x1dcc0a184cd01ce0ddc25b81d10d260892106c0b102f213340f586b91c9d07ae05884cd1c35060e26984cf1cf6234a096c0d9069903c606c85210a4e26dc1d2812d13821bbc0c1856307463eec07892570e662714548899a830703644db89c10dde04b41d281790e320e8c4558fbb1e6a1c7c0c192570e6627144cd827708ee25e438687588307270c44189c3025a184430f84d3099a194446780d9136e27040a1827b0502253c4c3866b0242269c1a9892281e326ec09683a502f20e8c7dd80d9136e02c42968521099a270c8b185dd01e23932096c9c10dd21c641d280d9136e04b436686d30286134c268874f0dfe3d8c11889bd130e048408f8923120e39cc3478964825b03644db81430a5a14844e19163025a10340c189870242047c2168923120e39cc4b241838306270a096c0b101b214b42909163138622b437489b70b1617744dd861f025a060e3838882825b270c06c89b70bc6248c4558805130e047c483873f02861a444b28e7306a6029422389a7039a266c2358f0281b3036409687010e0a220c4e1412d82f20e8c1d784cd09a23eec21c812c82f314842938870825b133426883d90dbe04b406c80b10a5e148426685270ac605e472680f11dfa1ad435d8e551c322fe438e833d1a9503c605884cd01e21ad472a41798e9203644e1852d0506134c26889c10eee1dc45708ef3130e23144cd412d875e02c42668527099e2ff47dd812d1c8e184495b87491c8a03c435a8e4a825b1334268843881b302c426784cd1c92148429380d90b62158c05884cd025a05e46058ef5078d05e633987050b62133c1d7852d09a61334013801b09a23eec0bc9327079e0ef41e49107030608340f5859b05061dc477982a70436114c1428a288437050c11980250436039c7aa42a7828608cc2908eb116f23eac06d821a841b0a9c0a1412d8a42149c06c85b10ac6050c04383c7075e02c426984cd025a141c106820f02f23eec78d870124821ddc119836718d505e60a184d309a2149c3af817901e1083605884d3099a1c143288fbb05a20f34773412d8a42149c06c85b10ac6050c04383c7075e02c426984cd025a3eec10683cd0ca20b44773420d8a42149c06c85b10ac6050c04383c7075e04b47dd84d309a2083c1e2875f02f31c747b1905b0ee904b62d881430e021c143bb823306e5036605881430a42009c00d85270772158c06c85b9025a1c0438287090b2a1ddc3b8820f0cd219cc92084850cbe23341bc82df04ae0a341ae835102f2265408d8930825b148429383b90ac603641e385b9075e07ac1d785210a4e158c1e38fbb099e134c26887770ee204b4779820f258a083433843c7816213342679445180108360a1837907da14bc01384d1099e16a41e7923481b30ee426984cd004216e479280d90ca20ebc26884cf041e04b42d483c703d504b626884cf01e22c647dd40d98036008404783b901b20b2c16e85b900e21b4c37487010e0a1ddc3b88669090a3a0c9d7812d041a157434689d4879b14bc293875f0cce1aa21e2c20f01e31d7c3b840d9899a148429383b90ac602c400d8021011e0ebc0a1852f078a039407880d919ee385c6a4803500b6152c95c86b70f22394474988291d360c7c88943c589a600841b987051e4a28a21b9c4cd016230040f580b1099a372c600852109a60dcc1b38e4d0b2a4f945e68777145a0d721b3c3730286174c0d3877706a60d9a1dcc0b1099a134430f86110c36166c38087050772393c00d8021011e050c26684d10b361c04382837306ea02c426683c38d76386a1dcc0b1099a0ee42838c9a877302c42668dcb192e05441a843b390c204021d7c4cd09a21b2c2cd83a5099a133c0588bff0e261c5438b81430c22169c3b88e2f13fe1d4c11984ed17d606945c8435186a224421d2c0b10a5e133429387150e2648f44df89c50d3630321d1c0b1099a300435d8a528723150c7f591b709e50e3e18e848686db2734348896686bb050c116801b06ee114c0528fd325190d4e22993ea86a31a344864349877e3f9a130c92f1242247413081f6857b404c15e836112990cde48b835912350c4626684d12022166c1308310857b0d741a8897684e717cc22f885c84d7134c19b426184c22474209898284c31094207891e847309cc4d8415987ba1edc097830102b24e2479887b4846f2f44a03423593660d8c4ab4227844e26cc20a8984844f089c4ca842312dd089e21491f0844b24c4348891883e725244a88121122d052620481ce816305240a1801b004202c411282350ce207cc3b987710472089c0478260845f245c1b1892083e708bc013852f046a344c0f986ff09a6134400d823716922eda11bc235099a2d5a11ac2bd05ba050c0438225016207cc0a484d1099e08dc11a826b0e0a0f2c5f3423783e6134c11b8337899a3a6215ec23703e6089405881490286134c26690f71d3209ae3b9877107da478a11bc225045e02c40f981490c960b5c16a8235046e1dd430f8260846f050c29085270ede158c062921f075e040211ac1430ee61dc48f183c3145908961a7828b045e07cc0a484d309a2133c1358237046a1c1c51b8d130ce2095c373871f044a1dcc1be87331cde1a5c19b83e3057a1e0c3f492ed06920ecc4da897119762b8a1a4c3e325da0ecc709433793be26c44b689a1197210443ac8f3715c5) (ReplayFast.packedGroup 6 0x5260538b990292432a1b4c36f0632348c1b48dce86df03cc86982451b9e0c0c283863f073a3af21b6c71526e903568c880150ab2035455080ad0a4a48f21b5c6b51bc90da6283936f0c7e198c40e82ad06cf3a4c585435d90521e2c1a9d20f1a8a01e21a8d3850ca63b1a1a6c097006201542a18507098e212c424884d1d2620a43c58e9b233e4e14907807b053211e409a82b50fae200c3e388890caa189c40085c303bd0d267bc82bc866f0154749882924c635c49c243118d6a0af46d891fb1bc90af635d8dbc8553193455f42a7860a0a8e89090c1004d0a3681686d8850706d481c427d8036012481a853d067a156413e4281865a0dbc993427d8a6609de29e804921961cd4357421f8b76087c2dc42758b8635ba139c1d1250109ae06d8a9d18e9098607d89e8848706e420093d284731a9c998423587160e343bc4231813a03cc3ca839d1b5e08be3d69404844f3cac6a642258b9e3f5210fc7051ff1086e8328f6123e639e433385ad20bd083e2e188a6841b034c51d420185da07ce20490ca83e30e74a028a6083d700cc26e412b9c36049e0628d3c800704ac0018126832b016c2a590e1000645320c1c651072614ec83185c70b2217e20bcc01b05460aa40144143806a35b4051412d83224434896411d80c6155427d40f1880206e406cd3b705e102c62209356804f4e1464f8f7c804b0c0c079402183520c1c050401b81e205e4058812d0c3e00942d785271ae6008400d80cf004e03640a184cd1936456c07383c2804f02c42668e4e803704b401284d1099e02c42d483cb077e35cc38b81790746187c0a184cd00360dbc0138071020242e477340d98162133426785071c91009e06c80f1025a00942d78027030622cc41b80b1023a143a0c1c8c70e160f94484411d81b205e4096861f004a16bc013801b02860dbc0ca8d730c22047448488fd118e22ac79a8183120a23f410088fb028607ac1b088ff014a4fac6e181cc83071dbc3b6891112261c8423e86b50eb1047606c8179025a187c012801b02860dbc0ca8d730c22047449e81ff040a24944d483530ede0db208ec12d004a006c0a18d730c22047408f8183122a24d499c88d1127e1a3c4994183825a187c30884d1099e00942d4801b02860dbc0bc8195030608144908985267223444d7868f12c5060e1e5876f0692060c48e8f95282d060e0a18353089e07c44ae401b89a2133c09680250b520f3c6b985af0e2e05e41d1861f00360084047932706660f2c1df814321720402013c4d1099e04b401285a91ae616bc0bc861f01b225040c18027121e272c0a1836f032a07fc102892f13620d24227811f1321065605884cd1b96062635d8db4830704b401285af121e02c46b9894102f2050c29784cd0a4e009c0c1820513621db41bc86af1dcd060e058812d0c3e13346e74027825a03c401285af121e02c4266801b0042023c4aa80751935009609680b1041a1db43b480d90b6e05e41d186110c3e03c40a1852f004e008429381952482083c0c1821b0ce607cc01280a501f6033c80c8222804b0d3c058876d0ed2184430f81430a5a134c26684d10042149c012830d01f6033c11181891de61c1c349891d126224844978369123507ce0a1810303e6029411a82750bc608ba10dc1430a5e14b40108527004a0dd40818101014a033c5b982230d5a44140c44183841e083406c85b70286134c2678e7b03060dac338866904f6115a107c0f102f204b40588195041a1db43b480d90b6e050c26984cd09a2133c65e8e7b030619c4334848907e20dbc11382df1ad2192c779846283e702c426684cf190e385c2838e14832b04b4106876d01b216dc0a184d3099e021c3388e7b032a07cc3f382bd03d507ce0a180d90b6e021c339816703e61c1c14083a883e7065426784d3041a050c06c85b7010e19c473d8071025a02c43b687690c22187c0bc84cd0436370c0f981eb01ce1a4c0e6820f122d07ce0a18527069e09f437a80a503e5086e10680d90b6e057c09680b10e2605e41d1861f099a12448bb81f927fe036c7734195899e134c106814301b216dc04386711cf602c4339815f00e204b43b486110c3e14b42668025277232f442e81f3041e1a4c0ca8fd70312061424581f8841f0cdc498892f2526280a106c0d90b6e050c10780871a2603642db820f02ce050c043820d02f20e8c09686110c3e134c2688f630ce62b24058876f028614b426680250dfe09ac8088257276609cc0c4819504c1083e26784cd02f203c409680b1041a1dbc06c85b70746184430f81430a5a009c00d821b1ad2087c1df813915920894139932f20221bfc1078673051a40ec9954225816214b42668025047206140ca8921122a249c5c98924843f03c426784cd02f202c4096861f074603642db820d043635a43b78611028614bc013801b0a4e05a495083bd07d619cc993826b0dfe1abc142821f04e60c4210dc4d309a23d8c12183c102d1083606c85b702f20e8c096861f028614bc2968521004e006c3b9820d04360de408192a126560f441a4831b22a610f4227873b240a0a3210dc4cf02f2083406c85b70ee60fbc096861f0436503c993421b828614bc29386af06e20eca106c77301b216dc0bc83a30286006c01080871a2619c4106865f1a524de2106c0b1025a184430f84cd0436083472b421b8162)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c2068c03f050209dc068853d029218147e582910c6a0f34928857f0c0a3e9c0798025035a0e9497443cd8d76279c69e40d18a7a052430282910d7645fc693403f82920a0413b80d10d760f3401f84511f4e03cc18187450c0a386c16d845488a30524068805b016e18146be82db08a2361c181874508ab039c22a44518292016c05b804101ce0b6c5b580a706f64d321e6ca551bd2016c05b8d7505b6039c5d78041014e0c341e640d18d76034422841bd81ce06f222ac30d142a283c3b7838488a7036c70d40d186d603441b58d3701ce0b6c35a8b391a9d034606880db00ba1ad47a98e1c86d718fc1b5445194aa34ac06d8de8889f3e9c6a0444d8c0a0934896918d27e50e4692992e0837b0c640de89f6807f016c302850306d600fc90a87a70722212c42481d7103e3a4c41484d91d3649f459b93548523494429e8fcb0082034402e8fd70116199c14842ed83e21102140c27702920bb414044478d7610e2176c2ed0a7a45fc21444419f4e03ca176c6bb05da1ad421c8e1916aa395221cc6b50a86140c9b7881d1d2620a48cf8e9b00ae180493e81d9053239dc8ee87ec883b0ab43f342ed9bde039c16d830d18d21ad470641f180760bd40f8428184ee029c140853d22fe1aec1768d3a866f003c53042ed81b62f6c35a813b1c550a06729855b16ce357a13bc149083a0cdc13b843919360bb435a80a70d760a0429e8049165208046464281809214f45968281191d0dbe5be81bd02023b6a176c05b016e0bb435a8c648627012429e90cb24a21a1412a42ed809214f402d80b705da1aec62f81cf23050bb658380490a7a02cc053855b06263b3c1b7810085030c3485790cb0d0a102414082ec84031a041868333040110e602d935887b70f6c750847283ff2e6c4248e931d3620a49c282990e1e141c2a1920f109a1e2c4258f992382075c0ec805b012e181426380312476452411a82b503fe457213bc149066e107415584390d6a1aec220827718ad110e19e836c8883323c7bc8c5884ef14f405385590d020d1c3598276887f1c3c38884ee84ef09dc1f544398872314221dcfa7192110e67bc84318d76321a217c57f25d110ae20080f2866f10740a4842b066e32aa0f8c1a503e10cde02d80a70a0e1ad47348e530a7a012461990cb0ebe3a0419b8786885b141c02d8031012e150c2638849109a3a4c41482350f163a6c02b92cf270a483c91d870f05320ad4401888910be167c363857317ea1952215c42d085110760a48a55029210ac2168e0b083a3fac31f8cab235e081c515442d9ef2357a215ca5508531aec714441d9096207c9b743f98ab603141fbc6bb1a750f26223837c86ef005c8d8436b8a06485401f8f40857f00c415ec151172d0aae283805517de2e6a148c5b10b5a28fa09dc04101a204ea135c099236905260a48dd683130c543f34149857a09ac8fd82bd04d606241bb82db1a26036c02283f706d605240538f2b006a0a446d882ab013e1e447498799101e1f7c6648d231d363784339863501e61d141ce82be85230bcc1828307100e40ec1488da8855750a4a16801f094a0aaa1e2c1cd04c10d261ce8745065727ec78e89ec85230ff400f83f884d70af40c49073031210742148095057a0b6c02281490ab609ac1a78543098e029c1a4805b1a3600dc8f387910f2a3a4c41482350f5a467c74d8479078a1ad45d18ba10ce24c9c3298291077a0f240bc84f7065648cc08281350fda052c3eb81b10736048a1e2cf2b07890d9e1b3879088530dac35a8cd4884f0b6c196902a88470b6c3f3441d829218b220dc5c707d5006e00d8ff28833006c872441780362a4a209c01b1505104600d916a87d7006c7c94271803609c21c5c01b0a6509b600d826c8053006c01442a58c9a10c2058c64d0cfa0b5c1a1939f1f963d1c15291590a4614949ab80b107d6116c82790fd0eca1cea0c4c3f708220fdc0c48dcf0ab6140c062887b08260bfc68c8da711520e2c20ac681257e35b2209c55b018a359435d8d1887170bfc1c541898312104652c8dce831306242ad80c50d7603cc68c83071ac9100e18380f287f30b6c81d801905550fde1b58cd287cf207c21043e3860203ca1ecc31913ee0b3c3d284431f450f5e16d83cc857f001415f843687a30ebc50d42a7854e286a1dcc24514c10dae1b583b906ee2d2c15e43cd9d4e0234048908326850f1e167907507090f1635a8de2878347ec63343b9857a039c1bb43b3a7ca493c3a48f1b0bf10ebe1d592f70b2a16ea1d4c01b008206fc99085cb05ca3fcc9f48ee5080a007481882aa874b21b443487df0f5a1d321d1c8491d264c2a1c6d1770b710e2e35a8dbe86ef05246394373867a15640668f71003e492c0328e6d23760e0a1b8c8690f5a000a188c31326210a9e2cb83aa82930c446eb80550a0e05241538cd286a32124414835086931ad46924149857a0dac0a48dd706220d241b4c31914a249521a4c03100aa131c18690d30666201c1228019264235bc44a80990d56194c9c28cf11055052615e836b062200c46eb834906d2052418c8b7d1e9635bc04c90d3100e091421e942d055a042483d434d80620154263834c86df432c201880682930da4024853d0a0e03cc181830d100e460c0a4874506dd0d36424823506990dbe0538b9d21961ccc56e434d90920d34414870f2709) (ReplayFast.packedGroup 6 0x49442cb840d073a0eac1538a8b014a0c0c566442d9be210b4079843183864a0a216c03b03360424206839d054e49442bf859702520eac3d48a8b105208a4854927c88330e7407943d18756165c38384e8854f0a9c928437f813613ac00d837f07a20fe607583171c110f461e8842886ff0f446d083d106fe1ad4214834f14a60fe420c8d311c1a2efc7e4441980aa00f4084809903fa131c9b7881d104e2084414878f109a3fac9c2807b0ef20a5412486550c12221a1fcc0eb07f2036c16d8b391ac10fe65918cad1f9231521bfc6b507a210a401e8109069e382c0eec05b0132131c9b7881d1d2620a43bc919f1d361804124824703ba0dfa1e8c1fd0a86131c520881d10423a4c414884d0d6a1aec1e88feb14a6180c6c181df0982169c68a8fc91b49077e8cf8e9b0c0249f423c8299026a077c8ee87c687a3161c04c85c3219e066c344868721cd0e8e04c8543098e4dbc40e8e9310521ff48cf8e9b0c0219e40ee829906ff39dc3f7865486d713043dd4341a0920af627582a9813600aa148d1fb1ca90a362818507193106f63019368824f3edc7de40d5808e4c8c05f906f055102fe9918047017e0b4483c8fa30c9619141d383bd0cca19c205fc0470a7e156c06a810124f102de281850718a1006e01580bf003607bc05b91fb014e0b5c32693ab0162156c07f864d1e8e0b5c021805d052102de0f78149016e00ac05f801b024e485435d91fb19c1049e8fd81270a0633ea093c1270166156c07f88491d26150c02b882905ae181493e8091146628142d88a3510aa28c2093d1fb024e06f20ffc51f0a4a44ba0f7c149016e00ac05f801b03de2e6c90a8c410c9a1aec8918c3e83df00ac05f91fb005602fc00d81ef0d7630fa0f7c84d0f164c040a441278ab6031415e40b7805602fc686801ba3f6049c0a481ff051a0b5c7c2805b016e011c35d930b1d26212490a8d7d17963e9c1278fb90d02400c7d18f5b00360d041a284090e0e07bc33887570d4e1dca146c55b051a0e8c5cd9215086107fe8fd8f85024e052452a86bb205a34da093c14903fe3e1402380a706d60b5c21480e7024e3b3419d851f0a4a48f49a6436ba3f61a5c35d8e19089a322a0ffcf8523f60fe48168d4a824f0b5c18b80e706fd02fe015814903fe02fc1e8836b024e1ae48398ce8824f0524015804b0556193462482d71e8e41cc2ad80ff024e02421e8c36b0d6a295467e436b8d6a343a0deca55196502fe0a48f850d6a0dac02d83a9016e0f4452a8d93017e387418b80e7037902fe1a780be87a3016c52a935919390ea635a8e6886d70dac35a8a551a9d0dae35a8d60837b06f41e341ff8056156c0ff8d1100ce4f7215ec6bb19c10a460938f6483ff05241488f850ab60aac15e806703fe0f0a15ec55b1cae2d9c65742919f0a156c734806701a9049e7ae93571fc103562ad93f6817f1aec70e403f8ab20faa015c149007e02fc06a812719ba0a440a4803f017e049c2ad8cfb0a76164c79580fb09c600ac62385070d760af43018ce904ce0f4407943698c22427c172c6d10b2a4a6a148c1490ab2029c67d853b1e564b04321864905222c0420d42918a76164c271802b0ab20af43018cdb0835049e66e86bb024e10e465a4127a6de209c3c7855b16ce4c0462340d5817e00fc0a480d50d6a150c66f8cfd0b263cac624850700aa00c40a892ff172e1e1c3018829214a483a06ac0d50d6a111c66f40d58d6a156c66f8cb726de2d9c413845d189102fe01f80bf06d503462e583ea817f052409382910a7e03540df85cb182e02fc0a48127052203542e581bf0a7e034405385cb037e45f40598c091936010442983a905ca106495240d18a86141c216855f01e6180c8a28151034a0e742fc87890afe034206ad17d029203541b483c281ab14fc1e1845b22fe326a05fc149014e049c148917d017e30246a6813b193502fe35d8e1b1a9a035405f831908b502fe05f919088b701546c880f325fe1eac769445185b62d5a148c45b024f049c22381270d2e14fc22682911905049e2ad84510d76049c77787cb1ef2315a22ec78f260111462ad92291a650f461ce83d083e31eb43ed81f086d700fc1b586b508a1116e8be8df888a345f472b436b807e05241b586b5088e383a226c05b0a063a040a887890f0e49ac40f8c5d24890dae35a853f0ab60dac35d94091dde45fc9148c5886d7156c9148d3484ef0a642b788850ca907fe03380c481a301fc001403f829209dc068803f089a337422d845102920dac7218cfb014e07fc62382db1a26181407983030e8a06b433986350c924b8484e879f074a40440e883ab073a2a3a228c05b08a1116e01f93dc88ab0c74012937c88a302dc662444d807e0a02213c6350b690ee6185840125c90e968cf8e9b03a60c7c1a8cf0d031509de01f827719690afe1858427259909de13b803f0d76036c67442818d6a344213bc14901a2181401f8277187a0afc65842778292034401f82770d760d441408c4686a3181461f82bf19ad0a062ac8351173509de302855b04ee019c62482bf19bd09de35d8cea81a3343401fc14904ee0a0401f80d1074a14f43028041014e3f2c92886350c9215fc22686bb22fe3e9c01280f30e8a06b4974909d10da1e7c3ef8e9b063e2f8c865858f07724752226c44d13ce0f3635d8d82874b14f4148c6bb22fe)) (q (ReplayFast.packedGroup 6 0xfc8288028807f00fc28186bb1c3602a68be8028807f00a40b980b70d7600fc054926703fd02a60728029015241142758149007e00a406a82bc807f05cc014803f24ce02dc35d84eb20922d3404d802b0cfa4c1a01fc03f01cb156c05b812a807f00a40b981bf1db6172c29f855b01ca00fc08040e5805203940b940b7805205cc0df853f1f7a00a41a080b6815300a40b981bf0b9602a2072c1bf20e102de014853f02e606fc7de80b70d7613ac04d802b03fa00a40b981bf0b9605ac29f86130bf215fc35a8e1b0326207492240b7805205cc0df85cb016602a62ad8edb20da0402037c113030900a603780290152026c275801b23363e14146406f8152026c275811500de006c057c0eb036e43ba037c4290053026c275801b0052466c054402980de02a404d84eb03de13ac07590ef036e00a2037c09b09d607bc03780af02a901be05780a900de08cc0db854300b602dc756879f0d76207c5208e1a816f0c7c09340af9f0a02a605780b70152140c275809b0036141c1bf8c98816f026c275801b216610a4057c09b09d602a400d80e5216603ac2818507098e101c97183190386006402080af0a4a10ec63080990b863de486c82ef016e32741fa84610f8a423221dc5070a064b8c020840d0875101e81f840688730c344f1434983660d22203c0eb0a06141c2ad84eb18f635a41ce83030e8a0c3422d43f78eae130439782b0879b0e7496f89ec81cb026c275801b01ca0dfe8b082a782c6017c875931f214d039607280a902ab141c2818c9a81cb0dfc04d84eb0152006c0aa85070d762c3c072853d00920cd45a68163216a458453590cb04421ad4a0d82dd00be101c1538d3e86ff016c054809b09d6006c0aa85070a86131c35d8b0f0a7a45040e180f30e8a039404b818d167a49442bf804906fe170c2f5855d10ca17947498e910cea3ab4846831f07ea0bc400f916086ff2d94535816321960884a0d840705e2187c8d442a7a4c20bc20aac0a90a0e4f8a054c155015205cc04d84eb003607a40db82a70d6a43646b042a7815205cc04d84eb003607a41fb815586fe0a9c0aa80a902e6026c275801b036e4db40758173036e07a41e6936f104e20843c7884d1fd6180c8e1814b17f6315a1e6c17303d203ac0db844f060606cc979437f815205cc04d84eb003607a469942a782aa02a4119c55b02550556054809b09d6055400d41ff8d6a34fa0aac17303d206dc76d80eb02aa05cc7d380f303660a9a0aac6bb1a4d02a604d84eb003605cc0db8155046607fc05486b526da32b2054c15502e600bc05441ff846605cc0aa81fd02d60dfc1e684390d6a07fa21cc6b502e606dc0758edb26da32721e6c15504660dfc35a941c86ff05cc0db80eb1db607f40b5837f006205cc054c543036e03ac186915f0152148c00b818503a62b54156884e86ff0dfc35a83cc86ff1ad46fd423382e606dc86c815483ff0cac9b7415583fa05cc0b581ff0d7608cc0aa837f0d6a38741e6ca410657064c40e41559c521a5c70d8be117ba0552119c6bb1fb605cc0db8edb009214f435d8a5303fe13ac1958bdb2196187c119432b8d2e05cc0db8edb009214f452981fd012e150c2758df1069a157c3018be3219608ce36e85cf0ebe1dd40f1823316d90aa620483a483ff05cc35d81ff167a32320ffcfdb1c5205cc0db8df11f4e03cc3a281ff073a06cc64380e5065507fe0b98c8d148248ac0ff881c852f1e1c0c9ce931052077a0b9c297008e045429f84eb02e63b347bf8192852f13ac154817320a604520b9c3cd02e6111c15e825700aa0264263810925fe00bc35a87890f0e004c4149385052e18a421c417382e6111c0fe81150a7e0af476680e723f613ac06a417382e61aec22e8fda857b07f415e445d991a482469e4173888e07f435d81150a7e026c275912d0f4220b401586010d6a194c0b98ecd0327039c8fd80d482e707f4275809b03aa00ac991912d0f3e1ef40798193021205cc1fa845d191e0b5c338445d8d02400a223c1150a7e13ac0a481c5183e04548be855b088e04ae35d812a889b034c9884447888e156c22e8ee708ba11340178109022a13ac0a481c50d7614fc35a81dd1f7a37ca22ec11509d605240e286bb14a614fc22e861317c619f41d9445d8d2e113401781090d76386c0ee8df0889b0454275814920924f8a223d17d022b026c275801b022a42cc037842886ff1ad4715420d8d76322a08ac37f1ca601be04d84eb003601bc859820c80df026c275801b06fe3644106837f09d6111c014c0eb1d9a14942058317008e3de4127907d090e0cb436e86cd05a23e8c7a183a7077e0454014939f00dd111e81f819b0212170c263844d00aa00bc1868f79088e117435a8d4e88bb131c2e181090336111c075845d25c6070c00c915f0a4a38e4177831f07ea3a6c747908c88bb1ad471a8dfb06061d141ce845b940e3c7450a444d833604242e1834f14a6131c63d8b1700761ad464e8fc918a2016c186844786661a0471c420d841a0dfc04d84eb00361aec223810903363e142e185430d6a466c70e8c8700aa40b434090bb1a6d111e7c28d7c88731f4c4448654885b18140a442f5807606cc17a839d22de0bd41ce90c4841b0dfc04d84eb00361aec70d8d830a7a10b421c8d2701a6083435a93111be510e6216819b054e03cc1068d3c854f) (q (ReplayFast.packedGroup 6 0x45473440d982aa056401f801b09d6052401b809f0f223a4c74d831f00b60a5c340903f006e027c1a7839301b20c2c25a9429285a09141568e890c6a426c594825481b31e44414903f069e0e4c2a18b2909823ddc15880d907ee1d8c0ae86ff17050a5e81f8fc682b3055400d834f025e05620cfd16d206e067c14b412f8a0e04ba0acc01b02aa00fc0ac4267880a07fe2ce90aa82b3394c01b84eb060a05640a481ab0c0a453415e8c9b05b636443398e430c6a4ed407941cb81be4874079415582aa072c01f8267003607fc1a98037035618148e6879103fa0d742a186b30ab20cf438e80db069e0e4c04a84c706e6496c76390fd066a19cc31a830521ea1a243a287fd1926390c9e6435d8ab6019c06d8cae86a7006c06d8caa866b0dd4333909a84cf006c01f81cb03fe357c35a8c5705b606ac3028d6306660c14339863521ea1d1493680f283ff13ac0ff8148844f130488441ff8a020d3c1c9903f0d6a0a8c65741cb807e006c0e581ff18f2394a0ffd3731a99072e00d84eb02920c1481f81cb00aa141c01b8543013e1e44414912125760ab432986b503fe3b1c2ac8d4c83ff353c06f86e283970d3c5298c51162e1ad40ff403f860a00dc04f879110523a4c01f801b0052089c19a805b233e074c29d859309c6006400b92c10c86029c2a1861119b6099c2dd85b30766072c2ce813d155a13dc7368b80866b14ec2c992c10c86192431a8f2b006e027c3cc8891014e150c1ae8f3d0c06336c2e385f70e7a0d4c19a8c570ab22c4c34a43538f2a1e2c3c8882900aa0d4a1aec593258218d47958507066a14ec2c992c10c86192479580a70c22336c07e8c5686831a948ff4335806e027c3ca87ad09d6052435a861104ce16ec64a814b1b5e003c9394227806e027c3c88829007e13ac0a4801b0a86089c02d851d1936184416d86730ce2427c329870505df429427b42bd8d6a395a113c03f09d6052400d92fb1936036c11342478da24a6a0acd03f193500fe01f801b048e0562154c39d035e000a0acc01b007e05641a782a9193604be182805b006e0254263809f111e44843c88445056a0abc7498829046a3a6c8cf860108f204bc387904c85530c1400d8037013e1e447498e9b063e42820acc24702b10a861a78a5305b601146898b1a848f0d3c52980370c264b042c986490c86336c2e3906d031a071c04e87990f221f7c7498e9b063e0f8c31a84c121d608a41c182ad083200120acc50723ce1e643c887950fbe203c74987ad233e40fc1828b1503fa00dc7bb87550e7a32445ab839d035e0ab421b8263001e091c0ac8122807f00fc00d834f14a60a84151c33d06da3f22150c61301be13041589107091e124424593ce83ff3f2464e418380aa184c2a192c10b2619243218cdb0b8e41b40c690890f220d743ca403f803640fc01f81ff00aa184c01b834f09823ddc2d38acb0e92353430992c10b26190c0c1911721d507fe01b8c510b264d748f38c4b0f2a35b408487ad0eaa43ac627814b249900fe283801b007e006c2ae80df069e294c30984c11eee1d542d38acb056228bc1d58a431f9244149988a17143a0f7c2fa8a26807f15741a78a53207e184c6288b030a764b042c9864307661d5487583af189e08a498e401b8d76006c01f4173898e05ca00dc01b0d7637c20f7d2650f2a208421086350f2220a451e93c32575006e00d850310f506f60d1814880371aec00d8fda82e71ff44148698825700a465a4103808a14ec2ac84e309ca16643218c2080370f0c054801b02e61aec29d859309c6005479580290ab613ac095814902063d4c97d8c4c82572f7c2c992c10c8619243098cdb0b8e3ccc0e38de7025608a487541738152006c35d8e2909d605cc0de81491a7a01749ff804517be2f8c81a887726f240c480a81d303da083c6c141bd866a34f20b9c4eb037a05240b98c79191906f66f8803723ce1e443ca88290f1632342a1850700aa2c820b9cdef1916055618281018a0e015415140fd8ab2106a01fc02919d1006e01f801b1e560f0a01fc01b007e1aec70d92c10c92190c5ef855b005202cc07e84eb02020c14095814905423232095c5930c26336c2e3906d038e0c74505410197be016c2758c7717522eac5d292490a0e171c6f3914314e2052201fc029003613ac01586130d762f7c6708b310a76164c960935d0c92190c27185c7003241b42fb81c70e921a041c7401b88521aec054801b1c3637c48f387911d26150c02d8ead063e20a402280b30052156c2758127029203fc0ca81ab08aa360c8f387911d262f7c0808401074a2f8c01f41278c3e058c71780d8822b167492d810121fa3d1c97092ab20c5044e2e1817702120fd474241018b9e0aa206cc4eb214e43ac2ce857709ee194c35586690ebe2c64831406f81b2102487e804509c63d1c291806f20c502de1ac910e8037006c05b93e281ab472c05fd0fd0b7502de0c68507015245b48608ec08037156c01480b301fa006c9f1403f8a46432a00dc54309d6141c01f81fd0036474469786bb060a37ba01fc4eb0292141c2a1802f01521aec05b8305007e479a05bcdef17522e949088793017102a601493dc807f3cf43c981bc805313ac014853f007e02a405b80471d9a3dfc07391fb017d02de04d84eb01aa02da072ca5123050356014809b09d6071401540b78056) (ReplayFast.packedGroup 6 0xf4a106cffd1c7907760ee8eca83df07bc1ad835914c907be531836314f9077e38b93c682f305e471e41dd89221234357419d8e023be20bcc19d02f2341a0e5ce4301e506f6408806b1cda49620d4c2ad00ed067e2bf819e83370e740d7819a83430cec2548380833f0e7476e8daf045e1e520cdd16f0251065e7a18f24832b006c05b8ddc832714140f74179834233020b9c03524bd05be2c18589108904c62829396816f006c8968d9c807f1b74366859a805701fc3ec82f4805306cc73140278066469c26d401b803600a481e803f00561aec09880290036095c05b8179004e422435a90730806105471540b7803600a4839801b007e00ac35d813100aa141c2758d3b2286052405b90891efa35b43e18402816f006c014864d007e00ac02a85070a8602da098c02b0a0e150c01f80550052006c3269211016f1e443ca88290f163d7c95d402b803600a483980b6805313ac01580290a0e00fc0988f7d060e05bc0b98543005a42242af8d211a860522098c03f00521aec01680550a0e006c12b85430f221e54414878b241e4aec7b680790d6a0f8414a813105721f8443f8eeb23b505be2ad803f00521aec0b7801b1efa0c1c35a819323f6395a0c9cd3701e609fc7734179807e00b402a8507012a006c12b8543098e1e443ca87931d2620a411a878b1d3610fc7b68359017105ce01f8f7d005a015428380950036095c2a184c7109221347498829046a1e2c21f921682df00fc01485430a0e00ac27592f502921d5420181ee82c70c7c5c74111a7e235b206cc4b5049e0cc49c08c2d058641fc166852b220500a60148c9b007e296405bc02927c500ae01580d9016e394c35d803f14b2141c00d825717b22f5c6b280b90d1e0f9a05bc03f005603640d88507007e42240b180b722d90366014803f01b2326414682790052083206cc02b0052326c01f88a901b23a4c8cf81d31ada13ac62d8149036a006ca1280f281b3140c01f881d10924b0c2ef8fea8057006c119811101b2352c015811101b2352c2ad82330036019c14840d9807e0364119834f0362058e01f802d00aa141c04a801b04ae150c84487910f2a20a43c5920f25763db403c829507c204c415c87e110fe3bac2cf86c70b7e05cc32a40d981b204461198a59007d036664d802981b200a400d84eb06120b3c02191fb25de3ec432583e9074d036601484eb0326036400d8029062a00fc16783671e9d036600d802920e6006c0148315069e292401f8a5901b60b3c0218b510fce093c9779381159e405c7d8832d0c8a192c82783d30dce0444208402180421e5c76183070c0a0362014c029003604be32687be811305e43324029807e006c2758195011200a45ef8bcb036235b40d781a302de3862014c0890052065401f801b09d60bfc0de82d7036235b40d78f290f223a4c8cf81d3284a38c40b18377208102260148195007e13ac2818d65037a07f40cb86b50d1e0cac21040298336065401f801b0052067c0448b51169e35b40d7812f1a81067e0ca803f09d606f2014c03f003600a434980890362352a0cdc195007e006c2ad84eb018a1aec5ef8b4d036235b40d781a302de34ea0cac1950d76386c01f801b05ae3fbc8a341958a060f0a0c9d03f029105be079812f029105560d581a91c8104be9d182d70086058c792923300c212c41d083f2820341d4a0c40a98e92458a047c405269900fe054801b23f600fa037c04305ae058c153808e807f1ad40148d1080570b44616401b805200fc66e806f09d600fc01581fd00360d3c080812f0d6a00c42838ebf103a3a4c414919f03be0e8c0b781dc825f040404b806f0062015428384eb007e00ac0fe801b0052150c0978cfb1a1a2d0435a8d11069a157c30184c11eee0ac439e875f02aa1e243c38f991052064c907819b0b8616742f5857f0b6505561a78a5300f201ec0a582ad21d64324339412f807e00a467d801b005200fc0378507069e13ac0158a530982186456586190a762d0496085930eaa190c87580f307560e741d98229143504ae30c853b0376172c8ec85fd0b221d2492d86e68203006c275803f005600a435a812b069e294c5a08fc91a2101be00d84eb007e00ac014903f188d00fe01f8a59003500fe08092fb003600fc0808df9039604bc6418e0b032a35ec0d58bc500b607f40148543006a3d3c8a587910d6a074c7498e0f1d360c7c037412f9a66036c6414101807e04bc080801b069e294c275814904aa055428384eb0292025400d834f0a86131c01382f31c161ad40cf868b055a13041be831f1d361e7c74987931002212484485d90abd095681f8c8283973cac6414027805a141c02d8095098e3df401387910f261c3c11a80b88307190c0ac4101803613ac0a4803f207e320c08082f3060e072c6994159838e1b5a0aac507005a060a097c03f1bf1045638884f681b306ac3a292e9084e43d201fc01b069e0554097830502b2006c0aa803f01b2045401b914d03fa006c05980290ab6095407d8fc718c6390c07981d10691095612a860503560a5a037d25b069e0e4c02290351c860744037429785b619cc31a90f50e8a2c240794255806e45341a7839305b6344c02282210c0a06ac27586b51b4a0afc07986730e8a440208accab05b600dc04f87911d264534414834f0726016c2a18da1186619c432986b509ee)))) (q (q (ReplayFast.packedGroup 6 0x3cc8cb803a8227013c0a8803305663abc03b8e590f121e1c2aa88110f7a3a4c17385151b3902de71392391c9e00ac04780c51ab6480c72c854b00b602dc70382d726161e7c3d0881f105a184433986710c6a194c01e84dd020713dc2bf90a4816f480c727802b011e01047138ddd04ae0be431f932501e6125c308839d05ca427c1d582dd016e287c50c84c30ca218bc5e340b78c7e095c156932b000a16ec3ef857f104a4682047ce27018a356c68488bf00720bfc04f87950f161adc733808f194e013c30880b11cb2197492c8669055a18d403b90251191023e7138d5b1bba342401c809f0f223a4c3cc880f1856309c9018e59032a467c2e581d3074a3dac1fa840501e64dec24b843326661cf41ce86110eee381c9ff939f07de056a015ce272472389c72780c51ab6398c015808f016e30ac61381030226381c093c81124b20a7403584ad051e1d8c15841138aaa197412b84fd06a6496433490f72396436c8754103994e396475781131c0d02de7c7920306fd023e7c78e271c9e03146ad8ddd1cc600ac6158c27011e4b540818e07016e044e65380330d2e025c2628c251852396411b854b26161e7c3d0881f0f1620b42c284db09b248ec95d88010c76160433d86248207393c6538e2704ae3abc72c865d0aaa496427e866906a60b7c1f88e631c9e436c2c3815113c9023e6ad8e63240639640478e0726161e7c40f82d71cc6393c7f78386811f356c72c8ddd1c9e18fc02d854b0b0e0e1ca068825104636743ef87af05d900ae7278e271a1200e495c8795104200ac91c808f00df480c5b4806f0afe4684703402b9c4e48e46848e4f018a356c71382ff1856309c0158ca70c82381c0588e59016f19742aa881124b20d4c334806b0c96504c14740b18a96064a047d13f223218d486f8236805722fc0628d5b1c4e342401c92b90f223a4c17f8c2b184e480c72c820b032a0c7c0158e0700860b5c0478ff4805719046844029805245f4015403b914a3672015ce27207a381c91c802b1c4e342417f803b194e3f643cc87950fbe02c40938e5881631eb43c58037025e0c3c079403b806e14ec6158c27008a3f2c27186350c8619242bf85c702562a146b682308057389c684903d1c0e48e46ee913b0f2a1e2c0158d5b0076329c159804f261900ee6ee802b1ab644ec3c88e93006e14ec02280b71f96138c9bd80f30c6a067a015d13b0f2a1e2c6158c271cd639640818366805302c408980291f0a381a014ce27247210c407980291cc600ec653843101e639fc31a81f1009214f47138d5b05660bf43a2839d005600143cf87dd024e203472c843706b63a6a0f8c53d089900ee7c28b3d208e381c9288d9d278206340e1857f01e600ec084839d0e8a04ee09491750bd5044e7318e27022603cc3a282fd1c4e3e147038ddd1cc606b473f92510c6a15fc09d41139c4e398c08982a503e248e2152cca71bba356c1b78a771b3907c629e92510ab23e9c43083eb0ebe15e2089d2510afe3e1470382f90a7a3f2c31a8ddd022603cc3a281ad0277125c1ce843703e2202a089d2391856309c901813b1cb2356c2a5805b1f4e50346ce40b19cc6389c05892391c4e342417f835d1ab6044c6538fd9005a1e643c88795101e3a4c0938e59025e3a6c079831f0e8a06d47cd83f506b610ca093cc2b184e19742aa867f21a21aa43af86690b46418a089ce271a120d746ad82ff240639642a5805b0d02044c07981b501421e4474988291d360c7c0934113808a044c1528e068227016c26382ff012a00dc89d87911d263a6c8cf831f03a603c40898d9c86bb0bfc6158c271cd644dc72c8ca71fb200b43cc87950f2e1f7c3c587ad1d8604bc0798745036a0c3c703804b0c9a0d742f593c103ca40d4339887705aa0b0a1aec57f22d10c3e0168055056601dc0a590eb0afe066a097cc2b184e12e40978e070cfa442c8b4874b21f904be25c878b00aa30ac61382b300ee052c875910b0b1e496c7b140b19c4e1adc7318d091c4e377417f93290f2a1e2c6158c271cce04bc1878d5b01fe0d7432680b1194e00b4027837286bb389c6ee80f3092e398c68481ab05fe4ca43cc880f0e8a10dc1ce8e06861f389c6ee80f3092e398c68481ab05fe4ca43cc880f0e8a10cc1fa835d1fee3e34703412f9cce398c6848e271bba0bfc99487911d2606ac0978d5b016e329c1ba8e070d020c3c95f83c486eb013c3ca878b261d02de6139203008a396474d80b7063e10041d2852307221392097ce631bba0bfc99487950f1639ac72c835d1c0e19340978ca7005a01541b9c673055a3eca1aece6b1cb2398c6ee82ff26521e543c5835d06cf329c159805526190d762ac8c2b184e011402e868124b621841a388770d5a1d7c32f835d125a139a1aecc2b184e43f21abc54d230d0b36804802305990d4e2d184f8869b06e40c34349851e01941364343966a3e02166c6dd059905560aa93d0852f005c14b419d8e260672054c5c901510cee07383d8866b142433142c396220b0a195c09523890c562a7863085eb0d5c75a42cd8daa4752161c6b321710afe04b84608573301456c415b85ae010c919904f02b603fc1a142a78292374a14bc57b082616a214acd4d1b9e07546c842918aaa018c0ef84fd26f108be0ef822e851b155427e8255998608ba119c1cd087a4022117d151233a) (ReplayFast.packedGroup 6 0x3f405b81f50d6a3d446f241f581d600cc284830d095e29020f9c0eb0066142475f830d095d03f605b93d701fa006c9e28d0282cb2a640a440fd816e4f5c14040b781fa02dc70d40fd81fa02dc00d82831c4503f605b81651c5102de05b8c9b016e03f410040d981be036443e4173860e05ca07ec0b702ca0a0c65540b782ca02dc07e81f505f207cc00d8f791aa907ce529917d00363064024853d061a201c523814914ee07cc6ca41f5a78a03f207bc0490a7a155407b8e7f198607d207ec0b702ca03f415e4113a162000a07ec04922f60ea205bc0b7022603f41c8415d8ec639b48fd909e81fb294c0b280b7022639ac119853b067a4b041b680fc8227006c05b8a53075e085c05b816514a6057412681bd02920a4c2a385930a76006c960903d044e190c32484e31efa005c3cc8791101e3a4c5d68fdd230e0c7c0e9836d0b8e365c0d1916324ba402439e80f307ea044c21a424d837a08ce00d8e5c844f0c148fd8e00842f02dc10b83a281fb190c32480fc842f09341b340b7857a085c00d80b68447006c35a8e5e842f059410b413f9ed6216c197813e842f294c01d83a883f31c5c148413f827e07e20b2c1650327156c015416582ca064c100c01b1941064e1d98165032507d6323864f0449064e52986b5037a32ba0bfc1d5041d059635a8164818f037c5bf401d818e033400e929682fb03ac51d416582ca05fc0c9821702fa0e3c6f2419386fe05fe0b28e6b076605940bf801b14a60cf41b6827d1a0505fe1d9816502fa0524216801b14a6064c8e787971d8606ac01682dd02fe43e42f380f30e7a15fc25b87770ee61d8c100822303ea05142db42018ab20cf4067801f2851064e8e787970f9e064c19e91cf0f2a1e2c016809b0ab2174c067804d02a201dc1568559067a0db40678015206a1ab432c801d0e3a19cc87e92e122e20cf41b68559019e007400a84e309ce40d429186490c864b440c581850466199c1e4417d82fa080210fc01f018d0806840837e82fb294c1514165876605f410082ab043e34448398a531c1e48443cb8ec30f2a1e2c01681b1009e174c18284c10c3e3ddc15882270b4e1cf439783c302ca36942e193d90bd615fc875814b0aba223a1e1cf7709820ac43978ee30eae43ac324814b035306a4339416582ca3ae4291831286ff006c730421f8402294c0aec61f0982169c15887630ebe0dfc321821f02ba472c73693fc86ff1304158875f0ec6187c2d38b830cd2057432c8d6a8627005c86540d58ec61d7c06a42ab87660aac6b1417f860e05fa100c55b02fa03ec10083131bca0dfc6884313840205f42ad80fb14a6006c0de814906fe340a100ca5304010aae126829380363552126ca53037b1554661865d0cfe3c640de42019ac6006c1d38d5482fb42cc0be8a53049a29346f28a4d04020522126c24d1a4a1814017815124a215fc9f99175229d0936126814905563552126ca5304031554024865d198606f481a8f1882fb294c0be801b009214f42e982011b322dbc199830d23060c4c0e74201a78a36920bec53d040205246f2830d0d02201c072817d20d508060178a530c0a069c1558151049a11043a28201009e49442bf92e910320dc44328869092a0e74749878b24c601dc14987eb08e50806024853d1aae2d4c100424d82a2069c302802f1f0a0f143a2824d0a8e013c928857f25d220641b8886510d221bc24a839d1d261e2c3d687d100ae498c03b829317860f0a126c3d3073a09341b8c1a706e24ba21e9d3c51a690f165be80f287671ad41d943c3809e00bc0a8938f00ee0f6c10c43b39cae294c00d83af9c920e9e2aa8cc311250e960db90d88747006c9e28cf48723006c7358e48871f181463e437f8c0a05447ab849324221e543c587911d2600d40278bad23ee01da1bbc2d124b10dd63a2863f23420dd4412851b27d90dd643591a086cf006c681435d8036388c00d86b91cc10506460840502810d361ce81af02450c3e17f88c885f3006c72442ed85ae0c72173c68124de3e6a16ec5c31b2d0b162a38544854b1fc41b2429d833e2c3214bd1b30141056e876806302b50a4638a84fe8507294c01d423b868e3f144304231858a0a420fdc04303e30b5c821419f8eee12143b8415b82b6423c2d68fcb0a3e13ea01dc53b007506563bb82390ee9064e0e98e9c82ff06d4762828282cb079c1ff834c82b7475c28f80452432139a097c3bf02ca2db2058c70b232a231c1f28002811f1d843ba406f80460a5a015c06f005300a400d8e23011e34f40158e1b0162323435a8e2d0257197492c8669055a18d419a402b8036388c529802a824f05742d290a682270e7470040b78d6a3982058c01b1c4602a69018fda80571ad40158e2c811f006c711806910223f6a037c6bb005100ee30892c10b2645ec32186490152336c2be86e680572044868865d0aaa005438b85a30cd240d46fb90628053389c0148e4f018a00ac01d806f2472071429f8ff11c4e412465381c50c3230ac61382571d5e396432e8555102213f4338923705ce43dc25681fb047501be0628d5b1c4e30ac6138d0905fe1adc733806f194e023c70380b1024e3962047c2ff0072027c3ca88210c7e46840bf8c8480df0bfc01c809f0f2a2084037403b8056393c0628d5b1c4e377404780b725aa329c01d8e07022648e201dd323008e)) (q (ReplayFast.packedGroup 6 0x9ae135879f237d088e07382228313062422741c383860c648f444898d6e386a243cfa7088d121631f91a106061f220cdc30103350dd61818374844b1b741124315a8720c52053c611014d036652580d8831303d40c4448184a644e223fc5cd2555066e01a819a844b1b5411243158a7e0c5223ec4031ef90ee698b8531077111ce262854d012e19dc239447b8d6e36ea23cc6211fd111de35b83da85271adc1494473907a4682233c6b71b69119644890dc88c70c0476e87990f2a1f7c3d682a985522bc419bc337006d118635b8da6869b06bc13c80219dba44f40104037806e0d3222ec3070145116e28b8012875714fc1d587030e124fe222ac28b1665114e55c836315cd11462a786e4889f010416d844d9e1e4e6a0bcc2db01ea3c3c9bb401b803605e2106c01b0419111e00d93c0888b006c8ab44418036278221dc01b285510e600d937a8863006c5b8442d80362c72214c01b163d109e00d8b748837006c61144198036342a20ac01b184d104e00d8c288823006c6ef440b80362ed2203c01b17710ffe00d8cce87fb006c66043f7803630ba1f9c01b18550fae00d8b9487d3006c35e43e78036181a1f2c01b0c150f8e00d850c87c3006c28543df8036143a1edc01b1c490f6600d8bd287a7006c5e743c980362f521e3c01b1a0d0f1600d8e628787006c68443b3803637721d7c01b194d0ea600d8e4c874b006c72743a38036372a1c8c01b18050e3e00d8e5086ff006c733437d803632a21bdc01b1b710da600d8dda86cf006c6bc435d8036367219dc01b1b350cd600d8d7e862f006c72d42f980363962172c01b1bf90b7600d8cfe858b006c70f42bd80363052155c01b19490a8600d8c6e8527006c64442918036381a141c01b1bd90a0600d8c7e84fb006c6d6424d80363812119c01b19b1085e00d8bba83f3006c67b41f1803633920e5c01b1ab5065e00d8d588327006c69c41898a724d92091c6730c6a072a05bc1af004102a60ea914a80430e7401c80030246135c0078dae803702dc2ad80a900422d9c00d86b51f2d0526086802a8043156c0958021016e114c0108d4d01531aec2ad80a9005503f639e819e815302dc05480fd00c607e402181f1059e0c249778fb104fa4ee2054c0fd016e02a405b80fd032605249018189042e02dc16d80210ce618442288196842f1ad431f81cba27e39a20cbc771033e4d1a0c4c0b701fa480c35a8e0e829302dc07e920300420af207ec01b1c4603f405b82cf008647ec18492ef1f62192c32282cf0ce24c9c73780610312065a07ec55b005602dc16d819304661ad4126863f042e03f4010836881fb479c3c9884b0f2e3b0c3c88e911d260c14086814904f2006c2a3855d1cba06ac73a80fd0396365a10bc0b705b6008484f82170c220b92126c01b1c01085e00d913f1cbd056e29f815a8327085c0c9415b8b96056a10bc24d016e0d3c52480e7008229ec16d821700363074753934d22fe0c349b6837b0a7e420c0e7427d808607c41a78a49049e4e048bb832d2631093605b801b1a06480c14042418606161c0d983748467008417c4227873a10e2111c31706760f1a10bd03f016d056e0df85fc814f1654a0140218ab600ac01080a72852094c00f8201016e0e5402282db1a264de2010c021016e480c0534021842e03cc0ad80a7016e00841508148842f006c05b8f2b1cb9080618583fd100d06f616d93770126344c030805f20a9056e05b8395014e46040de8366814f02dc795815b014e088a0dcc1b91e7d056e0ad80b70ab6029c0a481f5a07e00aa0adc15b014e0d720adc6b5014e02dc00d815b230234120adc0a7003602dc0108e3b05b60c2c3f3832d264d029e05380b700c6156c6e2802a814f156c01583a9016e07d435a9399014e056c6f28201060a383a100c0b700c60b6c7b2814b040218d416280210c0a06ac0fc932921ea1e443cb873d1d263a443e782150432074c2498d6301e639d41858da506fa4b84200832f065a4fec843846282b702dc0ad80e71a21080603190be83eb02dc2ad80db005507ce2008f8282cb45a433e90fc82570d3c01540b78d7602da072c6352246320a05bc0e5016e294c095801b074e3282095c0b71f8d03f63a293bf21e9039664680b7832602dc7bc80fc816f02dc0b281f3025603948fd820081cb07d429f85091a66078435a80f31ac6072407241f5861a07d4691412b83e6059405b812b061a142400d8a53042e011c99091891b2e2dec35a88931b49085e284803302a245148c4929d0f12180c40f84d90afe1ce410b8d7a825707cc18680b702ca07cc0fa81490d6a04ac6f241f58a7e07148af41f3816e142413c8cb5016e1ad400d8d03025634420b2c0fd1ef205940fa801b278a35520b2c0b7044e07d40f98509278a05920f9c0b701fa03ac0198509049a03ac00d8509074a07cc9e2836b1aed089e0fa80fd016e089c00d93c51aa5089e00d8a530466294c07580330a120904113824d862e102c25784db0c6a4f2c94a8ac90d1e4b22113c01b044d09062a380eb009e006c284863f1d7e0cd4515881d10420ab40a58e93109a415c7ee926324f639740e9831f0c0609041b684bb22a22042119c2331c160ddc72e4233842e2e644498148844f4f146ff42178a8e142431f8ebf145620744108e93109a347a0fac1f504031ad46b141f58752) (q (ReplayFast.packedGroup 6 0x4ae417f81b11c921e4414b854b1052074c461831f0d5a03c4329865f01423e6a0afc05f028e026c03183a500e202cc55980631b9e017c03183a50c2a051c01789eb013a1e4474987950f1620a42a8804f02a201dc6038c09055a224c724854b1d360c7c30d85630a4a1ab432984f70b3a19cc2d990db23f6134a0a3c063074a15448198cfa82630c7c0bb412d8c7618dc0374103a33e3a6c8a48b2b247502be282854b006605448a291c90f121e1c0eb881f1d2620a426d84d91d3613c4423863704ed01be2f685eb07ca17042df918e80c7017c08180af00c6013c059812d02624ad4038809b01f248443ca878b2232141489f86350b0e41840d88551006618749188525247a057c17f90df1c0219cc1568077029616ec853806f0aee16a41608147221609b4116924282bf0a2c0958e22826348443ca878b2232141489f86350b0e4184019810d06e636c41bb8dd6825b02bc02f81030136018c03880b3186230cc0968e2901a239740958ab2825b30c413c8505074e3972081c0af00c6017c09681030aa23efc30e80ed24622cfc5a08525025604c4681410380be018c0578103025a435c1a7828b1d46334c87883a71a0504b62a890331a1904ae30e92310a4a154432e84fd06a63c648e58669022f436c2dd410380e20e14072c0b3156502be0578149020502be031805f02060f0c1e28071005603ac0728237015e0dac1ae40af834202bc0d987b281cb1054072410380c6017c038841507660f148c98237074e00aa05cd2db0171018e30a806281a300cc95c87950f161e444148e9305fe013c04b854b0416467c2788323064204d401984c5046a20a417f8505223628f47f2923f087e045c15b8f1680c7017c031812b0516034417c802901cb0fcc44940d18a0a09e401440638c2a018a041c1c52609018e095861500c600a49e282f880c7185402f83c30052141403190530765018e29f9189228a0d743c481bf103e314c75f829080bf017c64d808300be018c0688ca10256016c01c92b90c2a039417f820b06960c7c2a585510f2220a41a7809b06da31cc655858703621a045d386ad1906194c32f8cf91ece13dc13382e681cb0d3c04d80b303fa2aca068c08300be0ebc646810d0aa24adc0688c710b0e06c45d383c081a33d3c3ca8cab1042161c89f91a101c9020e041838500be311a050c40503fe13da041c3af00bf020c031805f01420e9496b8dce8143040c1d28e4903fa03444f5809b1c360bfc09680a1052e0a543cc879103a6203c7498e531d360c7c7d4852306a203cc7cd8497099903467248e1b05fe04b40fe81a301a20a52081c3a5154a33ea041c05f02be0e92040c59d1161017e081805f00c6077c04092d71bad02060af92d71b7a37043c8882905fe082c18f805b0a9615441b6861b1f524ad429293ff0d5e1ab43b1865309ee16742dc808101063d648bb41df80c6017c08181df0c2a068c72e8587227e2e9c31a87bf1c01077e02f810302be3d3c3c88e931d360c7c1b6805b0c2a152c41487990fbe07f42a880970d0250f435786ad0ca6197c27b859d03be3ffc7b382f3046244fc31a86730c364ad499585b883bf122c0ef42318d0200e42628f831ece091470587790c7e0464830409181220e0c0a58dea8207017c081802b05b6303c1e24103805640fc16d805f00c6040c153854b00b64e7433986110ce21ecc21c86350ca60c1c0b990fb0f2215fc41482ee82cf18fc1ce843705ea0012081c27902060f8c41c889f069e1a5c1f441039e9e1e4441481a305b6152c02d84e50ce6184433886350ca6040c87d405f80c6017c552816683bf186c1c64167a56a3ea42b081670d02340c2a8923d0a96016c59f93ff03be0e1c40e8e9310523a6c18f86ad0d5e194c3b1911083bf18d431f867305ae33720b3c6151a19057e07a85510bd214941a78a4905b6024c0b3815f27fe354202fc05f005506ce120829080c304240c7927e80bf47ec1e180e700820d3c52982db1d4a19bc9a6806100be3b42031d2031936480c0d9806303be320c182863f1e4632aa0efd3a124060eba0d9c1df070a06ca0efd203188d06ce9e2802a828306cc1d9411d846609041e34063a3f604741a28063193615546618141164a32ac89f8635102219b4268905c8283026c05992bd270e03e2031c34520ca16942aa806303be010c0a090c304610d168fd802a823b04749018345070b14e47d443458aaa330c57f8681102219747089258823b0ebc2aa806303be13ac2208043023a169411881418d020d140a08f6683c70aac07383c6836f14e452241a1836e0d3c52980eb063212d40d0838522be147c291852503c648f473644ed8a6a48c2272c30509c913a6199817689cb47ec1484177806a04240bb90cd0ef1134e36890d489a30b54035926086a310041a8437b85fe0dea267cda3229a397a266c7452801130e68784c31b4604b472f44c385fe343a25fc1d51b490a560598295052e363225dc3af14ee0d72258d155233d12be12f869484bb097c12e869481a3154406844a9914e14448a54495892a383a068c53701a1129672187b2893b1adc1bd41b383aa0d72012cfa701e600943a281b3073a044e0898694892b118c079448f863e074c1dc413f827e3cea246cf9d11861e7c1828793239e0932227c647234911368aa8fdc859f3a7c16780430899) (ReplayFast.packedGroup 6 0xc14081812b006a013c65f80050052049c0029073052103c61ec9073080d02fe0028127020604ac2a680d10f223a4c7ce831f1fba074c3d98107064e1e543d6878b105200d40278cbf09aa07f405f849f102e22bc41a80b101e20f64185816a81e3025c027831f03a603c40a68e91071208d42188517211505ae387871109ee0f8456d414d809e07f409681db06b9041e0788d6c817f00143d981030a9a04ac09380d10f223a4c7ee81d31f3a0c7c3cd8035009e32fc07880bf0052041c15f87b309820c2c53681c706763ddc0b8844b15a502fe00287b302061534095812701a21e447498fdd03a63e7418f8035009e32fc52980f1029a0cd421384c10616187c7bb838114da1d2c225822910ce02fa0a6c0050f66040c09380d10f3600d4095804f197e170c15f8029020f13041858960806f0c1490887950f5a1e2c3cc880f036200d43a2839d086e04b4083814d006d04b67709247212d049e0968126828f42b4014412d821a00140958103009e00d465f8028824f00141d24103800a03f600d837e81a304ac9088005009e00d465f81731e522a7c04e8a530f660bcc0c68d6d26ba11dc25a841b049a2e3c0dc804b049e509419683a1082d028602f838e80df1b3436d84090599008e31a864b0e621b9c2bf8146800b04ac00d802302ee001473492110f2e3b0c3ca878b0f2220a40d88c37187230ec61a861d03fa00d40508e570b0e44fc06890610c6a18dc31d8e611c1e19cc037812701fa0a3a050c34f0c3a006c02780710a6a4d8470782b300ee052c23c90a725623c9c2a0859d0aee398427b80a11701008e86b802300eb006c7164023825615340c192110f223a4c7ce831f0362438c0e9861d03fa435c0de80f101e62f745f080231c46153c7f4812d1c35008e095854d030648443c88e931f3a0c7c0d890e303a618740fe90d7037a03c4079816b17ba2f843ca87ad0f161e643ef80350206141470d853526c237c4231814b00ea008c95841bd8a9a48443c88e931f3a0c7c748879b0f2a013c01a80971b06170c0de8e23098e1ff433a8158837b153c7f48e1b0343131415f419b873a3afc31f8a75016d060e00290d71c510566084908d1f9a1df2088c04b15be113a002d0d70a6e187400d812b02224d742c9903d24ee35b466d863502b238b461b8e0f05ee0acc8c287990fbe00141ce818301e5056630e81110b26336c93b903d21ae14dc0bb8a531be2190c0ac80f308c6052c95841118222435c00d8e1b02ee395a0b0c01b1cc104469d090d7003604ac0cd8e2d17c2388c5ee854d0a0a21ec0b08df10a260c7c23e81112419066e9d0801b025605dc0688e6082ef04ac0278035197d03c6200942301e1058601a8f9d0f3a1e7c3c9881f170a4832095c12b0036058496b90d70d6e32320b2c01b195d04ae09583ae825b05cc3cb8ec3035e161c89f8745025904ae81f812a82c34b5c657415f87fe0ce420c412f87660dfc53782f881ab0bec8c540238afe066a00dc05f0046006c30e84ec8037057c097809b01aa008c0b087b300360c1c0bb81430f2a1e5c3d68ec302120d141e28291088e1d145de803682c304bc0b28161060a0a420b0c0d5025e057c0a181770f223a446b68109078a05841fa802b0616201a0bbc0d506b9059602f83f3082a2b3c0b2415f8056017c29d859309c6006496086430c9218d4097903d006a008c3098cdb14e603541a783930b8e41b42fb818d038e1cf43d9830708ba1e643c88891101e1a5428c851b02be025c17c805b09d1057e1b3839d06664e9c7c1412f8056017c01190b307850356015805f0046187c26085a7069e0e4c9ae812f0aaa13f43bb8e4305923f0406a412f8046187c26085a700be0d3c1c9935d025d051e2d1847e825f390c260861f1eee0ac492d875f21fa091c3ab402380be2a8c01183b281ef1ecc2c9853b207a138413e91310c6a118c1ce800500ea286a011c0f7004604bc0a083af06ba00d40d1804f095104c60d190e3075d04be07b802300be0ebc01a81a3009e054404e87990f2a1f7c3c587ad00ee0ab409787b3060e00ac8398673052218d419b402380460eca097ce430055008e02f8f2b01ee008c0a0835d041e0f12011d203025e03dc02f8f2b034648443cb8ec30f223a4c3cc880f1122026c17c919f1d36074c18f813103a21ecc18387450d62148c2928187030a0fd4011843505d600ac1ce8309052104c690887911d260be474d831f233e074c20a83f300be04c42cb83510a46447c7e5862f03e504c602284e30a460d42097c05f1e560f1207bc12f02620f0c1d9805f00e212ec02f814724a2165c29e807101660dbc3d983c5035a10543a280f7044a0f441488ee306060e740af4147828e0eca0afcad114464fac547414780e2017c25d807100be02cc1b787b3078a00ac3a2815105f206b402f80490a7a051c2bf91fb05220c0c1ce837100061ec43d4880f1d2610dc104919e828f138c02f4131875e0f0c015805f072a039c0de412f80be45f41e1412ba5ae00aa050c5a9025e4be2031c635055a009a02fc15f00be00bc031804f012e0e942a8861521ae3efc30e856301da149491e8147014212ac04e87911d26394c6038e1b1b2204ac17f85c31c92131c0988e9a8143051c02f806302be0e942a8861d0ac6149491e8fbf01da435c30a802f009e301c70d8e530256))))) (q (q (q (ReplayFast.packedGroup 6 0xb446078001059e32aa042c0a91c52001426a805f0002026c059913f0c6a4ad433980f90cd20b2c04280870cca4ab4958405980b24ad2058c0b10c6e18ec2df85c1108102ee0548e231cba161c89f90610c6a448c70040b581ea4ad2054c0a906460c8426a805f0d6e30d47a787970f9e1e543c888291d261e6440784c5034600d404d809705fe02d42a5805b25ea45348cf805703a602ec39890610c6e18ec08080d101e2042c05f84f70b3e215c42f8859108a200c439867b02a612643fe82190b820f9a05fc32306420c7c61a80971e3e02fc44088890ffa211440187230e56170424c8433098638349f88e4082031c3c08a40f18c6a0bfc0d1803501a204146d28caf1c1e172c7b5818b00860b5c07983f51fc2125c16940bb9e9e1e4474980b5233e074c2a5805703460bfc01a914d01520c8c19084d500be1adc61a87970f9e1e6440780010afe161c61c8da51cd202ec3078f6b0a6e21cc0798fa50fae125c39e8399086d02fe33c867b214502ee2c3857f1b4a39a47b585370c1e03cc7d284970e7a10dc08f83e7043102d626a805f27e902c61f184d881531adc7a787911d26135402f8e9b1cc1016699a8672800303f435b801b06fe000400283b2800300041d281a3017e001404d84c51e9e1e643ca879b11222084054800900b60afc0808059060e02ec13c83e310761fa415d82910f5a016c1f18839116a02c418482d1156d016605f8f4f0f3222443ca88210152002402d84c50f360afc08080070f5a068c00280350136016431d80b504f202ee45f8293058a4c0c14140b589ae0f8c09281291066054c99f4059817e3d3c3ca8821084202a402d83e3106a21cc418887f10761e6444884c50f360afc89f803509ba162407882f30b061ecc33b87970f9e1e447498897034602ec02d80590a9a3a4c02b86c10d7e1b14393865707ce1a8c19480b51006054c10a40bb8a9a02ec18f80b50056108c09840bb8176075441f40f18cee1a5407883e2820319dc18290610c7e3afc1f185870b1236bc34a80f190661c8c45e40a98a9a3d3c3c88e931d5a0c9c18f80350346452c0ec81d3065602a402b879510421eb43cc880f0fbe22443cd84c5017e0ebc209835d00520b6c15f83b9016e040414840d18f5a1df4092824b02a60eda05bc677060a418431f8ebf0b0e160c2c486950d3a02dc391862b26cd02fe05f8029009e03443c88e9300363adc1bf40d1817e00147be8f4f06f502fe05f80010749003e007879510421e643ef811903d502fe262804f000a00d404b80bf060a2a7c830863f0f321e443ca85870fbe1e2c3d6882103361ecc06881a302a201dc9968e3281a34e741b440bf800a0ecc00d837f02a2013c01a8f4f0f2a1e2c03b82ad0f223a4c0598005013601c407d854d1f3a0c7c8178290816f0c1c0d18ba7048202dc0b3858302a61d042e240a9834600d4054400181fa02fc0688001020648443c88e9301e2001404d92110f223a4c2e981cd0a9a06c4093907302560c7c24683ae82571004185834f14a60ee498b82e903a6149434280191fba10a486541278542438c2478f9c8207000406880bf0036001407b8395024e0fac08141278a9a06c401a8f4f0f223a4c095914b024e3ab2095c7950f5a1e64448879b05b60e5433b81b1003600d4026800700163d9415f814b024a15fc2ed8f471b1618d434a8305042e040a093c1d30ba6001404d81cd063e0ee207bc6b700510006068840d0cee02fc0d884d5000a026c05980f700e2049c07f849d242227c446b80010f360f7c15f88310b8220141fd89ef08021adc19a412780360e5416d8d1302070c2c02282210206041e197937e82070c2c24082db22ee410c99340f781a2153405f81b10ba6001404d80b301f6484446b87910f360afc74985c301e2026c059907306160984182827d05020d9c0b1848c81e3051c14940d18cee02fc0d885d3000a026c05987b303a20c1c0b987450f321e443cd88911d261a5431a80d101e2001404d80b3052603fc4f482ed0ce503c60e890730ce60b6c3d980fb05020f3433940d18f661d142a685d3013602cc0388f9d01f627ec34f88d713fa0afc3b4872f13ea3b8c2ea89f2817f0f1400d80051e5614ec2c992c1207a18d43218649017e10a4216837d05420a042e386771e9e0c143cc889122c902fe9608635207a0a4429d8593000a026c0598f2b01f60c1454f87990f221e5444887df1d261eb405f80fd0a9a19dc7ee86950e7a4e0c0a040bf8a761ecc07b8151055100160028127006a040c095804f197e041c078867703fa294c0688799112202fc183814d035e15343c88e931f3a0c9c194831f1fba1e5c76187950f16203c0b583d307920a0c23b812d22d2093c3a284330b2e163c27a416b83fa294c183814d035e00d48398f770816093439e812d0d2a10cc21b863503520e6477b811f10f20f94975412d9df6431c0964107824e040c33b81fd006a04ac0278cbf14a603443cc8891017e0c1c0a6854d0f223a4c7ce869d035e0c9c19487950f1620a440784d5000a0e740838745271600dc34a84370e220ec431a84a109ee19cc40b82ad106a0f847b6414d8a76184c96085930c6a190c3248cdb23be1a52083c307081a07f4529867708ee106c30f84c122161dd439e8fc10e5e1a5421b90fd0eae3e2c8758703151a08a451040bf817e) (ReplayFast.packedGroup 6 0x3e74193831f006a06c4027914b03a60004026834f001e00149b08db1077200dc079404d808a01c405b404b808a013c0008035197e012c12b9361009a00049b08045001e001402b826f1bad015e00780051b9d01360008537008a01c40078005013602cc5c48b871b6e03e46da860f0a0a159405c404b808a00040388005013602cc559800f000a375c00780051b6201141378001012e0c140078005006a012c6e74045801e00140228c72809714d43078593258218d402d4045801e0134022800f000a2ecc02586b71b6d012e00091f3000a119c00280571b790116022800f00be012c00d8635000a021489f84671ba102160258635000a0134233847b00ae2f7c0428b8b0afe16342ca8731119241847ef84031ada4afc2304085800a00d431a804b009a119c02b8bdf000211ec3078537012e336c02d82f3060a100c230804305ae192c3228fb10b8e228436b405b8cee027c3cc879111222fd4825869480af0bfc10e404d803600146f2404b8002006c0028e791e561c14025847b1bc5012e02d854b000a00d40d8921122961e643c887950f2e074c4488e931d223b0c74d831f00963b546de404b8362000473c858f0a6a006c02d84c7000a00d404b8b9f1b7e2e8c17f86b11fbe05643a28d6f1b8e01bc200886721f901160028dd7001f01140428057069e003c1c980010a6a183c2c9900d16c2336c00c86490c864adc2e3852b20ce17dc39e86f900022d8431a86771e9e1e64079889127910116042854d00ae0d3c0078393000214d40d180350096021c8e6817f0f221e5474987ad183a365c04881d3008a3ab418f806f0772044407980a91c0101160268007009e0112048c001001e02142a68057034600d48a590e3009a001c022c0451941021e0258e5c808b03d473c804521e6022a025c035012247343c88e931d360c7c04287991122068c02d854d2296074c000800f229a015c043804b234a403431a858f014e03cc1dc8b7b0571029e33b83071d65021e01a8091239a1e447498e9b063e02140d1805b0a9a452c0e98001001e453402b834f072614d4002809b012e029c0e880f3015235ec5e28bf500de16f404340a9806a47343cc880f03460c04231839d040a1d1421b40a78002015c0428697001e05e401a91cd0f223a4c74d831f0f2a1e2c0d1805b0a9a452c0e9914d014e0c2c1dc8c6302a2107413240a7877235ea048c001001e00d48a6805b010a153402b834f072614d40d180050136025c6d08c331e9e452c3c881d31d262fd474d85bd063e0ee403781d1010f0c4c0c2408580ae003c0428161003639a40008035229a016c2a581a3239a452c3c88da503a63a4c74d831f010e02d465740878a6a05449b083b909290216042800f0036398400d80010a6a068c01a854b00b645342c9903d201a005c8a58da5195e074c0a88ee503821252042cf2b001f015c00080b5001d017e05a8000801f003c64d805f00ae003c042800102a200d48a6805b0a96131c0d180050136025c7298d91239a438c3c8879503a63a4c3c587ad1d3601dc18f83b903a2024443885290a56021a048c5230a4a021e0c2907d020a38cc6fc408580be054401a914d00b6152c02b800f000a02cc6c8813f00024adc29585290a6e00d40798173060e1e5446180a70f160c7c03b907d055a427a02fc00f1c91015e007805f1c92017c0438057001e016c01a8085239a1e447498eb71c3502160428e1880bf02a402d8001010e153402f8057034600d405b80bb239a452c3cc87910f2e074c4488e931d863adc74d8bdf17c60c7c03780910222232a05dc0851c5102a604386b71c45021e00d8e61010e006c02f800f0152395a05bc001000a026c07240a9806a47343c88e93233e074c74d831f0f2e3b0c3cc889103460004002809b016638b461b8c3b05fe01bc55980918a6a39e435890fd0e8a10ac43340878036015c734405f8036015c01a805f099e017c00d8035239a05fc3c88d991d2612fc8cf405f806a017c8e6817f0f223a4c6c18ed51b2d017e02b805f0d6e360202fc057006a453472e40578036017c35b8056810b0c94609405780ae003c72b40578002001404d80b300ad017e0078001000a026c0598e1b00af3cac559400f801e02a4711800f010a02a41458f4f0f2a20843d6879110523a4c3cc880f0fbe22443cd800509aa017c0d18001006a026c04b80b30a96016c97a914d1d36467c02b832b02020c7c0e981d91c5a360c5f183270c1e3dac03780f3053a1cf453c867717ea02dc34a8df100b318d402c400f810a3d3c3c88e93001e021c74d831f000247f495b4087801e02147a787911d26135402f8001010e0b3c65040879cc24adc2a6852b1ab9003e00080852052021400092b70a82021c7a787950f5a1e2c3c884c5034600d404b8ca1009e054403b8e011c6618fc182800e810f3d3c3c88e9300ae1e5441087ad10521e6440787df11221e6c26a805f034600d404b805b25ea453474d919f065604046578c8303b202fa042cf4f0f2a20843d6879110523a4c3cc880f0fbe22443cd84d500be068c01a80970176152c02d92f5229a3a6c8cf8057065604040ec8085010e02440688c81017e32b2068c58720c2320a048cf4f0f223a4c74d831f03461e5c3e78091000102fe19380b717e9024607a82db200e180c0484087810a02ec97a84d500be)) (q (ReplayFast.packedGroup 6 0x19dc3a28010809300dc0018049009a03bc857808e8093012400d8e2d000600dc037801b031232ba037c01b00ae000c01b804d21e21144730404d80ea0126037804d00ae43c402482b30036000c0478f851c1d012602b806f009a013c878802f02a2006c01b80030a7201dc3c38e93233e3a6c0e9831f012230ec61b8049011d024600d84bf00ad023e00d8e5680df006c7308037154e000a026c04d02c9015e0018057006e018e07692b480af018c35b80568093012403790ca80c700dc00192b501de36f202bc01b1bc90136001922f006d000e00d80011a22018c048804d006e435c0008cd3009a00dc02b800100060d3c22a801b0ba62d0467d808f01e6024c87882411a0633742a7806d00d60b4476b86730eee441c3ba87610ba1024e30d8036811f024c02680370036186c25b910726d61dd404791e10771024e00d80011a22013401b90d70002334c000800b1989015e0008c46809b000402b8037009a01b42a7801b00022d0c049806b877e0f2c035822e80db01b43308d2c8127006c000809f006e01342a78cc30006024a04fc0e5006d024e5a1861d10e212b4885936b220e1494158848b1ece43dc5ab40638002015e35b8ce8809b006c000804d18921adc61f404d8126018c329801b0066027c2a58505108e20ac414804d103e0ab47f78056813f000468286b719c5024e000800319f5018e0008c4700c6207401980010cd218d402b8d0280c70004621801b1d26024c282866900c619c2049c0011a0a42b4671404d8f0e00cc91d4003803600046888003006e000466986b721ae33a2001c0010016331459f80370002311c9b08cdd0d6e33a40fe854d0a6a006c30d92b51e4e340c02681d3000615fc95885b3217a04f49509326800700dc29a88710a5614a430d8f270002311c0a881a726c200bc0278cdd168207f400d85d300061ea43d78e930f1a3e74132831f055a4c5c0378673264e074486584df217a293a001c125000604141ce842b031501362638151034e013c33b854d012e3f74258804d0f3e1e84115888d00fe1e2c001825d04c9024605a8037800200dc1e140878c3e4f5202fd10500890066185861f09820114883872f03ce3b8c2e884e7002e0064556404589820ac201bc0870522017c3d98487006e011407e4037806e024c02f87b302fa0e9202fc087012600dc07590af00bd021e04983f9006f00dc0a0844701fa15340438d6f21d21f043e287a301223f741504091806e024c07e85d313ce06841d14087806e0504223809301fa174c1ae90e90f821f143d18357075e279c0d083a480bf06cc1d240379f4e1ecc01b808701260d3c52983af044606cc1c8805e810f3e9c3d983b3006e024c18681ad074a09040a88291008e093c04840379f4e024c83991810f660ecc0d680fd0cee1d149288e7f075e0a442bf863502a2021a008c4c50ffe00da005c09f00161534008809f8b8619dc2a6826b057e001c3e28db2812700a435b80fc80230044870409185a20a1414483970c6a2142043c39d0606044a042c02f02a245e4984405f80820c3407383d680af141426d404d8a9a025c8cf844d0f3e17548d6404b9c7205d418f80bc808b161c239403786064b7201ac5dd0d29008e1838e8d014d003e8838379264d001631f80a68003000400793a10046001401b80571935008e002801b006e32bc00d80451e9e1e6c2628005006e0afc655801b008a3d3c3ca88210f5a001400781a3006e13ac9c88b2700950016002801b008a054402780351e9e1e543c58077055a068c3c88e931d2214543cc8891009a153402b90e31f3a074c18f802300be36441dc80f31fde029a02fc2ad181d008e00d80451e9e1e44749804d0a9a3e7418f81a321c6074c002800f00024e8402b8151009e00d43ca878b00ee0ab474885150a9e330c6188da11ca601bc1dc80f3069a382c31980230ce5013600d800f000201349d08e68809b006c0228151009e00d47a787950f1601dc1568001001e174c30d8f270a6a048c72b400580020014059809b006e2aca025c0350b0e02c489f403780360004007854f256e003c02280370002013402f8f4f0f2a20840258587010a468401b86b71be102162c391a11c1d012e734804500be3d3c3cc87df11221e6c000800f009a00dc70586b70c7e4e545ec804a80bf017c042404d81ea0134803405f801e000410d8001016a1222025c4c50002003c7b0865300e213ac33b82bf060a418431f887b0d2a18ac1f1872302de20ca01bc04b001e480c02281a3006e02147a787950f5a20840fd814b24060b5c021824f00be39a2042c00f0002086c72b4037801e000434b821b1d3e12240228f4f0002003c3ca87ad0d6e23040828e9f274238a40fd814b006d017e2c383871ede000a02dcaa9158608245604057800214d45c6800e808b0004007854f226a00146f28001001e153c002809b009601140c681b11ada332423d830b242621c2026d0650b5e024a022c04b000a00d404e87951042373c0228de1070e18fc11e8db0809700049d0800e808b001435b8dbc806f00d40d89114801f006c002800f1bca003c02580051bc201140d8804d001e001401b826f0b0e2e9c11e8daa806f48443c8800f000a025c6eb8bf504ea01149088791012e00140078035009e15346eb84c7046a20a40808dcf008a153490887911d26) (q (ReplayFast.packedGroup 6 0x19cc334829f0132029440482df007e027c73580a50cd221dc91e81cd018e1ddc3ba819505823c4c2bb93e6818f0ab491e849306ca0c7c3578f130ed607741a49242813f015c646403f853e21dc2a8923d0c362a8c008803f013e3fec08793fb1e26061421e8194814b0efc98f8bf0813f3b8c7e187768133068c639409785e6015c17f83051b3e027a044c01b188d015e0418d47075d006e02b80470a723ea400d405780ae035c1d7405f868e3d4c34083112345015e1d78003075e14e474b801a807300e40168c9a806303fc07280fa803702f405240198a6a41a2008c0a91622186c008839317be0a2c00d809680231adc61b400d8022003486b800d0aa600dc00685530aa2005e35b8090802300342a88553012202ec00685530c0615042a8854f010a024405f80930356025404780b501060154016826f239e02043c8879510522fd43c587ad0baa05440128077020a0ab4339867100ae190c26f8088801b011c00685590aae04bc015400d8a56147c30180470ab2003400b834f01be50cc0084017818a0e9420f82908023294c10b82830982441c1dd833100be39941788f4d043d0036023851f001a00440699201087500462e98529002206c4222401184860832006c0470032003422381e90785003600c80470ab2155c00680ef1116219400b80ed00221ecc25c86b7018e07c2008c6770a3e15043a28011060603ac0fc401781da1062006c0ed001a02642e981f5075e00c412b85290a3e0ff40f282430f661d1408e839d03f204ec2bf84e309c2005c8988649031640444c940ef81da0b745fa841881db3de4015401983ea0ebc01880470ab2155c04e879101da037c198810d012a174c1bf82f9074a13045fa84471eee00641c040ed808e156407b837e81d717ac578869481d3002c65640e794ba2bd41038aae81cb036c02340278a0a009a068c61b0ee902fe02380bd97ee02ee35b8036804f015401340b98dc24aca05bc6170a6e4ad443892b10452419a059c61d1e4d01663ca882127260e1c02c8062816314d404040af966a0af2010c15103c2141401082dc800300045ac40a980022d6a052c00118b102860008b5c813f0004626409780022d3a049c001196902460008d62811f00046aa40858002348a041c00118ad02060008d4c80ff000468e406f8002345a031c0011a6501860008b5e809f00045a3404d80022d12025c001032501263598b111ff60b0a017c3b306720dfa012c02f0049011e00081ca807b15ac07a85d300e21adc0059221006f000469e400b8d6e002c01b80011a760f6c06e92b4806f000400580db016a065a005c00105561adc6458c550016006e071856a802700046af400b8c360aaa001c53920d1000600080030036004c7344001806e002c00d800127bd00de00d803700260dfc657860f01d215aa01bc00b0d6e002c00d837f22fa395c01b8e611d5e383c04180af1bc900de00d93a106fd004e35b800b802600dc2a680490a7e01345ef802917c645f43078e1b098a00f40058e8b191a013c9ad8dbd00c6011c0798fa70dae360c3418109213207540c790850095011e02680490016004c0318853008e37c4014935b1b7a3a2c646803722fa386c307867700de01846c14063809a004c024802900164d6c6de8e8b191a00dc0df81c91b060184079400b809a00a4024800b00c636f2005c04d009200a404092a7191a01fc2bf801322fa386c01e9099203e360c0058e22810301340148081009101fe0268029009201fc040c0a5256901fe02680131c0600a2026c0490026013403f9053061a4e740428291002601241d980f301020694181839d037e0eac5344085802601240239323264203cc040c03707660ebc030835c80ff004c3e5804880c30664084815106ae02043cf807f0f7a4c242078060810307548058356809300040248ce880af02042d9404980020f0c02b8012806f006c0008d11003638b401b801b08a20dfa01bc013003645f402683170142006c29f803722fe0df201bc01b015e414c20840138036000c7348049000600dc0098cab1d5638a2009c01301e6021401b8013000638a496580ef1c160c0c0a88226810b000c1e280850006435c6f04085800638a2009c003002600dc04281b71b75021600181c31bc1004e0018001002601c40208a49010a0f6c20d81e3063202b4292810705b64d32042c0031dd238a2009cfa7000636840018013011e021464592cb0555021618d80470006025c02783570f3e1e843c58093012214f41d484c5006601fc084818f238e0212048c7bd00fe013c18d804703aa025c048915281271ef403f804f0636011c0ea8097141202460c68109005e02147c4824508b5023e0018e0a8027000c65583570f3e1e843c5801314ee000c72940138062013c04b84c502a201dc03f80310212063c0098259261101d69ce87b280df1ce40ad857f0e7a121202bc01b001f4e8405a860f0a6e435c2b58871001e015c95885b90b1a4a7a007c3cb079e003a02bc16925420ef4993404d81de183c2b5404980060004686403780060f12005c3150a9e330a001c03700062fdc02486b7001500960a88124801700dc001853900162e34711400b80ae00dc001800b1c364ad407490f11919002e001803724a215fc73f86350092015c7c292b51be203a433b800b191a360c0a880248023) (ReplayFast.packedGroup 6 0xd3c52980db0076003c2d985bb027a05a41de83bb097a0b6445c87750ce215641a0401b802e00843a78749069e0024529801d07fe0fac00d8025054d007600e80090785007600484d5002e00843a78749069e294c0078025003a000419c801b062d0096000828720ee2ec200ec001002e1d3c308834f14a6156419e801d004a197c76b815d0ee9009698d91268043002400b8611069e294c00780210002155c5d888930cc201ac0cf8c448043002400b85cb004a0e9401083ff00360a9a012c5930a76458a010c001002e18441288009001e0d3c52980db002a009497a802105ca0ce418b82c70ab20cf40cf80128043000406d80150346008403a40258002002406d801502be0b74282802504660784252402580020d3c5298559067a007400b86110eee0b1c76b40178012005c1e2401b8002036c1378014802f002400b83b3001200341e18001003600943408876804b000406d8015239e1e6440787df03560d3c0048a53002e003c00d8559067a007472180010f661d14183800f069e294c73680db002a00b48fd8291073a10d41fa912b048a3fbc134401d80020efc1e581ed1e25006e0008009001a00bc00bc001069e294c06f81e5008a0a8c04391050039004e0008ffb1e25003e00080af00ce110c1fb400d9ef20002004cd470001001e11d8001800e011c0588fa90001001e0098093000e00340478009223a0052004c047256a011c96b8013001a03d40074007800e011c0008551198602a444940078002011c2a88cc3001202a40099203000e2aca009c001070a011a003c0470aa219741a984fd000e187405985251e32472c08b90de801b001c00940018012001c02380130102024400080bf25ae0034007c0930362483402c8046801b011c05a80008013001c02380130012000405a80bb012100265518046800f001c048800f001a011c29b8009009e0134307903d22fa164c037809324ee18d432486430b8e19dc18291e70bee11943cc400f808e00342c980b6801b011c30a8081002e003c023800d012602f4048400d801a011c307801b00fe401c137808280374abc0234017806e001c00b400f808e1854004c009001e011a006d3a1008d002600480470c2a011c0fe8091017e2aca004c007008e183c01e8090800f185402340018142000400b801b0126024400a8061008e02a4031803726c20b44040810d04de021430d808f0ce6153c036863500d6008c76b80f326d650ba000c01b0126190412b8017002a006c049802d0ba6024402b81fd239a06ac3cc88910002001c20680a70c6a0024018867325be09ca004c02d00ae47343cb8ec30012180c974857f011100260128081001a10bc5b04007802a006c049801700ae024401c8009000e11a4023801700ae07f400d861b009215ac07c84b701e5009605885628013005400d8093002e015c01691cd0f2a1e2c18287990fbe055c15a807700120e6c1314007805a0c140d591cd0f3222443ca878b0cee1eb401f800700aa014441883e102a23d5c03e9309004a097c01a403f812a00b418281ab239a1e443cc88910f2a1e2c3cb87cf007e19dc04b87ad0f3605447ab821300ee01e402580530a2e17042eb86950c72096c422877d02661f52029c677012e2fd41f0883110721fec09984cb0d924c2439f84ae809719dc26485bf17ea0f8441887fb026604d43bc857504b600d201cc093005a015c8e687950f1600e401fc2af00a63eca01cc4930126015c0fe8305007211a41d6803f11561c2c024804b0f6600c41858a128093186c883403f8126015c01691cd035600e423786770f3611ac238803f08da0ed424983050f32224404b87970f9e225c43f8eeb0092001c02a85a100e61a5431a863925a61e1435185bf0aea15fc451808996c20202039c0090126015c182873d0d1a3a240398088809319dc049802d00ae47343cd803908d611c401f846f060a1e6444880970f2e1f3c02485bf0f0a18e434a85d71d39025e3a1863d0d29012633b8093005a015c8e6879b007211ac238803f035611bc24987970f9e012439e815101134eec10a4049805a47343cb8ec30f2a1e2c3cc889103560c1404a90f90d2a17ac108863d0c7201dc3c2825b099215c43be403f8e7e17043964039805a47343cb87cf0f2a1e2c3cc87df11221e440d58305012a00fc024807700f20ad424d88171026205441a87d70112085409980390e7e170487c4039812a47343c88835035600e418280950a2e16fc3bc824904b621143a190f4811319dc1f08bf50b8216fc2eb86950c7a284202bc047010a435c01b40498012012415a83d504c501265b1849a807f0f740a78ede80732fd41f0401b817e024200ac0830112027c6558015003606ac6b6803f117631ca00dc0491906006c01c80492046028c3ca88212726326a024c099002a09fc657403f813e025a00dc3af0a6a154c43883ae802b02641d7803f00ae006c0248c9b195e14d41a38bf31f36060480a801509c50126657805700360d1c7cd83af0aa60b9c20286810d5a197c02483bf1eea027c58884d5007e4ad4958861b0b66407476485a90eee134c3259010818f403c224912a813f41641d7403f807e32bc04cc6b7013d025e0d880e8807f020c2bf8089075e2a8c64d86150c3600442a8809700ae006c80d8fa90a46149443b88c924ca18d43cc87f31cd6)))) (q (q (ReplayFast.packedGroup 6 0x3430d801101a2002429287770d6e37443b18045010e02440298b5704a6199c01c80a50079000e00a802909261adc6f28067256a00246eb85050005005601b92b4801700a41d9861b0926002c00680150d6e004c6e8401580261adc95a800901a24dac8838003092214140348dd88027016c008877701a21d8c3af87571dc61bfc01e400b8766124c07980130136002c01f801500b61b2c36a87130eae1dca00ac037006a006c0168043009a004400a400b80b603cc1d98013001606d404d803705fa4df2005c05b076600dc01a800a8027016c01b80350026002e005806b1bc5004e020800d19962cbc00882410026331a020c05b006e14e402080ab039e00dc01a801b005a013429c8041015a02ac171817b0715012e0f7845f0896012a032c05b0d6e378a02dc05b00c30034015405b80b6018429b83a480c300241d2405b812a01d2027c65b00dd00be2d48057028a020a012c09719a5004e00d8035006e013402180150059000e2b085370a46007c017800300b600a40308025009e004c0328ac1155e0d7c56b809d05c22a5c577818702d901961b18361156a2aa404e82e114ce061c0b68abc809f2b0c1b18af4802700bc01b805b0052004c0018061004a14dc00f800d00ca0adc1b182b315ae2bf40278a970bc23734668868d1fc9013e0278aae80cb01c4562405b805e007c01b85370ac2000c02d87750ac201942488777006e00ec39780670ecd019601b803b00de158403482390eed016e030802500b60adc1b182b306be2bd45578ad704062a5c04e8afd009f0b840e88aef081a116423a8aed0dee0e7c3fa880528224d12001c00d005e007c01b82ad00fa00a40018ccb1fb21adc0324003806e0ab4001856100fa00a435b8085009e0bfc7f240858c6a0654334405985360164042407d800615843ba807d053601640128037005e022c042c08507e2289409b823904e219a2045c08b01ce295c1048a5e8117052c0738211040a2ac203ec5610eed01c601b8029005e003434686b7009e3df43bf80658f2a37443c58067206e3722027c037003e00bc0068ccb19aa009c0338ccc80270d843488afc800715843bb8071001a00dc57d8ae700fa2be43338af700061a3c56b400380e2003400f80370a4a14dc57d8ae700fa2be414f84a315da000c009840d08be07dc54b82570236021452e4013a022024a001c071001a007c01b8afb09462bb4573807d15f20a7c00d86d30d9e1c0457980650cca022c01f800305aa013c009408b88be048454b40658ac201943ba407d8ca61a7414c806f00760d5456b84a315da4654455887f26aa195457b862304f63a62038c5610a6e00dc017800d00e2022c037803b06c22b1c555866909a601f408b408b80e200dc575829f0ac22ba429b801f005e1ddc3ba808b06c22b1c2518ae5011a29fc04ec45f03a1023621281f70236095c0428a5a80cb1cbc03280688117294c014803b042201a45b98a5a80e3158401b835b007601a43bb87750e5e019603391e080c3114c1ac835b1581004e1b68012809f1014032404d803600d401b8060802b01345448014807301c401c4015809e0052026c04d002901060208014806f00dc00a40438086005201ac0350029001e2068006803b007412a4065808a0192029c0530d59013e01a808a809b00d4046404b808a3ffa01ec5bb0ce60fc433485b3027a3a0a014c029013200bc027403b8076012c01e80950051012e0148097013a00ec014801b00964adc026404b8052011c01d801b25ea4adc025409d800200a201dc09d0076011c878804e813b00a40178099a56a00a2023c047001a00a204bc02f2569025629b8009803621c2003c4971d2a0a9406a40038012001a000c0030001024e0048f688123031c000408f9db20002015c009005502261a18000810f09fc000405f80be0002042c00908ad020e80a80008103002480e407f9e26000203ec009265501e6944800080ef1dec0004075800200240624073966a0002037cbb1000101ae7a9800080d33d2400040679cd60002032c0091f35018e43b800080c3032c000405d819e000202cc0c10001015e032800080a715640004051801238a2027c0091b7901360048ce6809700246dd4049801238b2023c0091c3500a60048028808b0d1c000403f80120c7201ec0091c4100ee0048e228073002416f403781ba000201ac05d000100c60048df0805f0384000402d81920002012c0c3000100860048ce8803f035c000401d8aae000200dc553000100660348000802f1e649b18794801f0cfc000400d80320002004c0090002005c7b98001002e4204000801710360d3c529800d012a003c1ae83f306fe0be42638149074a19dc06c8291060a050c3cc879111221ff40a685c30789005e00d83b30036005c007835c802f0074010800101b600540068191005a02743ca87ad067a006c1a78a53001e0a440a881091da61ecc00f82f91e92080400b401f80021e543d6878b0f22003404a80db002a131c02a801e804347ec00e401f9c66099200ec001001a006c04d802e801b000400e800d01c63efa00ec00d0037000407185530ace149400080e30aa6003c1988ea9019a007c03293e105e1005e00b828c801b00341e14017877e459a007c001002e1844006800f01be07940dd823e801f005c2e5800900360e9400085930c22) (ReplayFast.packedGroup 5 0x3403e80690922120c030400d832a0fb40074009800e026400e8020800f001c033802d0d6e3792003c05300ce001c3e687931fb24f7a003c0030d6e001c0d681ab0011002e00e802a801301cc0338001002a33ca003c6b700ce00046888fd90f2e3b0c037866100ce1adc03980190006013400d807f002a002c07980850e8a15fc18783750bd618d470785c30ce6369415682d5001a001a001c07f005a009c0018029007a019c032400380a2000c00480670002005c35b806c802f000c004802700ee00540378067003201047ec87970f9e1adc00d802d007201ec830800b0afe0212004c001011a01040198027006a00fc83091e7056618fc00b857f02960212001c0270006002435b804e80130024292801b010e010c03180810025010e00d802f8b7202142bb802e801b0c7c006400380f201bc033801900020104016802700ee005400d80090b4a149402286b700da01ec0218fd90f321e5c40787cf001602142bf830f0c6a1a34339800305aa0fd40078092808b100c17e804480a70074038808a8083009c020804700ce017a013c0530a0a13ac01d8ebb004e017417f877f1fda28f2013c07500b1004628280550022211c32986710cd20ab431a802680bf1adc035402b80e2017a009c01300550096012802a806f00dc015406181a200aa006c00d0111016e02d806113d5023602d8a0081174d940154085a56200aa03fd2b5005501de02d807680fb0034147407b80b60552007c00d001d0026004802a80eb023c0154003800610ca038c5390055014602d805080db016c687406b80b6018472a405d80b6343202cc05b1c15014e030805b1ca5013e02d8e5e809b018472b404580b633ba021c05b1c81010602d80611c8d00fe02d8d00807b016c6ea403980b6383201ac05b1bfd007e0308cfa803b007c015401b8c3600aa005c0030016052c10981d300ba416c0ca4015805600340368035094e12cc00e4001800200aa008c033105620bc40f878f09b63fb403d400d802200aa005c01b0055000e01584930c3603443bb872f0006019c8f0936b00d1000e02d8003002a124c068861b0eee004400681fd007202e40ce85770b72002c88383cb07762892005c05b0c3600e400680b9092603443bb8011033a15dc2dc85a7256a005400d800303fa1d8c00592a117e2016409c807e8017003424980d10c361ddc397800b010e2d5a01cc0030926034495a80090c361ddc397800b0a4a00340fe92b10b664a6c09e86e125422d5c3388e7b25b1000e001802d812e00aa005c05b0eae3b8c123400387660054014800b0926000c0068b91005a00d603c85a30c36004402793a8805b)) (q (ReplayFast.packedGroup 2 0x15c09c80828007001c016800500760024021800305fe01fc95090948013001c0058003004a43c4003800b000a340a003c0050002001c6818007000200442a48d10800f001401d8003223a4fd2002c0070052011c0018009244a1e64448807300de01e42d2801b00ce005402480f30046001431a80310ce6) (q (ReplayFast.packedGroup 1 0x7a002c0050076000c35b804d000a006c017802d00fe000c00d80050076016c00492a1144a19c41f78777002606540254003800a001c02180030013) (ReplayFast.packedGroup 0 0xfe00dc00280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34728 : (runProg 6 (evenMask 217) (s34728,get4 s34728 0) p34728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h56 h74 h85 h100 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z780,(R (R Z4781 u8 8) u124 124),Z780,Z780⟩,⟨(R u85 Z1481 85),Z6538,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2381,(R (R Z7534 u47 47) u111 111),Z2381,Z2381⟩⟩,⟨⟨Z172,Z3786,Z172,Z172⟩,⟨Z927,Z5106,Z927,Z927⟩,⟨(R u91 Z1584 91),Z6800,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,⟨Z1112,Z5956,Z1112,Z1112⟩,⟨Z1817,Z7003,Z1817,Z1817⟩,(R u121 Z2978 121)⟩,⟨⟨Z660,Z4416,Z660,Z660⟩,⟨(R Z1251 u120 120),Z6294,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2122,Z7337,Z2122,Z2122⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z809,(R (R Z4835 u8 8) u124 124),Z809,Z809⟩,⟨Z1510,Z6606,Z1510,Z1510⟩,⟨(R u128 Z2481 128),Z7654,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3833,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z973 91),Z5181,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1631 u64 64),(R (R Z6851 u47 47) u111 111),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2824⟩,⟨⟨(R u10 Z478 10),Z4148,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1154,Z6006,Z1154,Z1154⟩,⟨(R u101 Z1890 101),Z7076,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z681,(R Z4504 u124 124),Z681,Z681⟩,⟨Z1344,Z6343,Z1344,Z1344⟩,⟨(R (R Z2195 u44 44) u47 47),(R (R Z7383 u47 47) u111 111),(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z828,(R Z4884 u8 8),Z828,Z828⟩,⟨Z1531,Z6721,Z1531,Z1531⟩,⟨(R Z2565 u52 52),Z7721,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z332,Z3874,Z332,Z332⟩,⟨(R Z1015 u52 52),(R Z5363 u100 100),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u128 Z1652 128),Z6924,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z554 91),(R Z4244 u124 124),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1187 85),(R (R Z6084 u47 47) u111 111),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1958,Z7118,Z1958,Z1958⟩,(R u54 Z3167 54)⟩,⟨⟨Z707,(R (R Z4580 u100 100) u124 124),Z707,Z707⟩,⟨(R u91 Z1382 91),(R (R Z6382 u47 47) u111 111),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),Z7434,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z901,Z5060,Z901,Z901⟩,⟨Z1547,Z6769,Z1547,Z1547⟩,⟨(R u116 Z2630 116),(R (R Z7789 u47 47) u111 111),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z388,(R Z3996 u8 8),Z388,Z388⟩,⟨(R u85 Z1070 85),Z5479,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1759 u100 100),Z6972,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2942 121)⟩,⟨⟨Z608,Z4327,Z608,Z608⟩,⟨(R u56 Z1216 56),Z6234,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2052,Z7161,Z2052,Z2052⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z749 u47 47),(R Z4734 u8 8),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1402 27),(R (R Z6475 u47 47) u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,(R (R Z7474 u47 47) u111 111),Z2345,Z2345⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,(R Z4801 u8 8),Z787,Z787⟩,⟨(R u85 Z1493 85),(R (R Z6552 u47 47) u111 111),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7544,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z188,Z3792,Z188,Z188⟩,⟨Z932,Z5114,Z932,Z932⟩,⟨(R u91 Z1591 91),Z6821,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4088,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1122 85),Z5970,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1831,(R (R Z7011 u47 47) u111 111),Z1831,Z1831⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z669 u69 69),Z4436,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6303,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2137 10),Z7347,(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3352⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3642,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z814,(R Z4843 u8 8),Z814,Z814⟩,⟨Z1515,(R (R Z6611 u47 47) u111 111),Z1515,Z1515⟩,⟨(R u57 Z2503 57),(R (R Z7673 u47 47) u111 111),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R Z294 u69 69),Z3854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z982 91),(R Z5198 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1640,Z6861,Z1640,Z1640⟩,(R Z2853 u120 120)⟩,⟨⟨(R u10 Z484 10),Z4164,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1168,(R (R Z6012 u47 47) u111 111),Z1168,Z1168⟩,⟨(R u101 Z1895 101),Z7084,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z685,Z4520,Z685,Z685⟩,⟨(R Z1357 u74 74),Z6355,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2222 u111 111),Z7400,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z840 1),(R Z4892 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1535,Z6729,Z1535,Z1535⟩,⟨(R u116 Z2581 116),(R (R Z7736 u47 47) u111 111),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3880,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u116 Z1022 116),Z5431,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6935,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z560,Z4264,Z560,Z560⟩,⟨Z1193,Z6114,Z1193,Z1193⟩,⟨(R u37 Z1970 37),Z7129,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3187 128)⟩,⟨⟨Z717,Z4600,Z717,Z717⟩,⟨(R u91 Z1387 91),Z6454,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z7444,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z5089,Z908,Z908⟩,⟨Z1553,Z6782,Z1553,Z1553⟩,⟨(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R (R Z7835 u47 47) u111 111),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124),(R (R (R u116 (R Z2694 u100 100) 116) u120 120) u124 124)⟩⟩,⟨⟨Z392,(R (R Z4012 u8 8) u100 100),Z392,Z392⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5544 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1763,(R (R Z6977 u47 47) u111 111),Z1763,Z1763⟩,Z2946⟩,⟨⟨(R Z612 u74 74),Z4344,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1229,Z6254,Z1229,Z1229⟩,⟨(R Z2061 u120 120),Z7297,(R Z2061 u120 120),(R Z2061 u120 120)⟩,(R u128 Z3293 128)⟩,⟨⟨Z755,(R Z4753 u8 8),Z755,Z755⟩,⟨(R u91 Z1422 91),Z6488,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),Z7502,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z796,(R Z4807 u8 8),Z796,Z796⟩,⟨Z1502,Z6570,Z1502,Z1502⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7638 u47 47) u111 111),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R Z192 u100 100),Z3816,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z936,Z5129,Z936,Z936⟩,⟨(R u91 Z1598 91),Z6829,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1127 85),Z5986,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1879 37),(R (R Z7029 u47 47) u111 111),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z673,(R Z4460 u124 124),Z673,Z673⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6312,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2148,(R (R Z7357 u47 47) u111 111),Z2148,Z2148⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z819,(R (R Z4859 u8 8) u100 100),Z819,Z819⟩,⟨Z1521,(R (R Z6654 u47 47) u111 111),Z1521,Z1521⟩,⟨(R u121 Z2525 121),Z7691,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z995,(R Z5270 u100 100),Z995,Z995⟩,⟨Z1644,Z6887,Z1644,Z1644⟩,(R Z2857 u120 120)⟩,⟨⟨(R u27 Z522 27),Z4184,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1177 85),Z6056,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1901 101),Z7089,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z689 10),(R Z4544 u124 124),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1366 27),Z6366,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u108 Z2262 108),(R (R Z7406 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u65 Z866 65),Z4922,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1539,Z6738,Z1539,Z1539⟩,⟨(R Z2592 u118 118),Z7746,(R Z2592 u118 118),(R Z2592 u118 118)⟩⟩,⟨⟨Z380,Z3885,Z380,Z380⟩,⟨(R u116 Z1028 116),Z5441,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6940,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 Z576 10),Z4280,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1202,Z6132,Z1202,Z1202⟩,⟨(R u101 Z1987 101),Z7137,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z723 u74 74),Z4644,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1392 91),Z6462,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2325 u111 111),Z7451,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3475⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z913,Z5093,Z913,Z913⟩,⟨(R u27 Z1560 27),Z6787,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R (R u116 (R Z2698 u100 100) 116) u120 120) u124 124)⟩,⟨⟨Z396,(R Z4028 u8 8),Z396,Z396⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5677 u124 124),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1787,(R (R Z6987 u47 47) u111 111),Z1787,Z1787⟩,(R u57 Z2950 57)⟩,⟨⟨Z634,Z4368,Z634,Z634⟩,⟨Z1235,Z6261,Z1235,Z1235⟩,⟨(R u57 Z2074 57),Z7305,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z771,(R (R Z4758 u8 8) u100 100),Z771,Z771⟩,⟨(R u91 Z1428 91),Z6510,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,(R (R Z7507 u47 47) u111 111),Z2368,Z2368⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z803 u8 8),(R Z4827 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1506,Z6580,Z1506,Z1506⟩,⟨(R u128 Z2477 128),Z7646,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3828,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z954 27),Z5146,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1623,Z6842,Z1623,Z1623⟩,(R u56 Z2807 56)⟩,⟨⟨(R u10 Z469 10),Z4132,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1135,Z5994,Z1135,Z1135⟩,⟨(R u37 Z1883 37),Z7070,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u10 Z677 10),Z4472,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u10 Z1319 10),Z6328,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2160,Z7368,Z2160,Z2160⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z823,(R Z4869 u8 8),Z823,Z823⟩,⟨Z1527,(R (R Z6683 u47 47) u111 111),Z1527,Z1527⟩,⟨(R u54 Z2548 54),(R (R Z7700 u47 47) u111 111),(R u54 Z2548 54),(R u54 Z2548 54)⟩⟩,⟨⟨(R Z323 u8 8),Z3866,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1011 u52 52),(R Z5330 u100 100),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u128 Z1648 128),Z6917,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u91 Z544 91),Z4212,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1182,Z6070,Z1182,Z1182⟩,⟨(R u101 Z1935 101),Z7110,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z700,(R Z4560 u100 100),Z700,Z700⟩,⟨(R u91 Z1378 91),Z6371,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z7426,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z885,Z4946,Z885,Z885⟩,⟨Z1543,Z6746,Z1543,Z1543⟩,⟨(R u116 Z2621 116),(R (R Z7771 u47 47) u111 111),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z384,(R Z3980 u8 8),Z384,Z384⟩,⟨(R u116 Z1033 116),Z5462,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1734 u38 38),Z6951,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z590 u44 44),Z4312,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u56 Z1208 56),(R (R Z6149 u47 47) u111 111),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2000 101),Z7146,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3233 u64 64)⟩,⟨⟨Z732,Z4688,Z732,Z732⟩,⟨(R u27 Z1398 27),Z6471,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2333,Z7459,Z2333,Z2333⟩,Z3489⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3764,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z921,Z5100,Z921,Z921⟩,⟨(R u27 Z1570 27),Z6795,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u54 (R u37 Z2706 37) 54)⟩,⟨⟨Z400,(R Z4048 u8 8),Z400,Z400⟩,⟨(R u54 Z1108 54),(R Z5712 u100 100),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R Z1812 u100 100),Z6995,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z2954 57)⟩,⟨⟨Z647,(R Z4384 u100 100),Z647,Z647⟩,⟨Z1244,(R (R Z6274 u47 47) u111 111),Z1244,Z1244⟩,⟨(R u121 Z2096 121),Z7312,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3317⟩,⟨⟨(R Z775 u111 111),(R (R Z4765 u8 8) u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1470,(R (R Z6516 u47 47) u111 111),Z1470,Z1470⟩,⟨Z2377,(R (R Z7526 u47 47) u111 111),Z2377,Z2377⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,(R Z4787 u8 8),Z781,Z781⟩,⟨(R u85 Z1482 85),Z6540,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2435,Z7537,Z2435,Z2435⟩⟩,⟨⟨Z178,Z3787,Z178,Z178⟩,⟨Z929,Z5109,Z929,Z929⟩,⟨(R u91 Z1585 91),(R (R Z6801 u47 47) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z4076,Z405,Z405⟩,⟨(R u54 Z1113 54),Z5960,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1819,(R (R Z7004 u47 47) u111 111),Z1819,Z1819⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z665 u69 69),Z4424,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1252 u120 120),Z6295,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u10 Z2126 10),(R (R Z7338 u47 47) u111 111),(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z810,(R Z4836 u8 8),Z810,Z810⟩,⟨Z1511,Z6608,Z1511,Z1511⟩,⟨Z2488,(R (R Z7655 u47 47) u111 111),Z2488,Z2488⟩⟩,⟨⟨(R Z272 u38 38),Z3835,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z977 91),Z5182,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1632 u64 64),Z6854,(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2832⟩,⟨⟨(R u10 Z480 10),(R Z4152 u100 100),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1156,Z6008,Z1156,Z1156⟩,⟨(R u101 Z1891 101),(R (R Z7077 u47 47) u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u10 Z682 10),Z4508,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1354 u74 74),Z6344,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2198 108),Z7386,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z829,(R (R Z4886 u8 8) u124 124),Z829,Z829⟩,⟨Z1532,Z6722,Z1532,Z1532⟩,⟨(R u116 Z2570 116),(R (R Z7725 u47 47) u111 111),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1016,(R Z5375 u100 100),Z1016,Z1016⟩,⟨Z1653,Z6926,Z1653,Z1653⟩,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z555 91),Z4248,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1188 85),Z6094,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1959 37),Z7119,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u54 Z3175 54)⟩,⟨⟨Z711,(R Z4584 u100 100),Z711,Z711⟩,⟨(R u91 Z1383 91),(R (R Z6383 u47 47) u111 111),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z7438,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z904,Z5074,Z904,Z904⟩,⟨Z1548,(R (R Z6774 u47 47) u111 111),Z1548,Z1548⟩,⟨Z2639,(R (R Z7803 u47 47) u111 111),Z2639,Z2639⟩⟩,⟨⟨Z389,(R Z4000 u8 8),Z389,Z389⟩,⟨(R u85 Z1072 85),Z5492,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1760 u100 100),Z6973,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u108 Z609 108),Z4328,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u56 Z1219 56),Z6238,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2058 u100 100) u120 120),(R (R Z7165 u47 47) u111 111),(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,(R u128 Z3246 128)⟩,⟨⟨Z751,(R Z4736 u8 8),Z751,Z751⟩,⟨(R u27 Z1403 27),(R (R Z6476 u47 47) u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z7477,Z2348,Z2348⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3601,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z789,(R (R Z4803 u8 8) u100 100),Z789,Z789⟩,⟨Z1496,Z6562,Z1496,Z1496⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7552 u47 47) u111 111),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z189 u100 100),Z3810,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z933,(R Z5117 u100 100),Z933,Z933⟩,⟨(R u91 Z1592 91),Z6823,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4096,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1123 85),Z5972,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7014,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z670 u69 69),Z4444,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6304,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2138 u44 44),(R (R Z7348 u47 47) u111 111),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z3353⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z815,(R (R Z4846 u8 8) u124 124),Z815,Z815⟩,⟨Z1516,(R (R Z6612 u47 47) u111 111),Z1516,Z1516⟩,⟨Z2511,Z7676,Z2511,Z2511⟩⟩,⟨⟨(R Z295 u69 69),Z3858,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z985,Z5199,Z985,Z985⟩,⟨(R u128 Z1641 128),(R (R Z6869 u47 47) u111 111),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u10 Z485 10),Z4168,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1170 u21 21),Z6022,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1896 101),Z7085,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z3124 57)⟩,⟨⟨Z686,Z4524,Z686,Z686⟩,⟨(R Z1358 u74 74),Z6356,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2250 108),Z7402,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z852 u21 21),(R (R Z4901 u8 8) u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1536,Z6732,Z1536,Z1536⟩,⟨(R u116 Z2582 116),Z7739,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3881,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u116 Z1025 116),Z5432,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6936,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2930 121)⟩,⟨⟨Z565,Z4268,Z565,Z565⟩,⟨Z1194,Z6116,Z1194,Z1194⟩,⟨(R u37 Z1971 37),Z7131,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z718 u74 74),(R Z4612 u124 124),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1388 91),Z6456,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),Z7445,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z909,Z5090,Z909,Z909⟩,⟨(R u27 Z1554 27),Z6783,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R (R u116 Z2695 116) u120 120) u124 124)⟩,⟨⟨Z393,(R Z4016 u8 8),Z393,Z393⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5548 u100 100) u124 124),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1765,Z6980,Z1765,Z1765⟩,(R u57 Z2947 57)⟩,⟨⟨Z618,Z4348,Z618,Z618⟩,⟨Z1230,Z6256,Z1230,Z1230⟩,⟨(R (R Z2062 u100 100) u120 120),Z7299,(R (R Z2062 u100 100) u120 120),(R (R Z2062 u100 100) u120 120)⟩,(R u128 Z3294 128)⟩,⟨⟨Z758,(R Z4754 u8 8),Z758,Z758⟩,⟨(R u91 Z1423 91),Z6496,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),Z7503,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z798 u8 8),(R (R Z4810 u8 8) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1503,Z6571,Z1503,Z1503⟩,⟨(R u108 Z2474 108),Z7641,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z193 u100 100),Z3817,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u27 Z941 27),Z5132,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1606,(R (R Z6834 u47 47) u111 111),Z1606,Z1606⟩,(R u54 Z2771 54)⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1129 85),Z5990,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1880 37),Z7053,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z674,Z4461,Z674,Z674⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6318,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2154 108),Z7360,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z820,(R (R Z4861 u8 8) u100 100),Z820,Z820⟩,⟨Z1524,(R (R Z6656 u47 47) u111 111),Z1524,Z1524⟩,⟨Z2537,(R (R Z7692 u47 47) u111 111),Z2537,Z2537⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨Z1001,(R Z5282 u124 124),Z1001,Z1001⟩,⟨(R u128 Z1645 128),Z6891,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2858⟩,⟨⟨(R u27 Z524 27),Z4196,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1178 85),Z6062,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7090 u47 47) u111 111),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z690 10),Z4548,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1371 27),Z6368,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z7409,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4924,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1540,Z6740,Z1540,Z1540⟩,⟨Z2594,(R (R Z7754 u47 47) u111 111),Z2594,Z2594⟩⟩,⟨⟨Z381,Z3886,Z381,Z381⟩,⟨Z1029,Z5443,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6941 u47 47) u111 111),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z577 10),Z4288,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1203,Z6136,Z1203,Z1203⟩,⟨(R u101 Z1988 101),Z7139,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3200 128)⟩,⟨⟨Z724,Z4652,Z724,Z724⟩,⟨(R u91 Z1393 91),Z6463,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z7453,Z2329,Z2329⟩,Z3479⟩⟩,⟨⟨⟨Z149,Z3760,Z149,Z149⟩,⟨Z914,Z5095,Z914,Z914⟩,⟨(R u27 Z1564 27),(R (R Z6788 u47 47) u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R (R u116 (R Z2699 u100 100) 116) u120 120) u124 124)⟩,⟨⟨Z397,(R Z4032 u8 8),Z397,Z397⟩,⟨Z1095,(R Z5708 u100 100),Z1095,Z1095⟩,⟨Z1788,Z6990,Z1788,Z1788⟩,(R u57 Z2951 57)⟩,⟨⟨Z639,Z4372,Z639,Z639⟩,⟨Z1238,Z6262,Z1238,Z1238⟩,⟨(R u57 Z2076 57),Z7308,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R Z772 u111 111),(R Z4759 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1446 u124 124),(R (R Z6513 u47 47) u111 111),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2371,Z7510,Z2371,Z2371⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z805,(R (R Z4828 u8 8) u100 100),Z805,Z805⟩,⟨Z1507,(R (R Z6582 u47 47) u111 111),Z1507,Z1507⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7647 u47 47) u111 111),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u91 Z967 91),Z5159,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1628 u64 64),(R (R Z6843 u47 47) u111 111),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u56 Z2811 56)⟩,⟨⟨(R u10 Z471 10),Z4136,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1138,Z5996,Z1138,Z1138⟩,⟨(R u37 Z1885 37),Z7071,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u10 Z678 10),(R Z4476 u100 100),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u10 Z1321 10),(R (R Z6330 u47 47) u111 111),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2168 u74 74),Z7371,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3380⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3660,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z825,(R Z4870 u8 8),Z825,Z825⟩,⟨Z1528,(R (R Z6684 u47 47) u111 111),Z1528,Z1528⟩,⟨(R u54 Z2558 54),Z7703,(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨(R Z324 u8 8),Z3868,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1012 u52 52),Z5341,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1649,Z6920,Z1649,Z1649⟩,(R u56 (R u54 Z2875 54) 56)⟩,⟨⟨(R u91 Z546 91),(R Z4216 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1183,Z6072,Z1183,Z1183⟩,⟨(R u101 Z1936 101),Z7112,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z3155⟩,⟨⟨Z701,(R Z4564 u100 100),Z701,Z701⟩,⟨(R u91 Z1379 91),Z6372,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z7428,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3721,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z887,(R Z4969 u100 100),Z887,Z887⟩,⟨Z1544,Z6764,Z1544,Z1544⟩,⟨(R u116 Z2623 116),Z7774,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z385,(R Z3984 u8 8),Z385,Z385⟩,⟨(R u116 Z1034 116),(R (R Z5470 u100 100) u124 124),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1735 u38 38),Z6953,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2939 121)⟩,⟨⟨Z596,Z4316,Z596,Z596⟩,⟨(R u56 Z1210 56),(R (R Z6150 u47 47) u111 111),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2011,(R (R Z7147 u47 47) u111 111),Z2011,Z2011⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z735,Z4692,Z735,Z735⟩,⟨(R u27 Z1399 27),Z6472,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2335,Z7462,Z2335,Z2335⟩,Z3491⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z922,Z5101,Z922,Z922⟩,⟨(R u27 Z1571 27),Z6796,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u54 (R u37 Z2708 37) 54)⟩,⟨⟨Z401,Z4052,Z401,Z401⟩,⟨Z1109,(R (R Z5714 u100 100) u124 124),Z1109,Z1109⟩,⟨(R Z1813 u100 100),(R (R Z6996 u47 47) u111 111),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2955 57)⟩,⟨⟨Z648,Z4388,Z648,Z648⟩,⟨Z1248,(R (R Z6276 u47 47) u111 111),Z1248,Z1248⟩,⟨(R u121 Z2106 121),(R (R Z7315 u47 47) u111 111),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3319⟩,⟨⟨(R Z776 u111 111),(R Z4766 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1472 u21 21),Z6526,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2378,Z7529,Z2378,Z2378⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,(R (R Z4789 u8 8) u100 100),Z783,Z783⟩,⟨(R u85 Z1487 85),Z6546,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2450,Z7540,Z2450,Z2450⟩⟩,⟨⟨Z179,Z3789,Z179,Z179⟩,⟨Z930,(R Z5112 u124 124),Z930,Z930⟩,⟨(R u91 Z1586 91),Z6804,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z4080,Z406,Z406⟩,⟨(R u54 Z1114 54),Z5966,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1822,Z7007,Z1822,Z1822⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z666 u69 69),Z4428,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1253 u120 120),Z6296,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2134,Z7341,Z2134,Z2134⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R Z4840 u8 8),Z811,Z811⟩,⟨Z1512,(R (R Z6609 u47 47) u111 111),Z1512,Z1512⟩,⟨(R u57 Z2490 57),Z7661,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z287,Z3839,Z287,Z287⟩,⟨(R u91 Z979 91),(R Z5190 u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1634,Z6857,Z1634,Z1634⟩,Z2843⟩,⟨⟨(R u10 Z481 10),Z4156,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1158,(R (R Z6010 u47 47) u111 111),Z1158,Z1158⟩,⟨(R u101 Z1892 101),Z7080,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z683 10),Z4512,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1355,Z6353,Z1355,Z1355⟩,⟨(R u108 Z2205 108),(R (R Z7390 u47 47) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z830,(R Z4887 u8 8),Z830,Z830⟩,⟨Z1533,Z6723,Z1533,Z1533⟩,⟨(R u116 Z2571 116),Z7733,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨Z1018,(R Z5380 u100 100),Z1018,Z1018⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6927 u47 47) u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z557 91),Z4256,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1189 85),Z6110,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1961 37),(R (R Z7123 u47 47) u111 111),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u54 Z3178 54)⟩,⟨⟨Z712,(R Z4588 u100 100),Z712,Z712⟩,⟨(R u91 Z1384 91),(R (R Z6384 u47 47) u111 111),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2299 u47 47),(R (R Z7439 u47 47) u111 111),(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z905,Z5077,Z905,Z905⟩,⟨Z1549,Z6777,Z1549,Z1549⟩,⟨Z2646,Z7806,Z2646,Z2646⟩⟩,⟨⟨Z390,(R Z4004 u8 8),Z390,Z390⟩,⟨(R u85 Z1073 85),(R Z5511 u100 100),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1761 u100 100),Z6974,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u108 Z610 108),(R Z4332 u100 100),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1222 u8 8),Z6248,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2059 u100 100),Z7293,(R Z2059 u100 100),(R Z2059 u100 100)⟩,Z3252⟩,⟨⟨Z752,(R Z4742 u8 8),Z752,Z752⟩,⟨(R u27 Z1404 27),Z6485,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),(R (R Z7481 u47 47) u111 111),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z790,(R Z4804 u8 8),Z790,Z790⟩,⟨Z1500,Z6564,Z1500,Z1500⟩,⟨(R (R Z2461 u44 44) u64 64),Z7555,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨(R Z190 u100 100),Z3811,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z934,(R Z5124 u124 124),Z934,Z934⟩,⟨(R u91 Z1596 91),(R (R Z6824 u47 47) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 (R u54 Z2764 54) 56)⟩,⟨⟨(R u1 Z417 1),Z4100,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1124 85),Z5974,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7022 u47 47) u111 111),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z671,Z4448,Z671,Z671⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6305,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2144 108),Z7353,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z817,(R Z4847 u8 8),Z817,Z817⟩,⟨Z1518,Z6622,Z1518,Z1518⟩,⟨(R u121 Z2516 121),(R (R Z7680 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3859,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,Z5209,Z989,Z989⟩,⟨(R u128 Z1642 128),Z6872,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R Z2855 u120 120)⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨(R u85 Z1175 85),Z6024,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1898 101),Z7086,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3129⟩,⟨⟨Z687,Z4528,Z687,Z687⟩,⟨(R u27 Z1363 27),Z6362,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2253 108),Z7403,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3415⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨(R u65 Z859 65),Z4904,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1537,Z6736,Z1537,Z1537⟩,⟨(R u116 Z2583 116),Z7742,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3883,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1026,(R Z5433 u100 100),Z1026,Z1026⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6937,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 Z567 10),Z4272,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1199,Z6124,Z1199,Z1199⟩,⟨(R u37 Z1974 37),(R (R Z7132 u47 47) u111 111),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3194⟩,⟨⟨(R Z719 u74 74),Z4616,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1389 91),Z6460,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z7447,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z910,Z5091,Z910,Z910⟩,⟨(R u27 Z1558 27),Z6784,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨⟨Z394,(R Z4020 u8 8),Z394,Z394⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5598 u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1773,Z6983,Z1773,Z1773⟩,(R u57 Z2948 57)⟩,⟨⟨Z621,(R Z4360 u124 124),Z621,Z621⟩,⟨Z1232,Z6258,Z1232,Z1232⟩,⟨(R (R Z2063 u100 100) u120 120),Z7301,(R (R Z2063 u100 100) u120 120),(R (R Z2063 u100 100) u120 120)⟩,(R u128 Z3300 128)⟩,⟨⟨Z761,(R Z4755 u8 8),Z761,Z761⟩,⟨(R u91 Z1425 91),Z6498,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),Z7504,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z799 u8 8),(R Z4811 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1504,Z6572,Z1504,Z1504⟩,⟨(R u128 Z2475 128),Z7643,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3823,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z945 27),Z5136,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1609,Z6837,Z1609,Z1609⟩,(R u54 (R Z2778 u38 38) 54)⟩,⟨⟨(R Z455 u74 74),Z4124,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1132,Z5991,Z1132,Z1132⟩,⟨(R u37 Z1881 37),(R (R Z7063 u47 47) u111 111),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z675,Z4464,Z675,Z675⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6320,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2155 108),Z7364,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3654,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z821,(R (R (R Z4865 u8 8) u100 100) u124 124),Z821,Z821⟩,⟨Z1525,(R (R Z6681 u47 47) u111 111),Z1525,Z1525⟩,⟨Z2541,Z7695,Z2541,Z2541⟩⟩,⟨⟨Z317,Z3863,Z317,Z317⟩,⟨Z1003,(R Z5317 u100 100),Z1003,Z1003⟩,⟨Z1646,(R (R Z6896 u47 47) u111 111),Z1646,Z1646⟩,(R u56 (R u54 Z2862 54) 56)⟩,⟨⟨(R u27 Z531 27),Z4204,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1180,Z6066,Z1180,Z1180⟩,⟨(R u101 Z1932 101),Z7093,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z691,Z4552,Z691,Z691⟩,⟨(R u27 Z1372 27),Z6369,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z7424,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4925,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1541,Z6742,Z1541,Z1541⟩,⟨(R Z2616 u52 52),Z7757,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z382,(R Z3976 u8 8),Z382,Z382⟩,⟨(R u116 Z1030 116),Z5452,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1712,Z6944,Z1712,Z1712⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z579 10),(R Z4304 u124 124),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u56 Z1205 56),Z6138,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1996 101),(R (R Z7140 u47 47) u111 111),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z3203⟩,⟨⟨Z726,Z4668,Z726,Z726⟩,⟨(R u27 Z1395 27),Z6464,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2330,Z7455,Z2330,Z2330⟩,Z3483⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨Z918,Z5096,Z918,Z918⟩,⟨(R u27 Z1565 27),Z6791,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2700⟩,⟨⟨Z398,(R (R Z4040 u8 8) u124 124),Z398,Z398⟩,⟨Z1106,(R Z5710 u100 100),Z1106,Z1106⟩,⟨Z1789,Z6992,Z1789,Z1789⟩,(R u57 Z2952 57)⟩,⟨⟨Z640,Z4376,Z640,Z640⟩,⟨Z1239,Z6264,Z1239,Z1239⟩,⟨Z2086,Z7310,Z2086,Z2086⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R Z773 u111 111),(R Z4761 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1447,(R (R Z6514 u47 47) u111 111),Z1447,Z1447⟩,⟨Z2374,Z7513,Z2374,Z2374⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z806,(R Z4831 u8 8),Z806,Z806⟩,⟨Z1508,(R (R Z6584 u47 47) u111 111),Z1508,Z1508⟩,⟨(R u108 Z2479 108),Z7650,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3830,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z5163,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1629 u64 64),Z6846,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u56 Z2813 56)⟩,⟨⟨(R u10 Z472 10),Z4140,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1147 u118 118),Z5998,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7073,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z679,Z4480,Z679,Z679⟩,⟨(R u10 Z1324 10),(R (R Z6332 u47 47) u111 111),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2170,(R (R Z7372 u47 47) u111 111),Z2170,Z2170⟩,Z3382⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3661,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z826,(R Z4874 u8 8),Z826,Z826⟩,⟨Z1529,Z6713,Z1529,Z1529⟩,⟨(R u54 Z2559 54),(R (R Z7707 u47 47) u111 111),(R u54 Z2559 54),(R u54 Z2559 54)⟩⟩,⟨⟨Z326,Z3872,Z326,Z326⟩,⟨(R Z1013 u52 52),(R Z5353 u100 100),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1650 128),Z6921,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u91 Z548 91),Z4220,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1184,Z6078,Z1184,Z1184⟩,⟨(R u101 Z1938 101),(R (R Z7113 u47 47) u111 111),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3158⟩,⟨⟨Z705,(R Z4568 u100 100),Z705,Z705⟩,⟨(R u91 Z1380 91),Z6378,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,(R (R Z7429 u47 47) u111 111),Z2276,Z2276⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z894,(R Z5002 u100 100),Z894,Z894⟩,⟨Z1545,Z6765,Z1545,Z1545⟩,⟨(R u116 Z2626 116),(R (R Z7782 u47 47) u111 111),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z386,(R Z3988 u8 8),Z386,Z386⟩,⟨(R u116 Z1035 116),(R Z5471 u100 100),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1737 u38 38),(R (R Z6954 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u108 Z598 108),Z4320,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1212,(R (R Z6151 u47 47) u111 111),Z1212,Z1212⟩,⟨(R u56 Z2028 56),Z7150,(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z738,(R Z4724 u124 124),Z738,Z738⟩,⟨(R u27 Z1400 27),(R (R Z6473 u47 47) u111 111),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R (R Z7463 u47 47) u111 111),Z2341,Z2341⟩,Z3493⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3780,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z924,Z5104,Z924,Z924⟩,⟨(R u27 Z1572 27),Z6797,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2738 101)⟩,⟨⟨Z402,Z4056,Z402,Z402⟩,⟨(R u54 Z1110 54),(R Z5715 u100 100),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R Z1814 u100 100),Z6999,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2956 57)⟩,⟨⟨Z654,Z4400,Z654,Z654⟩,⟨(R Z1249 u120 120),Z6286,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2112,Z7333,Z2112,Z2112⟩,Z3321⟩,⟨⟨Z777,(R Z4767 u8 8),Z777,Z777⟩,⟨(R u85 Z1475 85),Z6534,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2379,Z7531,Z2379,Z2379⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,(R Z4800 u8 8),Z784,Z784⟩,⟨(R u85 Z1488 85),(R (R Z6550 u47 47) u111 111),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z7541 u47 47) u111 111),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z184,Z3791,Z184,Z184⟩,⟨Z931,Z5113,Z931,Z931⟩,⟨(R u91 Z1590 91),Z6819,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 (R u54 Z2754 54) 56)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4084 u100 100),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u54 Z1115 54),Z5968,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1825,Z7010,Z1825,Z1825⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z668 u69 69),(R Z4432 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6301,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u10 Z2135 10),Z7343,(R u10 Z2135 10),(R u10 Z2135 10)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z812,(R Z4842 u8 8),Z812,Z812⟩,⟨Z1513,(R (R Z6610 u47 47) u111 111),Z1513,Z1513⟩,⟨(R u57 Z2499 57),(R (R Z7662 u47 47) u111 111),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,⟨(R u91 Z980 91),Z5192,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1636 128),(R (R Z6858 u47 47) u111 111),(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2850⟩,⟨⟨(R u10 Z482 10),Z4160,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1167,(R (R Z6011 u47 47) u111 111),Z1167,Z1167⟩,⟨(R u101 Z1894 101),Z7083,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z684 10),(R Z4516 u100 100),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1356 u74 74),Z6354,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2211,Z7399,Z2211,Z2211⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z833 1),(R (R Z4891 u8 8) u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1534,(R (R Z6726 u47 47) u111 111),Z1534,Z1534⟩,⟨Z2577,Z7735,Z2577,Z2577⟩⟩,⟨⟨(R Z347 u69 69),Z3879,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u116 Z1019 116),(R Z5421 u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6932,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z558 91),Z4260,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1190 85),Z6112,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1962 37),Z7126,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3181 u64 64)⟩,⟨⟨Z713,Z4596,Z713,Z713⟩,⟨(R u91 Z1385 91),Z6394,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),Z7442,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z906,(R Z5078 u100 100),Z906,Z906⟩,⟨Z1552,Z6779,Z1552,Z1552⟩,⟨(R u116 Z2677 116),(R (R Z7810 u47 47) u111 111),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z391,(R Z4008 u8 8),Z391,Z391⟩,⟨(R u85 Z1077 85),(R Z5532 u100 100),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1762 u100 100),Z6976,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 Z611 108),Z4336,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1228,Z6250,Z1228,Z1228⟩,⟨(R (R Z2060 u100 100) u120 120),Z7296,(R (R Z2060 u100 100) u120 120),(R (R Z2060 u100 100) u120 120)⟩,(R Z3263 u111 111)⟩,⟨⟨Z753,(R Z4751 u8 8),Z753,Z753⟩,⟨(R u91 Z1421 91),Z6486,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),Z7501,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z793,(R Z4806 u8 8),Z793,Z793⟩,⟨Z1501,Z6569,Z1501,Z1501⟩,⟨(R u108 Z2472 108),(R (R Z7559 u47 47) u111 111),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z191 u100 100),Z3813,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z935,Z5125,Z935,Z935⟩,⟨(R u91 Z1597 91),Z6827,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 (R u54 Z2766 54) 56)⟩,⟨⟨(R u65 Z443 65),(R Z4112 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1126 85),Z5982,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7025,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z672 10),Z4452,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6307,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2145 108),Z7356,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3651,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z818,(R Z4852 u8 8),Z818,Z818⟩,⟨Z1519,Z6624,Z1519,Z1519⟩,⟨(R u121 Z2523 121),Z7688,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3860,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z992,(R Z5258 u100 100),Z992,Z992⟩,⟨Z1643,(R (R Z6876 u47 47) u111 111),Z1643,Z1643⟩,(R Z2856 u120 120)⟩,⟨⟨(R u27 Z518 27),(R Z4180 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1176 85),Z6044,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1899 101),Z7087,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z688 10),Z4532,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1364 27),Z6364,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2256 108),Z7405,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4912,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1538,Z6737,Z1538,Z1538⟩,⟨Z2587,(R (R Z7743 u47 47) u111 111),Z2587,Z2587⟩⟩,⟨⟨(R Z352 u69 69),Z3884,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1027,Z5437,Z1027,Z1027⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6938,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z570,(R Z4276 u100 100),Z570,Z570⟩,⟨Z1201,Z6130,Z1201,Z1201⟩,⟨(R u101 Z1985 101),Z7135,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z720 u74 74),Z4620,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1390 91),Z6461,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R (R Z7448 u47 47) u111 111),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3472⟩⟩,⟨⟨⟨Z139,Z3749,Z139,Z139⟩,⟨Z911,(R Z5092 u100 100),Z911,Z911⟩,⟨(R u27 Z1559 27),Z6785,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩,⟨⟨Z395,(R Z4024 u8 8),Z395,Z395⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5653 u100 100),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1786,Z6986,Z1786,Z1786⟩,(R u57 Z2949 57)⟩,⟨⟨Z631,Z4364,Z631,Z631⟩,⟨Z1233,Z6260,Z1233,Z1233⟩,⟨(R u57 Z2067 57),(R (R Z7302 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3306 128)⟩,⟨⟨Z764,(R Z4756 u8 8),Z764,Z764⟩,⟨(R u91 Z1426 91),Z6500,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,Z7506,Z2367,Z2367⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,(R Z4814 u8 8),Z800,Z800⟩,⟨Z1505,Z6578,Z1505,Z1505⟩,⟨Z2476,Z7644,Z2476,Z2476⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3824,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z951 27),(R Z5138 u100 100),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1620,Z6840,Z1620,Z1620⟩,Z2806⟩,⟨⟨(R u10 Z463 10),Z4128,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1133,Z5992,Z1133,Z1133⟩,⟨(R u37 Z1882 37),Z7068,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z676 10),Z4468,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1307,Z6326,Z1307,Z1307⟩,⟨(R u108 Z2157 108),(R (R Z7365 u47 47) u111 111),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z822,(R (R Z4866 u8 8) u100 100),Z822,Z822⟩,⟨Z1526,(R (R Z6682 u47 47) u111 111),Z1526,Z1526⟩,⟨(R u54 Z2547 54),Z7699,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R Z322 u8 8),Z3864,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1006,(R Z5324 u124 124),Z1006,Z1006⟩,⟨(R u128 Z1647 128),Z6899,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u56 (R u54 Z2863 54) 56)⟩,⟨⟨(R u91 Z541 91),Z4208,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1181,Z6068,Z1181,Z1181⟩,⟨(R u101 Z1933 101),Z7108,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z699,(R Z4556 u100 100),Z699,Z699⟩,⟨(R u27 Z1377 27),Z6370,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z7425,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z883,(R Z4927 u100 100),Z883,Z883⟩,⟨Z1542,(R (R Z6743 u47 47) u111 111),Z1542,Z1542⟩,⟨(R Z2618 u52 52),(R (R Z7761 u47 47) u111 111),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z383,(R Z3979 u8 8),Z383,Z383⟩,⟨(R u116 Z1031 116),(R Z5454 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1726,Z6947,Z1726,Z1726⟩,(R u121 Z2936 121)⟩,⟨⟨Z582,Z4308,Z582,Z582⟩,⟨Z1206,Z6140,Z1206,Z1206⟩,⟨(R u101 Z1997 101),Z7143,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z3209 u118 118)⟩,⟨⟨Z729,(R Z4684 u124 124),Z729,Z729⟩,⟨(R u27 Z1396 27),Z6469,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2332,(R (R Z7456 u47 47) u111 111),Z2332,Z2332⟩,Z3486⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z920,(R Z5099 u124 124),Z920,Z920⟩,⟨(R u27 Z1566 27),Z6794,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u54 (R u37 Z2703 37) 54)⟩,⟨⟨Z399,(R Z4044 u8 8),Z399,Z399⟩,⟨Z1107,(R Z5711 u100 100),Z1107,Z1107⟩,⟨Z1791,Z6993,Z1791,Z1791⟩,(R u57 Z2953 57)⟩,⟨⟨Z643,Z4380,Z643,Z643⟩,⟨Z1241,Z6270,Z1241,Z1241⟩,⟨(R u121 Z2093 121),Z7311,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R Z774 u111 111),(R Z4762 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1469 u21 21),(R (R Z6515 u47 47) u111 111),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2376,(R (R Z7517 u47 47) u111 111),Z2376,Z2376⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R Z4832 u8 8),Z808,Z808⟩,⟨Z1509,Z6594,Z1509,Z1509⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7652,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3831,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R Z5180 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1630 u64 64),Z6848,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u56 Z2815 56)⟩,⟨⟨(R u10 Z475 10),Z4144,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1148,Z6000,Z1148,Z1148⟩,⟨(R u101 Z1889 101),Z7074,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3105⟩,⟨⟨Z680,Z4492,Z680,Z680⟩,⟨Z1329,Z6342,Z1329,Z1329⟩,⟨(R (R Z2193 u44 44) u47 47),Z7375,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z827,(R Z4876 u8 8),Z827,Z827⟩,⟨Z1530,Z6719,Z1530,Z1530⟩,⟨(R u54 Z2560 54),(R (R Z7718 u47 47) u111 111),(R u54 Z2560 54),(R u54 Z2560 54)⟩⟩,⟨⟨Z331,Z3873,Z331,Z331⟩,⟨(R Z1014 u52 52),Z5354,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1651 128),Z6922,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u57 Z2919 57)⟩,⟨⟨(R u91 Z550 91),Z4232,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1186 85),(R (R Z6082 u47 47) u111 111),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1940 101),Z7116,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u54 Z3166 54)⟩,⟨⟨Z706,(R Z4572 u100 100),Z706,Z706⟩,⟨(R u91 Z1381 91),Z6380,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2281 37),Z7432,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z898,(R Z5014 u100 100),Z898,Z898⟩,⟨Z1546,Z6767,Z1546,Z1546⟩,⟨(R u116 Z2627 116),Z7785,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z387,(R Z3992 u8 8),Z387,Z387⟩,⟨Z1036,Z5474,Z1036,Z1036⟩,⟨Z1758,Z6957,Z1758,Z1758⟩,(R u121 Z2941 121)⟩,⟨⟨(R u108 Z600 108),Z4324,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u56 Z1214 56),(R (R Z6152 u47 47) u111 111),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7158 u47 47) u111 111),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z747 u47 47),(R Z4728 u124 124),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1401 27),(R (R Z6474 u47 47) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z7466,Z2342,Z2342⟩,Z3495⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3784,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z925,(R Z5105 u100 100),Z925,Z925⟩,⟨(R u91 Z1580 91),Z6798,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2740 101)⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,⟨(R u54 Z1111 54),Z5954,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R Z1815 u100 100),Z7001,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2977 121)⟩,⟨⟨Z656,(R Z4412 u124 124),Z656,Z656⟩,⟨(R Z1250 u120 120),Z6293,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2117,Z7335,Z2117,Z2117⟩,Z3322⟩,⟨⟨Z778,(R Z4768 u8 8),Z778,Z778⟩,⟨Z1476,Z6536,Z1476,Z1476⟩,⟨Z2380,Z7533,Z2380,Z2380⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34728 ok34728)
