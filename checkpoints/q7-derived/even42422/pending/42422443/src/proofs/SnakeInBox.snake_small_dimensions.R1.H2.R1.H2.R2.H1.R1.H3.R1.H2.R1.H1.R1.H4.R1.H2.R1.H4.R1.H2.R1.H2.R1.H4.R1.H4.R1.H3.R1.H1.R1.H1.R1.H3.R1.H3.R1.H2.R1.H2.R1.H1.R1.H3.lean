import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 57349) (lf 57349)) (node (lf 7084274890716363292816) (lf 9150359763266782461976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472861) (lf 1080987069293920352) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 8117306059743079727116) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 6789194545579406164104) (lf 9150449837458353291292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125358554284164) (lf 1112492471449255948) (lf 125358554284164) (lf 125358554284164)) (node (lf 132507057873069) (lf 108861986488346) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268893319) (lf 1080987063388209219) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622125) (lf 9150449844055423057960) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820755) (lf 13289021510) (lf 6241820755) (lf 6241820755)) (node (lf 16443547861) (lf 140748226822176) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682651) (lf 123158725263456) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515577) (lf 9150611975841031946284) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 8191093033839028895752) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 12617318460) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3162395) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 1080973871933161496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 9150666041026793046100) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 8117459182130410602508) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 13892968593) (lf 3178845) (lf 13892968593) (lf 13892968593)) (node (lf 128655344124076) (lf 9372062967922403770396) (lf 128655344124076) (lf 128655344124076)) (node (lf 114912455614601) (lf 1112497969947000858) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722695729) (lf 129752707727386) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715631349897) (lf 1116976280136253464) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849681) (lf 8486466136592473571368) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108007568553853078) (lf 1153035862407045200) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 108862657576996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52231030448159) (lf 1135030261064368224) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416524441) (lf 8855392017465150701620) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162959) (lf 7674737322161552801800) (lf 123710025162959) (lf 123710025162959)) (node (lf 70927023841377) (lf 122059079008326) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 9298167903037351002136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862567457) (lf 9372063005305799114848) (lf 70922862567457) (lf 70922862567457)) (node (lf 66528037642341) (lf 8707863078881247084556) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879587985) (lf 3309929) (lf 11879587985) (lf 11879587985)) (node (lf 12685025453) (lf 6641602578033813061672) (lf 12685025453) (lf 12685025453)) (node (lf 14027448519) (lf 1062947929088426016) (lf 14027448519) (lf 14027448519)) (node (lf 140753663295664) (lf 8707655924293503942688) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 102815008776339) (lf 963862688898400296) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482931) (lf 9298239969427482083368) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 7674737344151785357360) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749213) (lf 6641530511643681980440) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 8855446063959214129210) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338129) (lf 120955406614536) (lf 6510338129) (lf 6510338129)) (node (lf 70926620958785) (lf 1062963868517335120) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1188972293469052932) (lf 3440955) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8486285992611741450374) (lf 9371702679952213475356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695649) (lf 1112497968739041288) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056427) (lf 90170288537626) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 130304812884133) (lf 8855247895680004816936) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353681) (lf 1112511165563125808) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 8707800039481580060704) (lf 1859795) (lf 1859795))) (node (node (lf 6241361947) (lf 837768496401563700) (lf 6241361947) (lf 6241361947)) (node (lf 93696104730989123072213014) (lf 8855301941074556616748) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 8117261021547782684680) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 8707863098672456384560) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357598865) (lf 7895963151853741735960) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570810909) (lf 9150593972437638709312) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212113) (lf 84671790792716) (lf 123710025212113) (lf 123710025212113)) (node (lf 141303956250849) (lf 1153043558988316766) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 155655) (lf 155655)) (node (lf 8265006124671624741008) (lf 7896017195049270280216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905906333) (lf 1117018065336205412) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 7305703363693911605260) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887652997285959254020) (lf 3244363) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828759099802173576) (lf 1117002669220626460) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027736550504854511682) (lf 936825696293617676) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104396091621) (lf 936833391868379162) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671546503) (lf 756688309945958424) (lf 10671546503) (lf 10671546503)) (node (lf 62126769446957) (lf 1026930677478359080) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804051) (lf 990906275217506384) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 8117360116132747804708) (lf 1040503) (lf 1040503))) (node (node (lf 103914654638221) (lf 139651399680126) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362543145) (lf 9372062976718496792620) (lf 4362543145) (lf 4362543145)) (node (lf 1135028616763703452) (lf 7305703361494888349704) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634616894) (lf 8191291226307494019142) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483134469) (lf 3293467) (lf 2483134469) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 8412670144302153367576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 8855464093750886432854) (lf 12953575599) (lf 12953575599)) (node (lf 13208400238713586335782) (lf 108861046964236) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 95668115996806) (lf 3293533) (lf 95668115996806) (lf 95668115996806)) (node (lf 33538393350181) (lf 7895981169550786134046) (lf 33538393350181) (lf 33538393350181)) (node (lf 876623) (lf 12013748250) (lf 876623) (lf 876623)) (node (lf 70926084153425) (lf 6936714450018637217824) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 101165338640520) (lf 963856091828633628) (lf 101165338640520) (lf 101165338640520)) (node (lf 132504104607917) (lf 8412724196293774934056) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967255) (lf 16577708126) (lf 8120967255) (lf 8120967255)) (node (lf 2056315) (lf 8707800041680603316260) (lf 2056315) (lf 2056315))) (node (node (lf 10805829783) (lf 1080990364070707302) (lf 10805829783) (lf 10805829783)) (node (lf 1531963) (lf 8412724202890844700724) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 8707754990291166740488) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808577) (lf 1153030364848783430) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 11208302727) (lf 11208302727)) (node (lf 3154452519) (lf 8855473066865280729112) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241696) (lf 9150666049822886068324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 1152998479011577868) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 97316510998665) (lf 3195245) (lf 97316510998665) (lf 97316510998665)) (node (lf 11611185293) (lf 8264916056523206393896) (lf 11611185293) (lf 11611185293)) (node (lf 1695943) (lf 806241101328810020) (lf 1695943) (lf 1695943)) (node (lf 2023669) (lf 846764697855688736) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759250) (lf 1080956279210246184) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 7674476113383164837896) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 8707755012281399296048) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293663) (lf 8264843990133075312664) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 1008916280579457088) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 1062924286098735112) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002353) (lf 9445795929609149972560) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 92919001391241) (lf 3277117) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786647049) (lf 8855211860285916020764) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545760) (lf 98415418343432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930565189677) (lf 8117360110635189665818) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5704491033) (lf 3416479) (lf 5704491033) (lf 5704491033)) (node (lf 1433647) (lf 7896044225443127574568) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 12013928496) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 990879885931806752) (lf 2007157) (lf 2007157))) (node (node (lf 2214830093) (lf 864793392700719162) (lf 2214830093) (lf 2214830093)) (node (lf 1515671) (lf 7896161321232462676012) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 6493974564656153624584) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 129754184122416) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 123705863954577) (lf 8855193843688383250456) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187741) (lf 8855473088855513284672) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025113761) (lf 7305631306099873546252) (lf 123710025113761) (lf 123710025113761)) (node (lf 9482770506747171700960) (lf 1153051255569743976) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 8855274908481676066840) (lf 1351843) (lf 1351843)) (node (lf 9298023808194401632412) (lf 1135039060915486832) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930430971941) (lf 792710507210866700) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 85771571798148) (lf 3244369) (lf 85771571798148) (lf 85771571798148)) (node (lf 15772016813) (lf 8412724189696705167388) (lf 15772016813) (lf 15772016813)) (node (lf 127008023044231) (lf 135799082123276) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135039063399416036) (lf 990876587396923418) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1253401) (lf 837753103238774808) (lf 1253401) (lf 1253401)) (node (lf 11216124826914795126824) (lf 1135017068535447592) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839151175) (lf 135803645526096) (lf 5839151175) (lf 5839151175)) (node (lf 2023655) (lf 7305757420083579682852) (lf 2023655) (lf 2023655))) (node (node (lf 846764701413228684) (lf 1117009265485086804) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8120639513) (lf 8855274923874838855732) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 792708308187611144) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061709118619870) (lf 9445669823322025230406) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1122437) (lf 3211553) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 8486466127796380549144) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 9298239994716249522262) (lf 12819325087) (lf 12819325087)) (node (lf 135255433986214) (lf 936825695286984716) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 113261375897734) (lf 3244383) (lf 113261375897734) (lf 113261375897734)) (node (lf 59927477755949) (lf 8855301933377975222302) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 1112492472791433248) (lf 1794255) (lf 1794255)) (node (lf 141303419347153) (lf 8191093047033168429088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 85231410240267290920763402) (lf 1134992877669023772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855234388183685070992) (lf 9371954888128416448552) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510256153) (lf 140746079141939) (lf 6510256153) (lf 6510256153)) (node (lf 8523833451) (lf 8707854084876131860516) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579287) (lf 1144046256412147824) (lf 10671579287) (lf 10671579287)) (node (lf 12685107355) (lf 9298167918430513791028) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161129118) (lf 8191291192222633558024) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889590897) (lf 990906274210873424) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1630343) (lf 3375413) (lf 1630343) (lf 1630343)) (node (lf 11745435815) (lf 6198817663272125448220) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744801) (lf 9372081028500401651824) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925227) (lf 7305631313796454940698) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 3285391) (lf 114909770817673) (lf 114909770817673)) (node (lf 15906218125) (lf 9371720700947792756776) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 98417297391652) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007219) (lf 8191246169420499304480) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 810742500590780460) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103916265447589) (lf 8264952087519248678956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 8707493781512778776584) (lf 14832853147) (lf 14832853147)) (node (lf 70926889361469) (lf 936845486496284720) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756950164884652056) (lf 8264852997332330070040) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977645) (lf 8855392024062220468288) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321697) (lf 9445795890026731372552) (lf 6510321697) (lf 6510321697)) (node (lf 141304358904001) (lf 9445732885811436437596) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 9150395794262824747036) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 12013600776) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 7305757414586021543962) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182981046451145162756) (lf 3383707) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 12819243183) (lf 9150422822457658785832) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 12617932860) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 999887085186564128) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521677) (lf 954868683783176256) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466519) (lf 8265105209906579554348) (lf 1466519) (lf 1466519)) (node (lf 139103322218715) (lf 8191075019440519381000) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 8191246184813662093372) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863938201) (lf 6641602569237720039448) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399599773) (lf 9298276011418640646208) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474209) (lf 720652913172807692) (lf 141302345474209) (lf 141302345474209)) (lf 9482770504547611443392)))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8855301930079440338968) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 9150548947436481200212) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 8117414146134136815628) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497351) (lf 3227987) (lf 10671497351) (lf 10671497351)) (node (lf 15772016803) (lf 9371954881531346681884) (lf 15772016803) (lf 15772016803)) (node (lf 1035945575462789254) (lf 9396215820) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1135039063399366828) (lf 8707863086577828479002) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 204809) (lf 963853892805378072) (lf 204809) (lf 204809)) (node (lf 97318524526737) (lf 8855392010868080934952) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 1112518864292118608) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032761) (lf 7674737337554715590692) (lf 8121032761) (lf 8121032761))) (node (node (lf 990895282651873420) (lf 1117010364996714582) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622837) (lf 8855301945472603127860) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664186958) (lf 8117414143935113560072) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1148555360443547838) (lf 120959567364166) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1105927) (lf 3522851) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 8412724187497681911832) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 9150666047623862812768) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498665) (lf 990868890815528972) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940557) (lf 3514795) (lf 14026940557) (lf 14026940557)) (node (lf 59926403915789) (lf 8265105202209998159902) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 936836691409895456) (lf 1695823) (lf 1695823)) (node (lf 140753663525072) (lf 7674638256163890004000) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 87421711769747) (lf 837761899331797032) (lf 87421711769747) (lf 87421711769747)) (node (lf 434227) (lf 9298185926231953539112) (lf 434227) (lf 434227)) (node (lf 1549291054145634328) (lf 17181335680) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599019) (lf 129753378816036) (lf 16980599019) (lf 16980599019))) (node (node (lf 14966841503) (lf 5829873772398985314328) (lf 14966841503) (lf 14966841503)) (node (lf 9224227824150620029082) (lf 7896071256936496496698) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 9445669789237164769288) (lf 6510338141) (lf 6510338141)) (node (lf 70926889525313) (lf 999913473465630800) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 900812294920142876) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 1112479277041090568) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906726115) (lf 6493992588950267789338) (lf 15906726115) (lf 15906726115))) (node (node (lf 221203) (lf 3539315) (lf 221203) (lf 221203)) (node (lf 103915728511117) (lf 900818892795314216) (lf 103915728511117) (lf 103915728511117)) (node (lf 184725470445649) (lf 891811144321777712) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023603) (lf 9445624766435030515744) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 954857688666898476) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759972) (lf 8855274919476792344620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 6493947543058389352456) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 990888682024828976) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357631641) (lf 6862945483724127797272) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311917) (lf 9150548936441364922432) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838161) (lf 6936669403027247153164) (lf 8657838161) (lf 8657838161)) (node (lf 141304224751809) (lf 129757136912476) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7379454317793767399558) (lf 3547567) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716705222821) (lf 900825489059872796) (lf 101716705222821) (lf 101716705222821)) (node (lf 15369576581) (lf 1112477078286237708) (lf 15369576581) (lf 15369576581)) (node (lf 13429788191944845590572) (lf 7674737332057157451802) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1237015) (lf 3277185) (lf 1237015) (lf 1237015)) (node (lf 1433767) (lf 8265006128515753967656) (lf 1433767) (lf 1433767)) (node (lf 14698569875) (lf 1112510067527876678) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 1062937480238268448) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241624093) (lf 1116998270368809024) (lf 6241624093) (lf 6241624093)) (node (lf 1368215) (lf 8855446056262632734764) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 6936714436824497684488) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 114361826410556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 106113677861009) (lf 7822194189957278826520) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557138589) (lf 1008923977697722454) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564941984) (lf 6493992581253686394892) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 155653) (lf 155653)) (node (lf 8264866511433774596240) (lf 9297933715856727310360) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103915996946589) (lf 1117015866312949856) (lf 103915996946589) (lf 103915996946589)) (node (lf 15772459235) (lf 8707601870102859120652) (lf 15772459235) (lf 15772459235))) (node (node (lf 1206980094170578948) (lf 3342663) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 828759099802173604) (lf 1008916278163537948) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15302557828) (lf 891811141905858572) (lf 15302557828) (lf 15302557828)) (node (lf 139104127639781) (lf 9445624763136495632410) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429659287) (lf 1135030259721961483) (lf 14429659287) (lf 14429659287)) (node (lf 62125695688749) (lf 9298023796645367906344) (lf 62125695688749) (lf 62125695688749)) (node (lf 7852499029) (lf 16577511494) (lf 7852499029) (lf 7852499029)) (node (lf 16443547829) (lf 6936768495413189017636) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914386186381) (lf 131954818285680) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543157) (lf 9150666019036560490540) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 8707601867903835865096) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872510601273245884) (lf 129754989428796) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 88255274414894044227608610) (lf 1117002668952191000) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 8855446079352376918102) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 8191246158425383026700) (lf 1892455) (lf 1892455))) (node (node (lf 11745353863) (lf 3195229) (lf 11745353863) (lf 11745353863)) (node (lf 128655344107682) (lf 9372080982320913285148) (lf 128655344107682) (lf 128655344107682)) (node (lf 14027399305) (lf 936847139119169562) (lf 14027399305) (lf 14027399305)) (node (lf 70926084186193) (lf 9445795899922336022554) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 828750302635278472) (lf 1134990678645768216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766697) (lf 8855401018067335692328) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272597) (lf 1153057308252569680) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284664) (lf 9445624768634053771300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960982613844549654) (lf 1144037460319125600) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 16711622825) (lf 8412679166894570913844) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862871) (lf 8117459179931387346952) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841345) (lf 9445732873716808532038) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 9371954879332323426328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 9372081019704308629600) (lf 70922862534705) (lf 70922862534705)) (node (lf 62129454227497) (lf 122055186694156) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14027071633) (lf 3391851) (lf 14027071633) (lf 14027071633)) (node (lf 11879686285) (lf 7084324435803647606824) (lf 11879686285) (lf 11879686285)) (node (lf 14966989007) (lf 12013797408) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011597390000) (lf 96767761055776) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120407194820755) (lf 1008898685172187176) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532083) (lf 9372026945722454507560) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 6493884492663606050824) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 8117459201921619902512) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793629) (lf 7084252369413516525592) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311931) (lf 9298167921729048674362) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838175) (lf 999873891047030792) (lf 8657838175) (lf 8657838175)) (node (lf 70926084087873) (lf 13959495760) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 92919001325703) (lf 3506491) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 936847137911209992) (lf 141300197630113) (lf 141300197630113)) (node (lf 1941613) (lf 6936768489915630878746) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 130303739076749) (lf 9150395800859894513704) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670280) (lf 98418102698032) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1859763) (lf 114359947362336) (lf 1859763) (lf 1859763))) (node (node (lf 33537051025421) (lf 864790094165835828) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515699) (lf 9150449846254446313516) (lf 1515699) (lf 1515699)) (node (lf 68725718556701) (lf 8707556831907562078216) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 122057602613296) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910169) (lf 8264898033328603856920) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 9298167925027583557696) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490653) (lf 6051252709085342334988) (lf 141302345490653) (lf 141302345490653)) (node (lf 141303956250817) (lf 129757271130206) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 286727) (lf 3195149) (lf 286727) (lf 286727)) (node (lf 8265006124671490523280) (lf 8264952076524132401176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7084401006900703232156) (lf 1080990367828803686) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772442787) (lf 7674638245168773726220) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3260747) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099802157192) (lf 8265105201110486532124) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12027664488512300269574) (lf 1112503466565697548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507057823917) (lf 8707800036183045177370) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14429708439) (lf 774702708455473176) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446953) (lf 1035937876733116456) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443482325) (lf 999913478498795600) (lf 16443482325) (lf 16443482325)) (node (lf 974951) (lf 8191147092427720228900) (lf 974951) (lf 974951))) (node (node (lf 121506840682637) (lf 963886878154211412) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362543129) (lf 8265006131814288850990) (lf 4362543129) (lf 4362543129)) (node (lf 1135030266232471708) (lf 7674638242969750470664) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304358985951) (lf 936857581124190278) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 303109) (lf 3326235) (lf 303109) (lf 303109)) (node (lf 88255274414894044227608580) (lf 8855392002071987912728) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 8855473100950141190230) (lf 12953575583) (lf 12953575583)) (node (lf 135255434215622) (lf 9445624755439914237964) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 113260302041222) (lf 3342685) (lf 113260302041222) (lf 113260302041222)) (node (lf 26941055082509) (lf 8264916051025648255006) (lf 26941055082509) (lf 26941055082509)) (node (lf 647179) (lf 16577151002) (lf 647179) (lf 647179)) (node (lf 70926084153393) (lf 7305649331493499338784) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 828750302635278472) (lf 1008892088102420508) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030833297) (lf 8855446054063609479208) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510272537) (lf 1153043562411065438) (lf 6510272537) (lf 6510272537)) (node (lf 8523849851) (lf 114360215797796) (lf 8523849851) (lf 8523849851))) (node (node (lf 12819112095) (lf 1117019161089736806) (lf 12819112095) (lf 12819112095)) (node (lf 11585104751533025091634) (lf 8486511179185817124916) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194702) (lf 108860778528776) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023743073) (lf 129755660517446) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (node (lf 6912532515) (lf 9150620972045170425880) (lf 6912532515) (lf 6912532515)) (node (lf 141300197744829) (lf 9150666050922397696102) (lf 141300197744829) (lf 141300197744829)) (node (lf 13282160193960349040680) (lf 129751768203276) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 97317584773261) (lf 3244397) (lf 97317584773261) (lf 97317584773261)) (node (lf 15906218149) (lf 8412490009113151242280) (lf 15906218149) (lf 15906218149)) (node (lf 1827023) (lf 846775147242684452) (lf 1827023) (lf 1827023)) (node (lf 2056437) (lf 103364830920736) (lf 2056437) (lf 2056437))) (node (node (lf 981871590655615122) (lf 1116985076229275688) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094107701) (lf 6862999537914772619308) (lf 4094107701) (lf 4094107701)) (node (lf 14967087323) (lf 8117197971152999383048) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 108863462883376) (lf 2072701) (lf 2072701))) (node (node (lf 35736342732825) (lf 8855139800492854706200) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064438813) (lf 1080973874617516096) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329633) (lf 9127657480) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304359002337) (lf 140751448047696) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 110511187435657) (lf 3309885) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128485) (lf 6862999529118679597084) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595480224) (lf 135798813687816) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 68726792478765) (lf 8191147086930162090010) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5704687641) (lf 3441021) (lf 5704687641) (lf 5704687641)) (node (lf 1360121175547961382) (lf 8264979106917989695528) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1080987069898621072) (lf 16577331248) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389599349) (lf 8707854082677108604960) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093911069) (lf 1080966174814896186) (lf 4093911069) (lf 4093911069)) (node (lf 2023609) (lf 8265096202707324796972) (lf 2023609) (lf 2023609)) (node (lf 12839492372788973043740) (lf 7305631303900850290696) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224653533) (lf 140749300564016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123708011454623) (lf 9150341748868272947224) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472891) (lf 9150666030031676768320) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490593) (lf 7674566187574735667212) (lf 141302345490593) (lf 141302345490593)) (node (lf 9482770506747171700928) (lf 17180917864) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 900825488791437336) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808193998979228) (lf 1144046260170244208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906676963) (lf 8707655913298387664908) (lf 15906676963) (lf 15906676963))) (node (node (lf 94567664820356) (lf 3260753) (lf 94567664820356) (lf 94567664820356)) (node (lf 12550774947) (lf 8855446047466539712540) (lf 12550774947) (lf 12550774947)) (node (lf 1035945575865450695) (lf 1062947927746248716) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1080994218402152620) (lf 8707854079378573721626) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 204823) (lf 864774701003046936) (lf 204823) (lf 204823)) (node (lf 11216124835161333678124) (lf 1144024267790204968) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376054855) (lf 1062963868517138483) (lf 6376054855) (lf 6376054855)) (node (lf 2023639) (lf 8117414159328276348964) (lf 2023639) (lf 2023639))) (node (node (lf 990879889489084556) (lf 1008923973939626070) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526453) (lf 9297996781644673400884) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 8707655911099364409352) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153061709118619838) (lf 8191345269503022563398) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 8855401009271242670104) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 9372062999808240975958) (lf 17114325179) (lf 17114325179)) (node (lf 1108012517094375590) (lf 8707800028486463782924) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9731940489) (lf 3277151) (lf 9731940489) (lf 9731940489)) (node (lf 59926672416781) (lf 1080973872335814686) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925327) (lf 891811143248035872) (lf 1925327) (lf 1925327)) (node (lf 141303419347121) (lf 8707601881097975398432) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85232590831888008332066826) (lf 1080950781652107294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827497320592) (lf 8486529186987256873000) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120868889) (lf 140746079264872) (lf 8120868889) (lf 8120868889)) (node (lf 8523833403) (lf 120957285662756) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095707) (lf 1135043455203901560) (lf 12819095707) (lf 12819095707)) (node (lf 16845873339) (lf 9150666023434607001652) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918370892693662) (lf 936823496263729160) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889590881) (lf 8707854109065387671632) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 11342766215) (lf 7084261378811794538524) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 9372081032898448162936) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742819) (lf 7674566195271317061658) (lf 7315742819) (lf 7315742819))) (node (node (lf 114910844690577) (lf 3482023) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915728511141) (lf 8264925063722461151272) (lf 103915728511141) (lf 103915728511141)) (node (lf 184725470322766) (lf 1062947929356861476) (lf 184725470322766) (lf 184725470322766)) (node (lf 2056439) (lf 891800694129475616) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 837764098355052588) (lf 1286173) (lf 1286173)) (node (lf 134702591025317) (lf 8855247897879028072492) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 76974940848136) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 8707800048277673082928) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87046201075363972919820312) (lf 8855148807692109463576) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738221977629) (lf 8265105220901695832128) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 140746616209416) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358772929) (lf 1062970465587101788) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 9297969746852769595420) (lf 97318121824421) (lf 97318121824421)) (node (lf 680003) (lf 9127780360) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 8117414153830718210074) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981059645553180690) (lf 3408255) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1450159) (lf 9297996775047603634216) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 16577429564) (lf 14295916691) (lf 14295916691)) (node (lf 16980582645) (lf 8707863089876363362336) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384602653) (lf 963875883037933632) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564839) (lf 8855401020266358947884) (lf 1564839) (lf 1564839)) (node (lf 123709890977949) (lf 8707583853505326350344) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 891816087292264508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677893777) (lf 6862963498122637312024) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021037) (lf 9372062987713613070400) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345375905) (lf 8707583855704349605900) (lf 141302345375905) (lf 141302345375905)) (lf 9482761497348356702400)))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 963880281621315608) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 8855446078252865290324) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 846753702739410956) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 11745239175) (lf 3277139) (lf 11745239175) (lf 11745239175)) (node (lf 15772115119) (lf 9150666010240467468316) (lf 15772115119) (lf 15772115119)) (node (lf 1035945575865442438) (lf 16577036300) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974385) (lf 122056126218266) (lf 1974385) (lf 1974385))) (node (node (lf 2214797321) (lf 1008889889079164952) (lf 2214797321) (lf 2214797321)) (node (lf 97318524493969) (lf 9150539916047970631720) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553951430) (lf 13960110160) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943288) (lf 8117459195324550135844) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282853224588) (lf 1135024763506229334) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953526441) (lf 9298023803242437673012) (lf 12953526441) (lf 12953526441)) (node (lf 105784551419033653416149022) (lf 846751503716155400) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2105473) (lf 9445723866517553774662) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 8486511163792654336024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 9298240000213807661152) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 8707854071681992327180) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715081) (lf 3539303) (lf 10805715081) (lf 10805715081)) (node (lf 59927477723149) (lf 9150548917749667250206) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436465223) (lf 1112503467907874848) (lf 5436465223) (lf 5436465223)) (node (lf 140753663525040) (lf 8117360113933724549152) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 102815008792731) (lf 864783497096069160) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 8855473075661373751336) (lf 483379) (lf 483379)) (node (lf 12691900407449786155032) (lf 17181892736) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16980599003) (lf 9445795905419894161444) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843104918) (lf 6198808653873847435288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 8265006138411358617658) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 8191345235418162102280) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889394241) (lf 8707863116264642429008) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188963496369373188) (lf 3408183) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745419399) (lf 8264898035527627112476) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728417) (lf 846775145363636232) (lf 141300197728417) (lf 141300197728417)) (node (lf 16846266603) (lf 6936714446720102334490) (lf 16846266603) (lf 16846266603))) (node (node (lf 679955) (lf 3252619) (lf 679955) (lf 679955)) (node (lf 130304812916909) (lf 7896017203845363302440) (lf 130304812916909) (lf 130304812916909)) (node (lf 132506252353737) (lf 891809491229130800) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 8117504229121800667168) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521691) (lf 963864887921655852) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098981675520925874) (lf 9297996777246626889772) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846119067) (lf 6936669400828223897608) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672121417788) (lf 8707854091473201627184) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521357631633) (lf 7084306412609045069848) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311901) (lf 9298122889031309770816) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510223393) (lf 7305604284502109274124) (lf 6510223393) (lf 6510223393)) (node (lf 141304224686305) (lf 140752253354076) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 7379454317793767399556) (lf 3162439) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 7896071240443822080028) (lf 97318121808009) (lf 97318121808009)) (node (lf 15302557896) (lf 806234502648332300) (lf 15302557896) (lf 15302557896)) (node (lf 13429788193594314358828) (lf 8191246166121964421146) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2080579607) (lf 3309953) (lf 2080579607) (lf 2080579607)) (node (lf 1564847) (lf 8412580081105698816040) (lf 1564847) (lf 1564847)) (node (lf 981902380739747986) (lf 108863664488518) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980549861) (lf 10738270240) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569869) (lf 1135012668878323776) (lf 51131384569869) (lf 51131384569869)) (node (lf 2023591) (lf 9150593961442522431532) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 7305649318299359805448) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131196) (lf 990895279094595644) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123705863905425) (lf 7895981166252251250712) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472885) (lf 1035945575461994582) (lf 139101174472885) (lf 139101174472885)) (node (lf 9445746397716005126304) (lf 6936714439023520940044) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 286725) (lf 286725)) (node (lf 8265006124671624773784) (lf 8264925054926368129048) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971885) (lf 1035953272043389028) (lf 139100905971885) (lf 139100905971885)) (node (lf 15369789603) (lf 90169349013516) (lf 15369789603) (lf 15369789603))) (node (node (lf 1206988890263601156) (lf 3162443) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 792726454291169416) (lf 1035937875927810076) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 1112497969007476748) (lf 1630279) (lf 1630279)) (node (lf 130307900350637) (lf 8117504225823265783834) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671546515) (lf 1135030259721961539) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 9371810772940340330536) (lf 35737416605737) (lf 35737416605737)) (node (lf 761941) (lf 1153057307581481030) (lf 761941) (lf 761941)) (node (lf 16443416757) (lf 7305703376888051138596) (lf 16443416757) (lf 16443416757))) (node (node (lf 121506572230797) (lf 136352864796792) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639465) (lf 9298239971626505338924) (lf 3825639465) (lf 3825639465)) (node (lf 1008927827197329564) (lf 90169080578056) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2089087) (lf 140750105870396) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 7896161310237346398232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 9150593984532266614870) (lf 8523341855) (lf 8523341855)) (node (lf 57731273482311) (lf 891789699013197836) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 13892968583) (lf 3244381) (lf 13892968583) (lf 13892968583)) (node (lf 128655344124066) (lf 8264898036627138740254) (lf 128655344124066) (lf 128655344124066)) (node (lf 114362699792520) (lf 1112503467505221658) (lf 114362699792520) (lf 114362699792520)) (node (lf 70926084186161) (lf 140747824168986) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 87971199107208) (lf 1143997877900525592) (lf 87971199107208) (lf 87971199107208)) (node (lf 132503030833321) (lf 9150548923247225389096) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120885333) (lf 14765416540) (lf 8120885333) (lf 8120885333)) (node (lf 136905708437688) (lf 8117504231320823922724) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805829787) (lf 1080989264559079524) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 8855401024664405458996) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 8191246156226359771144) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023808625) (lf 1062958370959196230) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1122439) (lf 3440943) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 8486529178191163850776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862469153) (lf 8855473108646722584676) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500738601) (lf 1062926485121990668) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027202705) (lf 3441003) (lf 14027202705) (lf 14027202705)) (node (lf 15906250925) (lf 900814494748737576) (lf 15906250925) (lf 15906250925)) (node (lf 1712335) (lf 16577200160) (lf 1712335) (lf 1712335)) (node (lf 1007733) (lf 7305757417884556427296) (lf 1007733) (lf 1007733))) (node (node (lf 120409073901723) (lf 1026913083681701928) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466531) (lf 9298275998224501112872) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 6936606350433440595976) (lf 8255152219) (lf 8255152219)) (node (lf 16846250171) (lf 8191246178216592326704) (lf 16846250171) (lf 16846250171))) (node (node (lf 35736342749209) (lf 900805697581842456) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 9150666026733141884986) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338081) (lf 8707863076682223829000) (lf 6510338081) (lf 6510338081)) (node (lf 116061638501487749844697152) (lf 1153035862406922320) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 110512261111943) (lf 3522875) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128487) (lf 6862963500321660567580) (lf 57727649128487) (lf 57727649128487)) (node (lf 7121298999747529801888) (lf 1112503466297262088) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 68727060930667) (lf 7305703371390492999706) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 945853788618670227) (lf 3219847) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 130304812884109) (lf 9297969753449839362088) (lf 130304812884109) (lf 130304812884109)) (node (lf 1008921229322158224) (lf 135801498042416) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 9445669802431304302624) (lf 1728691) (lf 1728691))) (node (node (lf 51129237069837) (lf 1080962876280012852) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 9298023798844391161900) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 84671522357256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067049149) (lf 1062946276331290672) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863954585) (lf 8412471985918548705304) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714816837451367415836) (lf 9371954901322555981888) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025212065) (lf 6493974566855176880140) (lf 123710025212065) (lf 123710025212065)) (node (lf 141303956119745) (lf 140752387571806) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8855247886883911794712) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 1117019164847833190) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1053968771944571042) (lf 8117360102938608271372) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 95118293049477) (lf 3178833) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468579) (lf 8855401011470265925660) (lf 11745468579) (lf 11745468579)) (node (lf 12027736546106338197510) (lf 1112510063635562508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091565) (lf 114359544709146) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642887) (lf 783709907710230552) (lf 14429642887) (lf 14429642887)) (node (lf 11215908654132681343016) (lf 1080973873006903336) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134155184283858) (lf 1112511167710609488) (lf 134155184283858) (lf 134155184283858)) (node (lf 2040055) (lf 8707655926492527198244) (lf 2040055) (lf 2040055))) (node (node (lf 121508719763613) (lf 1008922874427998292) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825541145) (lf 7084387492795500675124) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 8117360100739585015816) (lf 1826911) (lf 1826911)) (node (lf 141304358985919) (lf 8707800060372300988486) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 125905424130211) (lf 9150539907251877609496) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 9150621006130030886998) (lf 17114341567) (lf 17114341567)) (node (lf 135255434215590) (lf 8117504218126684389388) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 113261375783046) (lf 3162463) (lf 113261375783046) (lf 113261375783046)) (node (lf 59926672416805) (lf 9371720695450234617886) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 1112479278651703328) (lf 876635) (lf 876635)) (node (lf 62129454063665) (lf 7674584212968361459744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101165808427144) (lf 1080949682140479516) (lf 101165808427144) (lf 101165808427144)) (node (lf 106114751733905) (lf 9150593959243499175976) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120885273) (lf 1466472) (lf 8120885273) (lf 8120885273)) (node (lf 8389615723) (lf 9445669804630327558180) (lf 8389615723) (lf 8389615723))) (node (node (lf 14966595743) (lf 1117024658647875696) (lf 14966595743) (lf 14966595743)) (node (lf 12819341499) (lf 8855446060660679245876) (lf 12819341499) (lf 12819341499)) (node (lf 8265145767599913156766) (lf 9445624753240890982408) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023743041) (lf 140750776959046) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 6912598055) (lf 9150666008041444212760) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 9298276037806919712880) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282196226605860044840) (lf 140746884644876) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 114910844559501) (lf 3260781) (lf 114910844559501) (lf 114910844559501)) (node (lf 12684992653) (lf 8855211866882985787432) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 891811143516471332) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7674737335355692335136) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 1134999474738790440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094074917) (lf 7084360466799689891884) (lf 4094074917) (lf 4094074917)) (node (lf 14832853203) (lf 8190984947447971807240) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492573) (lf 8117504237917893689392) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53330676293657) (lf 9297861658262689251352) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860077) (lf 7896161332227578953792) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321745) (lf 1152996279988322312) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002305) (lf 8707863122861712195676) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110512261177481) (lf 3326269) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999397) (lf 7084360458003596869660) (lf 57728185999397) (lf 57728185999397)) (node (lf 9445602264933327044768) (lf 1062947927477813256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 62129722662957) (lf 792718203792261146) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5704687645) (lf 3539325) (lf 5704687645) (lf 5704687645)) (node (lf 166030416928806) (lf 8412553059507934543912) (lf 166030416928806) (lf 166030416928806)) (node (lf 102157552558725185994768402) (lf 1112510066856788028) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131109) (lf 120957017227296) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241394717) (lf 1135009370343440442) (lf 6241394717) (lf 6241394717)) (node (lf 1564851) (lf 8855392013067104190508) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441811996) (lf 7674566185375712411656) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653501) (lf 7674737350748855124028) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521223381137) (lf 9297915701458217795608) (lf 88521223381137) (lf 88521223381137)) (node (lf 103916399665309) (lf 9298239982621621616704) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345474257) (lf 8117288045344570212364) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770506747171569856) (lf 140753327095916) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 7896071238244798824472) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 8265105231896812109908) (lf 4362592315) (lf 4362592315)) (node (lf 130307497681061) (lf 96766418878476) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 94568470151309) (lf 3293521) (lf 94568470151309) (lf 94568470151309)) (node (lf 15772115117) (lf 9150593952646429409308) (lf 15772115117) (lf 15772115117)) (node (lf 963883583378350214) (lf 9395658764) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1135039063399415980) (lf 120956614574106) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 2214797321) (lf 109961364504600) (lf 2214797321) (lf 2214797321)) (node (lf 11216124835161333678120) (lf 7896161319033439420456) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122609976631495) (lf 1062963873282097232) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 8707709969688055742500) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853224602) (lf 1035945571703898198) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416622761) (lf 7896071253637961613364) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 96766150443016) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099733975230) (lf 990900776652734534) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155205) (lf 3277089) (lf 1155205) (lf 1155205)) (node (lf 125906229469349) (lf 9150548914451132366872) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 8855464099248444571744) (lf 12819226783) (lf 12819226783)) (node (lf 62129454243941) (lf 114358605185036) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 3318163) (lf 10805715085) (lf 10805715085)) (node (lf 33538124849165) (lf 7896161313535881281566) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 936836688792412192) (lf 1925339) (lf 1925339)) (node (lf 132507057660081) (lf 90170691190816) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85232590957989897477251082) (lf 774711504548495400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8855301943827497287824) (lf 8855464068462118993960) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120967193) (lf 15839158380) (lf 8120967193) (lf 8120967193)) (node (lf 8255266875) (lf 122056797306916) (lf 8255266875) (lf 8255266875))) (node (node (lf 14966579355) (lf 1144050654458658936) (lf 14966579355) (lf 14966579355)) (node (lf 12819325083) (lf 9298239976024551850036) (lf 12819325083) (lf 12819325083)) (node (lf 9371950412022486253726) (lf 8707800026287440527368) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590849) (lf 120960238452816) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1122313) (lf 3424565) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171361) (lf 806221308240166920) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255283307) (lf 8117288053041151606810) (lf 8255283307) (lf 8255283307))) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 6862999535715749363752) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271053890756686) (lf 12013830180) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023651) (lf 8707755003485306273824) (lf 2023651) (lf 2023651))) (node (node (lf 2214830107) (lf 864785696119324716) (lf 2214830107) (lf 2214830107)) (node (lf 134702859460773) (lf 9297969755648862617644) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846151899) (lf 9445363544462503018504) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419804) (lf 114361021104176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756967207516225564) (lf 6346436649659320827928) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 8486466149786613104704) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555735073) (lf 5903651734897633214476) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224751857) (lf 14764802140) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 7379454313395251101828) (lf 3440961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 7084387479601361141788) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369674953) (lf 16577003528) (lf 15369674953) (lf 15369674953)) (node (lf 13429734148749317144620) (lf 846761399320805402) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981059645553131524) (lf 3441023) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11879702695) (lf 7822284270745919422504) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 936857586157355078) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 122056528871456) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093878285) (lf 1008911879311720512) (lf 4093878285) (lf 4093878285)) (node (lf 1564823) (lf 9150548925446248644652) (lf 1564823) (lf 1564823)) (node (lf 139103053766869) (lf 87970057289736) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 8707755018878469062716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863938193) (lf 7084324427007554584600) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 9372081002112122585152) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564942032) (lf 87970325725196) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195139)))) (node (node (node (node (lf 89070240841860) (lf 3293461) (lf 89070240841860) (lf 89070240841860)) (node (lf 55528894308389) (lf 1008916277895102488) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341807) (lf 9150593983432754987092) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 103363488743436) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745353873) (lf 3227993) (lf 11745353873) (lf 11745353873)) (node (lf 102266259734690) (lf 9298239962830412316700) (lf 102266259734690) (lf 102266259734690)) (node (lf 14027399367) (lf 1112479278249050138) (lf 14027399367) (lf 14027399367)) (node (lf 70926084186217) (lf 1062934181703385114) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3825410057) (lf 1035911486843437080) (lf 3825410057) (lf 3825410057)) (node (lf 132503030849705) (lf 8265105207707556298792) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951382) (lf 16577593424) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283577) (lf 8191246171619522560036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1302559) (lf 1080987065535823968) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 963880283500363828) (lf 12953526425) (lf 12953526425)) (node (lf 123710025195735) (lf 8707709954294892953608) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023841401) (lf 999907975907491910) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 8855446045267516456984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 35738221944865) (lf 9372026976508780085344) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129454243881) (lf 120955675049996) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456905) (lf 3211625) (lf 11879456905) (lf 11879456905)) (node (lf 11068532865974057410596) (lf 8855446048566051340318) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6376005711) (lf 1112510064977739808) (lf 6376005711) (lf 6376005711)) (node (lf 132506990543024) (lf 8191147090228696973344) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 102814874558611) (lf 109962438246440) (lf 102814874558611) (lf 102814874558611)) (node (lf 417827) (lf 9150620980841263448104) (lf 417827) (lf 417827)) (node (lf 1549304248956272664) (lf 5682227753418909384712) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980598971) (lf 8707709976285125509168) (lf 16980598971) (lf 16980598971))) (node (node (lf 1318945) (lf 6346382606463792283672) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329693) (lf 990866691792273416) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926621089889) (lf 122059750096976) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1188972292462395396) (lf 3424567) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15503581351) (lf 8855193845887406506012) (lf 15503581351) (lf 15503581351)) (node (lf 106115288670369) (lf 1112492471180820488) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941739) (lf 7674584209669826576410) (lf 1941739) (lf 1941739))) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 8264952085320225423400) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 1112497971423395888) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056403) (lf 8191291205416773091360) (lf 2056403) (lf 2056403))) (node (node (lf 1946378253) (lf 1080958478233501740) (lf 1946378253) (lf 1946378253)) (node (lf 1098979476296319140) (lf 7822284272944942678060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 7305604282303086018568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 120958090969136) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 106113677910173) (lf 900812294651707416) (lf 106113677910173) (lf 106113677910173)) (node (lf 33538661785629) (lf 8412724209487914467392) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838113) (lf 7674539165976971395084) (lf 8657838113) (lf 8657838113)) (node (lf 141304224686273) (lf 1062971565098729566) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 106507) (lf 3211591) (lf 106507) (lf 106507)) (node (lf 101716168319113) (lf 8265006121918684200988) (lf 101716168319113) (lf 101716168319113)) (node (lf 14228717700) (lf 806241099718197260) (lf 14228717700) (lf 14228717700)) (node (lf 132507057873125) (lf 891797395594592282) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10268893331) (lf 94567664214060) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 8486367057400671240232) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1062958375723958342) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 129753110380576) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223397517) (lf 1144019868133081152) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023575) (lf 9371954890327439704108) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 7674584199774221926408) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345000124) (lf 120958896275516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123708011454617) (lf 8264916047727113371672) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 1080981571735781462) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564843680) (lf 7305649320498383061004) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178761))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 90119) (lf 90119)) (node (lf 8265006124671624773776) (lf 7084360455804573614104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905971869) (lf 1080989268317175908) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772475619) (lf 6936768482219049484300) (lf 15772475619) (lf 15772475619))) (node (node (lf 1206988891270258698) (lf 3195211) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 828755251310133384) (lf 1080973872201596956) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 56630687883271) (lf 936847138179645452) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104127639725) (lf 8191291202118238208026) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 702645114417414168) (lf 14429642899) (lf 14429642899)) (node (lf 62125695672361) (lf 963880282695057448) (lf 62125695672361) (lf 62125695672361)) (node (lf 7852499029) (lf 990906273405468723) (lf 7852499029) (lf 7852499029)) (node (lf 991351) (lf 7674638258362913259556) (lf 991351) (lf 991351))) (node (node (lf 121508719730843) (lf 138551888052348) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 9372026947921477763116) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520860) (lf 9445471630853560107016) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14093889002893577470014) (lf 8117504250012521594950) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 106501) (lf 3277083) (lf 106501) (lf 106501)) (node (lf 88255274414891845003001860) (lf 8265096191712208519192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575611) (lf 9371954913417183887446) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 8707754992490189996044) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13892968607) (lf 3277149) (lf 13892968607) (lf 13892968607)) (node (lf 1417261) (lf 8855193846986918133790) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 1112511164086730778) (lf 745551) (lf 745551)) (node (lf 62129722499121) (lf 6493992592248802672672) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101165808427158) (lf 864776900026302492) (lf 101165808427158) (lf 101165808427158)) (node (lf 106114751766673) (lf 9371909852132142661672) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167513) (lf 14899634270) (lf 5839167513) (lf 5839167513)) (node (lf 140754200477880) (lf 8191291207615796346916) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 122606352326811) (lf 1117018061578109028) (lf 122606352326811) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 9150548929844295155764) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862815) (lf 891787499989942280) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808609) (lf 13288407110) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 8855464059666025971736) (lf 1368103) (lf 1368103)) (node (lf 96716463925156082222497824) (lf 9150621013826612281444) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 66528037642281) (lf 9396092940) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 88520417976457) (lf 3178861) (lf 88520417976457) (lf 88520417976457)) (node (lf 12684992677) (lf 7895981175048344272936) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 1153019921635999776) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 8117414157129253093408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073868947) (lf 1035920282936459304) (lf 120409073868947) (lf 120409073868947)) (node (lf 1466515) (lf 9372062974519473537064) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 7305541231908302716936) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 891809490222497840) (lf 16846119099) (lf 16846119099))) (node (node (lf 53328528793625) (lf 7895909108658213191704) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 9298239979323086733370) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329681) (lf 122054918258696) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002361) (lf 129756331606096) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 92919001325701) (lf 3195197) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112241161) (lf 7084324429206577840156) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595545776) (lf 999897532694511624) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 68726792478821) (lf 7674638252865355120666) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 3557007385) (lf 3375485) (lf 3557007385) (lf 3557007385)) (node (lf 8707709976289488437388) (lf 7084387486198430908456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080978823360086160) (lf 1062947930162167856) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9224480056518695862450) (lf 8191345248612301635616) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569883) (lf 1135006071808557108) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515687) (lf 1080973873275338796) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 9445426594857286320136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719085) (lf 11812012080) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 106113677910161) (lf 8486258962213521129496) (lf 106113677910161) (lf 106113677910161)) (node (lf 95509714830349899516968988) (lf 8855464081656258527296) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490641) (lf 6936696424625011425292) (lf 141302345490641) (lf 141302345490641)) (node (lf 141303419248833) (lf 15838576744) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10699552943005363372067) (lf 8264979098121896673304) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808194401697948) (lf 1117024662405972080) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 8191147079233580695564) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523460) (lf 3211601) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550791341) (lf 9298122869240100470812) (lf 12550791341) (lf 12550791341)) (node (lf 127008023060679) (lf 98415686778892) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 9445669799132769419290) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7895918115861830975622) (lf 810731505474502680) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645491191848) (lf 1117002670025932840) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1761367) (lf 114361222627408) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 96768029491236) (lf 2089207) (lf 2089207))) (node (node (lf 121508719730829) (lf 1080980468466057300) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639529) (lf 8264979113515059462196) (lf 8120639529) (lf 8120639529)) (node (lf 53332690001999) (lf 8191147077034557440008) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304358756543) (lf 114362497499206) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 8265105198911463276568) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 9150666042126304673878) (lf 12819325103) (lf 12819325103)) (node (lf 1108012517094375590) (lf 8191291194421656813580) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 113261375897744) (lf 3211615) (lf 113261375897744) (lf 113261375897744)) (node (lf 33538393350157) (lf 8265006123018195828766) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175328519692063621130) (lf 1112485875721568288) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 70926083956785) (lf 8117306070738196004896) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 32437673631771) (lf 1116978479159509020) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 9298167911833444024360) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967253) (lf 2023528) (lf 8120967253) (lf 8120967253)) (node (lf 8389615675) (lf 8191345250811324891172) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365609119) (lf 1135039057157390448) (lf 122608365609119) (lf 122608365609119)) (node (lf 105016045559963) (lf 9150593965840568942644) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 8117504215927661133832) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023611969) (lf 8191345275000580702288) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1368199) (lf 3309873) (lf 1368199) (lf 1368199)) (node (lf 11342766243) (lf 9298239960631389061144) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744817) (lf 9372063014101892137072) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196226605860028456) (lf 6936696432321592819738) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 97317584773257) (lf 3309933) (lf 97317584773257) (lf 97317584773257)) (node (lf 15906349229) (lf 9150359772062875484200) (lf 15906349229) (lf 15906349229)) (node (lf 1513271053890756686) (lf 936847139790258212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007251) (lf 8117459193125526880288) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 1144006673993547816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93091568025198314593337380) (lf 7896017206044386557996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846135515) (lf 630578721601978376) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492541) (lf 8191291214212866113584) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10625612834976808796184) (lf 900806797093486616) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860061) (lf 8265096213702441074752) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838173) (lf 129751499767816) (lf 8657838173) (lf 8657838173)) (node (lf 141304358969585) (lf 122060555403356) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 8855247889082935050268) (lf 57727112224777) (lf 57727112224777)) (node (lf 9445602263833815416992) (lf 9127223304) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 68727060930605) (lf 96767358402586) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182836931263069306884) (lf 3359103) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11879702695) (lf 8855274917277769089064) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1062952878165819452) (lf 14430150867) (lf 14430150867)) (node (lf 8121131061) (lf 9445723845626832846880) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477261) (lf 109964048859200) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466535) (lf 9150539918246993887276) (lf 1466535) (lf 1466535)) (node (lf 123709890978005) (lf 8117288043145546956808) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224522429) (lf 8117459208518689669180) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 106113677893785) (lf 9371702677753190219800) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 9372026958916594040896) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890896033) (lf 8191075021639542636556) (lf 123709890896033) (lf 123709890896033)) (lf 9482770506746634698944)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 8265006119719660945432) (lf 1859747) (lf 1859747)) (node (lf 4362592303) (lf 8855401042256591503444) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 7305757406889440149516) (lf 15369789605) (lf 15369789605))) (node (node (lf 94568470126724) (lf 3342673) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550791331) (lf 9298167905236374257692) (lf 12550791331) (lf 12550791331)) (node (lf 1035941177416278150) (lf 12013633548) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1135037413930598572) (lf 999883786651680794) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 270361) (lf 954846693550620696) (lf 270361) (lf 270361)) (node (lf 11216124835161333661736) (lf 8265096200508301541416) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976631447) (lf 1062963869255565392) (lf 122609976631447) (lf 122609976631447)) (node (lf 8658034793) (lf 103365099356196) (lf 8658034793) (lf 8658034793))) (node (node (lf 8117414157133615939724) (lf 1080981567977685078) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416622745) (lf 8265006135112823734324) (lf 12416622745) (lf 12416622745)) (node (lf 69825364418591) (lf 7305757404690416893960) (lf 69825364418591) (lf 69825364418591)) (node (lf 1153061708849987774) (lf 8707854103567829532742) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1351813) (lf 3326241) (lf 1351813) (lf 1351813)) (node (lf 125905424130181) (lf 9298122867041077215256) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 9298185957018279116896) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 9445669791436188024844) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 3342687) (lf 11879456909) (lf 11879456909)) (node (lf 59927477723173) (lf 9150539910550412492830) (lf 59927477723173) (lf 59927477723173)) (node (lf 15705260238) (lf 936847139521822752) (lf 15705260238) (lf 15705260238)) (node (lf 141303419117745) (lf 9445471644047699640352) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85232590957988797898440714) (lf 810740301567524904) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855301943827363070096) (lf 9150611973642008690728) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1549304248956272724) (lf 16577822828) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 17114833147) (lf 11006705700) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966579351) (lf 1144052853481914492) (lf 14966579351) (lf 14966579351)) (node (lf 16845856923) (lf 9372026952319524274228) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (node (lf 70926889525345) (lf 9445723872015111913552) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 22541666164743) (lf 3522869) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745419427) (lf 7084306414808068325404) (lf 11745419427) (lf 11745419427)) (node (lf 106115557105825) (lf 806232303356608520) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630370142566047842) (lf 87971265249306) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 7084360464600666636328) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271053890756686) (lf 16577232932) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023635) (lf 108862389141536) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 109962706681900) (lf 18143888236557) (lf 18143888236557)) (node (lf 846777897163571364) (lf 7084387488397454164012) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070875) (lf 6051225685288554807304) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 8191345257408394657840) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516209176) (lf 6641584554839210524696) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221912093) (lf 8855401031261475225664) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 6493947545257412608012) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224751841) (lf 1153042459476688988) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7379454317793297612932) (lf 3473729) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 8855274910680699322396) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295834757) (lf 1153019920025387016) (lf 14295834757) (lf 14295834757)) (node (lf 13429788193594314407980) (lf 103364428267546) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10182981059645553180676) (lf 3539327) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819243183) (lf 7896071247040891846696) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 1112503470458011718) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 9445732852826087604256) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361933) (lf 1080969473349779520) (lf 6241361933) (lf 6241361933)) (node (lf 2023615) (lf 9371909854331165917228) (lf 2023615) (lf 2023615)) (node (lf 121510733455517) (lf 6493992579054663139336) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 108864268189756) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123708011454621) (lf 900814493674995736) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 1080980472224153684) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714698912) (lf 9445453618654073847820) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 3326229) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1035937875659374616) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341791) (lf 8855473099850629562452) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 7674737324360576057356) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892837521) (lf 3277145) (lf 13892837521) (lf 13892837521)) (node (lf 128654538801314) (lf 9298275991627431346204) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490512009) (lf 1112485875318915098) (lf 13490512009) (lf 13490512009)) (node (lf 62129722695761) (lf 10335617050) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520954929289) (lf 1080947483117223960) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783057) (lf 8412679160297501147176) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108003719927611542) (lf 1153035862406725683) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477940) (lf 8707755005684329529380) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 52229017165851) (lf 1117015862554853472) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 1080973873812209716) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 103363220307976) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023841393) (lf 8707863110767084290118) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 9150593950447406153752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862567473) (lf 9298276029010826690656) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500754985) (lf 999876090070286348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940553) (lf 3228009) (lf 14026940553) (lf 14026940553)) (node (lf 11879686309) (lf 9150666011339979096094) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 999897534305124384) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011597390000) (lf 792721502327144480) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 120409073885339) (lf 954855489643642920) (lf 120409073885339) (lf 120409073885339)) (node (lf 417811) (lf 9150666016837537234984) (lf 417811) (lf 417811)) (node (lf 1549304248956256280) (lf 5903588682303826657288) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114816747) (lf 103365904662576) (lf 17114816747) (lf 17114816747))) (node (node (lf 18144022470681) (lf 6420169582758764707864) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026797) (lf 9298023806540972556346) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690051105) (lf 8707854069482969071624) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926621089857) (lf 9445732879214366670928) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 9740061028098481635332) (lf 3391803) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503515783) (lf 9150341751067296202780) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 891811141637423112) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925347) (lf 8707601877799440515098) (lf 1925347) (lf 1925347))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 103915460010125) (lf 8486313014205142695976) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178546321) (lf 1112503468981616688) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056371) (lf 936836690403262496) (lf 2056371) (lf 2056371))) (node (node (lf 4093878299) (lf 1116987275252531244) (lf 4093878299) (lf 4093878299)) (node (lf 1098981675319574692) (lf 8265006130714777223212) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810525) (lf 7674539163777948139528) (lf 1810525) (lf 1810525)) (node (lf 141304224768237) (lf 999895881279586352) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 123705863954589) (lf 7822176175558769311768) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810925) (lf 8855446067257749012544) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010214945) (lf 8117261023746805940236) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224555201) (lf 14899019870) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 101716705222793) (lf 8855301932278463594524) (lf 101716705222793) (lf 101716705222793)) (node (lf 15302459524) (lf 846775145632071692) (lf 15302459524) (lf 15302459524)) (node (lf 139104396091627) (lf 8707755000186771390490) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671562903) (lf 1080987063388209163) (lf 10671562903) (lf 10671562903)) (node (lf 26941189365801) (lf 8855301938875533361192) (lf 26941189365801) (lf 26941189365801)) (node (lf 696403) (lf 1112518863621029958) (lf 696403) (lf 696403)) (node (lf 16980549813) (lf 9445795903220870905888) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638235) (lf 117661167124566) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653869361316282518) (lf 8486529189186280128556) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218653) (lf 8117306057544056471560) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 122058407919676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123708011454609) (lf 8855211858086892765208) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472877) (lf 1117010368754810966) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913024035) (lf 7674584201973245181964) (lf 6913024035) (lf 6913024035)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p35970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176c0ea512b9eee12e489e912d225636aa8a6c04d0a3d44ae25e912b229a3e82895d13722563eb28a6d137227a12e42f5914b016a02ac057804f009a0ba425584a9094e340c7d58d0108a219dc1048207118e2324465811102a605f447188e511b63a04410884b1032036401180ef06260ef409b514b9f5644a47145149816a44748a1c011015544f689b84b9227a44c48a18daaa28f176c26c5145919a40b42b451439dae44dc89e84b9087a12a47d586771192233447288d1109621a4189831705d2098c13480b11e42004400c9141069205ac1f35141859208ea89fc54b0b6144f626682fd09723b5c21e911711ca212c18982e9227702bc058804501a9445e25488c90cee445a89cc54b0bc616c289bcf7705623eaa89acde9226235aa899c5df09b144c602280b3015544be0b98568a25b011405d80aaa25712a47d58677119223944479126a253008488651278bb2136288bce27097212ac4059117010e01140b780ab01763b52892c16f010d448e2ab814aa243229c468889309b1447e409886f112e136288cc4a91f3e44647b8511d816a062c048511b89523b547629119856219da88bc80b119212a433b8da91c4e44560108084a227136418b9111a1aa2252887c88f09b1443625490e6a2171c4c38785b4a2131c4c38785aaa20f06e421b80b0a20b0acc15d8f3ea207084400e510186de1b8c31650ff8106202440588e311ca20843ff90fd8266002402e50fb831a082a87cc02100b943de1d8814ca1eb06b40da8e50a1e7055c86680d92141209e4688826a1e3084415250ef8096127c24b50ed84d640e2875c2c721d3084411f50a3918e233c47188b51042204485150e7a1b60212872c753057605ec871c67721c3402404350dfa18222a2228c45108c20dfa86ec347068a007286dd0090ced43661599036a1af17342ed8ee6a06f00841389036a1ab22d442750d3835a16b2868c897115613442538566a19f433c86885c10b9a3f42868d0cf1f6e16e47df50cf8b8617642e78faea19b01f401381690105432e03a80730742049a864c1a903560dfa863c03108fd43162ea84d8a187009c04490090ce9430645a88ce8b670e8409545af8b6612c42d750bf896612d42d650bd820e1472844c70f086642223cac70f0f290fce1f9873d0ef50e8e1d18288a1771cac384879f0f0d42e61a0839706b542de2f28586a16b0214859c4d12163204c4378896a15f236c40050558e1a4152393c70d0e4d42b627e858291e3239446448ef91e223ba855c37508d942a60fb846aa14f07cc23550a581b204ca851c083000604ca850c133213f402c404509d89de147a42ac8e110a918be12a862ea03b1c341d1901ca1371abc3528fc6a1331c3480e50978df61a243bc48578dba1df23fcc7f910ad425638787370f21424e1a083fb07261bfc1ad48df91c2237a848c6fb0ef90d7e1a0835ea11f1cdc3bd48dd86820e4c1ad485390a62372846c1611ba923560e8880b11ca20c2390c70d0df20e6439047fb8ff62354363508b8c0218ba429c8e910a542263a1879490b31fec42c8360a10f097431850858e6e1b9a841c70306b9420638784370f2d41fe1a1870f0e861b9a1acc34106b10d761a0835ca0fb1cbc1d5c33b075541ee39b8792a0f3197483bc211053d2b9e500852f13f119b64fe8a3d0cda28e256bc8d110351e0e2a8814a86af0d041ab477f8f061b2c3bf4a5794ae2b5c1e38ae6a0eb1c4c08184ef0a3941ce50c8a0d07a6272a838c70d0dea40fa837c6fb0f0241b636d8620a0cf1c3483350438dfa1e02580c70d20852bd638882590c1218b2237cb0115ee149457a412d8d961b742864125825a0da4092446b88de0d94235506b960a2be43d38b00a0d31dac3f9858320cf0e8c37b8724a0cb2f9461e87bf1881418e1b28373050d41865f58c4d0f46313a82fc18b20bb00d4048505b8fa610b43ca48c187420a2222fc39d03c604aa227c45f089e0dfa3fbc7f71181416617190578066024a82ac39f0e4d414e01a847ea0a32114470885ca09b1c34826504f806a024a826c3a30e4d411e82383750f2d412e1cd83a1041122f646488e51179412616a8092908f234c42350478e1e147436e8790851709543184285850a0d9c145503f87461c92516d03f145a28d42918a3ea08b0e943935043874a1c92820d041164a2cb42918b1aa083410458e8525162d4106294852f162940fe5128a2f0a4a289a512c5290a5e289281ec25d0c0218b281dc6f50e3d40e601482ab206f021481ac3112067202c472884a9ffb02ac056807500e6042c21a83a11ff940c61388310a05f203c816c8d1114d40ae012826f00b940a632e84b6a04f085c373502585a21a4a420c8b51081408e26284e6a00f00a4803808580fa0212810c269203f00fc02e501d8de61c8a80dc2d1012540662629014a02f0b0c049501585e602b2809c07500e640461d0828290f7238c43d485186c221444788858a01f04540e8500d823e0dfa805c8e31041402646788b51021401e1129005901a400e46d883ca00313140564fff8c2219d27fec71104aa0dfa7fdc4330e860ee211bc22d046e00727f8c3a10206147c7f88129098e012c03784969ff30e740f781269fef0e740fc812a967b3fdc625864316793fde31a8639167d3fd631a8c0e9fe709543164ff1820614727f7c0530935) (ReplayFast.packedGroup 6 0x197c373445f9396117c53f5179822a453c8bbc1cf22eb208489bc8e3105d438e02280b30159206e41e881b20633eac3a98f98903740c441e874b1036062c8b790b78a9642da40dc81b22dd212644b883790de20da40dd1372062206c0ce81b510914276389909c90933b5c740843d02b2453c41088e3109220bc18b81cf04c6044408a8dab008a00b40598070903720f43a59031226e206c3a78faa903712e48988dab0a963eb476b85e3087a161c2c18153030a13f4740811501b2008c07888191036236c468884d10060c4c17480b10072016a818d0e32061459621e81d4a1c720f4871916f0e96152c2f285870b06054c0c084fd22c212e40d6912d095638a46d580870042202440688e311b6208440c84ab094e3a0406c8137079203d2895d14d0161438e7c7916521c6458425c8ed71c5210f48928811101622d4472884f10620c4c174912b015d45968b082fd01aa011476b8e29087a438c25c9165224945ce18981d505d206740585171897a3e7a8b7cf8f22cf12f47d051659022202c45a88e5109e20c418982e9225602c28aec1b50321456606c80eea2af17bc27251518aae05328a5c2170549446e3798780a1fb00cc8ae50e1859241da852c2110539415e2e2811b03ad3e6e108823a9f1b05f40484f7195e60ef45724f6d873a1192465c5bd0ad120f641e8f7690cf19dc46688d1114e3dd241ec83d10ce02d425c88cb02a6024400880ab034a057c74048cb9ee2219c8b484a91eda20f4465819d034a231c4718821229e3a02465cf7110ce45a441e80b5097212a48989149015602bc01c82e911963db425388c9119a2394468884b114e0c4c21f8f8d0b6e17cc2b48f9a9f1b2324472884b062610ec1048111094e232446688e511a21ffc4538ec51b463dd6282856a9d8b008c02d48cb897245248989169016a12ac25484a71f1a3b146d08f870cee10ec46388cb119a238c46d88d11042206445385690b6e081c104817d022239e406c8023026e0ef4077486790ce3dd470b82b3004e4432433c83d20ae219c0d290a39c52058c7405057a2c220f4433819d034a12ac25484a71f5638a474090a30ced219e41e916110cd40c625584a91f5638a48728f9890cf12e4896914b1b5520f67bb883d02d63b5a41ecf7121c245a441e84a91dae10f4433819d20ae429481890fca22f004c0a750fd817220c442581cf03aa0c4c17490010022011404890fd0b7e3a040c28f98a1fb04546d250a5a1c23dc4433819d22d212a48528f6ca0af10f48b484a91f123e3433b88c911ca20c42e281d4a06323944648f6d8cee3eaa762d16922ae12e42548f8d22ca19da41ecf710972438441e815320623b147b680b9012200440aa80ab036a39c2818c83d2062057c0b590f4a06320f40b59116907b43847b890fd1eea3db405c883d054e0ab482b8f10907b43847b890fd1eda02e425c883d1ce206d48b3483d895243f47ba86771196236c41e88c911ca212c46388e3104243847b88f6d017212e425584a71ee640c40ce8133001a000c8b68f1104d618441125031a26202bc6cb82e9206143f68708f71095245a4433819d036a446c21e90fd22b239fc33b88c911ca20c48a850fd887a3dc48b484ab0952129c85286771f1a02e48b68f1f21fa36a4022802d2002024c174828d0626212c47288230266035c00e50fd8956129c0128269062e212c42688e511b6208c40090fca2db0b2482b50a58956129c852516b806608448a0511b90ce067425584a7223643d4852c8c711c6208485248679ee243848b49117087a219a8b4c2a705520ac478f8f8d0172415a433cf7110ce455a8b3c557015602bc00b801102a20a3c0495157897244c42548da11b5202e433b80af22ae2322433c4b90952459433b8f8d017202ac057801105d2024c189884b11ca219c1f382c9069a3c7a8b2c8c9119a2394468884b10d20c4c18b83e305d209a41d480af016202e400c8f19226b0b2414e5117a1c202047b884b91d9a3b5488d913501720ac446480af11ca0ba4425831104e23b4a870d0e121c63b140b48e16a1c705d40b58de8a1c312ac25490e11eea385c15990e2a1c33dc4254916121c210f488b819d22ce387c713867711922394418884b039e0c4c174811b22ca351a8b3d16121c210f47b884ab0952021c408880b116a2394467884f106219dc18981cf1f1a0ba408d8da922cb011405f9000a22f458488b516391a221a28b0c2b1055e389a88bc4b9095612a488b88e51096438421e831305d202c402291611a8e438c6d45161a22e2394425831704e2389488b88e510960c5c13891291f494386255911b21c237a289ec86f102544ae0ce913ca24b12ac8924f71a25612f47b881ad1f41446600c80ac9ee344ac0ce9137097a44647b88f751d8a06d473884a90cee231c471882122bf05548a7c4ab094e429288cd137097a12e4255914f1da2446421e88c9119e239445a884b10220c4c174915f1b4a011405680b3224a388a8afd14f097a3b4488c843d226e2324472884b062e20c47cf912b033a44a41348e231e3a00cc8a8815322bb0b2404b514fa256067489b81b5229d456e4688834a2b312e42548e7f1aba19dc02280b3119202b48abc8e505d245564258312a2a7238c42448a391ca228a8a8c115039d453e2548fab1dae3a0433b843d02b223244728831227b)) (q (ReplayFast.packedGroup 6 0x233446888a700c212ec06e8edb02f2018425d80dd1db6129c7ba41cf81ba018425f84bb095612a40e78faf1c5e43947dd41cf80c212ec06e81d3087a0bf425c81cf00c212ec06e8248871b22e44164249895612a47da90e51c69074e25584a91dc23b6c8728dea81bb037430585fd00c2037412485b7234e10f420e816b097612e41c68db5226206740da81d31d1529ee2968a7a883b01848d3816b00c2037430582fd08d6469c21e84bb0839182e03080dd097612fc2f18fbc83a7453c08b8821226e074a1c6c03f0236075c41a88d110063b12124c5b7071a178c25d82fd0972182c21e8ab11c660abc0b7824922492ac625d85b7071a178c305843d05fa2ac2644c1591bb92ac6235816b083b3f2c35f874f14fe15fc5f6438d897e12ec17e84b91c5e3eec76e82b302de10f48d282499022202c45a88e5109e20c418981d505d2067489d40dd80c20e3425d8fc701ba0bf423582b1234e05ac12443858976453c7464249887a0bf435f897723522d8206ec0dd097e12ec2548e2f1f7e3eec159874f21b6469206ec4bb05fa12e4305843d01ba073e6898d171c660abc8928811116a213c18982e9227606740da81cf1d15037621e84bb09520ac4828819d036a347c3a78677118e232446688cf11c6239446888b51042212c4348811224a0c5c1898c891bba056412484ab094e0f8c1f3833b070a107409980dd1561347e71b8d211a3e073c7475051856210f417e84bb097212a489d82e91f961d3c33b88c911ca4552305c4a91dc23b946f582b10e9e19dc46788b5102205d42558086871b018425d860b1f8d073e0ac843d0956129c15791251022202440588b511c62394427882110620c4c18b8133026a073c124841d01ba0e34558c36120a20bb2305c06122ba468425482b10cee23344688869119223944258831097e12ec3058edd02d610f425c83e706922ac40ce8313039e0ba4871811b1b612ac621e91311b620c4c18b82e904c609a40588f27002200648a0460b89520ac433b88c911ca212c25d860b234e10f425c831305d2438c6db8ab1033a06d4746815922f12ac689c80af0f921f345ef8ab116c2070c8d4c08b14fd469e25d8ee2a34b12fc25d8e2f224a3b728d0c061056212a48ae8677119e22d440884bb1dc6449471a515da2ba1d2c030860b2341468e25f8fbca2a7183c33a460b856212ec2a585870b063b8c0a98185087a3a342a584bb0972454c6db9179033a00d428585090c15454e25c913121c60674174914f0626454c410515d80c21d2c15884bb22ba468625f84bb1f7945762a585871c6a0bf425c8ee3087a449440888b5109e0c4c174915d2275467e4688802a33b14142b350cb81fe432a8cdd19b09c2136c4b7519b92ee13745e5519984e2465e08d9186a32b067c8c9c5c5201d45a608b802301e143d622285dd2147045c0eb50318ace3e8e451888e9db3183c27e84829b5b2324472888e9943204c4378897218901860308f76907b0e7423283750251018641e806120612136078881b8ffe205e4728816900300840428271206e202c17488e5015a1ffc01c805c8b1f0dd423240618b1e206c41e82fd017201842f785ed08d63eac2f685ef0e9e3b6408b843d006a02442be847d09b6128c0928a1880c3163c40d80b9099a45a465084b909ca00d482f84a30122054c0c280611d023b5c6d5843d033e45e2030ced11f3a369421e811904e2008c03083171002236c426458f9f564584650881b107a12e4255874f0b1e16dc2f785ed1db238ac7d1843d02de021c40588e51062075482b819d230636b22c7c83d22c2328440d874b0b1e3b5c21e90a30aa212ac2538e291f423a040cf90f2a147161c0a984ab1c523e8404385c5022e203c8ad81d69253045c51e458fa1ea15342a880c32146464c6818fa10a3624ac2c78928a32715dc25584a91c523e9c86186110c1e3c848c8c037090543d625c80c322ae128c3a5858721ea06040a984b9018612ac2538e291d023e9c6d5919104e20ba487f819d015d46467148fa7206e36aa305d10b0b5a147c083860aa31f045c078518d806e46128a6c5ab0e26042c28f460ba21616b42d8851f0f160dc408686e7096e182c00e50f5804e008c6a34d6b91b6206267fc0d9026d328625c881b0bc2152c41e874b0b0633fc05c84e5225606dc0ce84e90b0e06148a6815305fa35ac21e85090946049435d8ca118c2147c08b90f4994312e48bc81151942244c28f87d10b5543d62d587d1122535ae0ce84b9229a43d48a78ed31042238c3fe84a31ad6462e13891898232461e011806099ff12e440d883d0e9617842a5858319fe45362a585e1035a030c895d10b0b5a45340554cffa2c220f43a5881b0bc2152c2c1858702a612e4255912b1daa389c21e8087102222d4427831305d2457467f854b0bc216b4058914d89de4532895c83d0e96206c2f0854b0b0e45748955185842209028bfc65f096d44ae41e874f22c2206c2f0874b0a96161c2c184b90b5a45fc8c1912aa30319848bd512b89de12e42a5910b09fa054c0c8912b087a12ac25482e90626212c42688e511b623244058817100219d4043860f2302351a8c1c045017e02aa8c0c115004603c407b80d700120d241a6815100b237f41318211051e08f28bfc4b90bc2152c2d684ef0b62442c6598ed90f16142c8bec4b722f7) (q (ReplayFast.packedGroup 6 0x1a9433b51e98a2628228f3c02504d201728f2c0d90265478e28987fd10f6122a8f0c0b520bd477e0248070a3bb032c439c2c3209d217e224885f10e5476e25891d985e602ba47bc86511ed475e33b91d5895a15a28e9c6170c3e1b9a8e8c6f50c0218828e7c50110dd47362dc8568a38f00c402591c6a37b05dc04351a78a8e459e06c81368d8f1b1c43283aaa257008404151018a92235a879c2f30669430e1599114a1430acc690504789660a7a7fec4c900a202c27fac71717053fc62a6854f0c2e1b9a729d1351a43009c0424a258a26122a47dc27704fe0dfa47cc4c900a202aa474c04b23792396265912a91c701147fe48e180fe43ca46dc07d218523662778ff091af009c85048d38976469a468c4bb09a5231615f91cc91871c3c823470b8a6a2892314c70b0c511c6e383871a8f131c243c447878e121e1a098c07f026104de03f8136826b01fc09a448988e21222246c471091922fe31b8ff4826701fc099434f86720d3a245c4710915020e03e8082810f01f4043408980fa022245ac8791ca522262658d2090f312ec8b3420f90f2083a432c87910c921be470888886c323841b0486d90de21b2415c86f1055207e437881e90b7239442d400f91ca003a41dc8e51075210e4698842910f23a4443485f91d2217a456c8b511f521ae45a886a89db2344276489f91a223e244ec8d1113d221646d88849137236c45f489991b6227243fc8db10fd20e647188389117238c45646c791b21b1a444c8d70d8d195e4628656910f230c32b44ed913613b2442c89909d912be44584ae90bb2224257485b910e12ba41cc885095d0d8642e83608feb216c1b0420f9072083a007c7f5001d42ee3f190548847108c85d462f8e2218ba85ec4f7217941ee387907aa10f1c44843508b8e22422a82dc70f20b541163869044a0771c3481d503f8e1a40fa81ec71120790a2e388828a8f231c3c3c847998e1e1e623c9c70f0f251c9638687248e3f1c3438f47978e1e1e5a072c34701c91c8e386872286b70d041ad46338e2218ca315c7110c553fce3888ff28c5b1c4431646318e2218c228dc7130a351476389851c8a431c4c29046d98db244028c1c4c5230541e61659078a39b030417981a5015e12cc83b51cb8182472602884c9202922ce46888b2a14301f40ae80d9214202228e3c49f00e9471615f9076918f0214405c80b11ca231a8e1c0370a16470630f8482a29f153c8a751bf8e2e26b28dec02f220546ee15f823aa373181400e51b7896216128dac0c1034a1e0c103801701be113422e80a923670bd41bf51b1894a11fa8d7c2bf05e6084414e9077096619841dc80aea1a7132c2a585e521a546b639e82a28093011c02451a780fa469a422c0c723590126024837e85d70d8442e88e1108a0baa8d1c023234546b60c591ab805a02428d3c021234d201e4378806a35300ac07851a78106204e409886f112e134a8d2c1810f05468e08c805a80f7171c26a407980f2004403d51a18df61dea8cfc5ed09d145e63a98568a2df00fc87c515d823617440eb4245807e182a11ec245002a08f28aac4f10ab9453e2a686e6a297002c02c4e53a34645ba644ce5302de3222729cdeb02c6394a88dc7ef22361fc2411c8e5104520d68cf8834a28b0e6c23251418cbe452a763c37f009e0be40584e4f9062075a690c557036a34826ecce4f1bce37640ad8e189c9f393c0ab81711ce5393e76381651c9d44ee70e8f7d02e23b2a89cc271230d44de3ff913591ca202a894c2330509449608d8125123d43fe222874d12f54146011901e9ff7008c3054f75806e11fa0e7c021039d3b161a18ffa9bab152c2c24d218296347e00b80aa9a2f1d043ca4d138ea619da67fc02104e2021481983169563008487f48cf968a2cbc3d38b48919b40cc18948c985f60dfa463c7ff00b522e6389804d0a410ee61a184310771229e2708bec90d321a40b7815902e6377a434c86902f6059c6ea48699bda058c72a41d38952129c3a981d290cf1d4c4bd484f8bae15a2416c3430771147e389851e90430a4425b4819887a0c4a305c11b00b5037633086e680c3018425d80dd1ef112ae164835384220a8a06ec0dd00c212fc25d860b0972018425d80dd06a602d48a484ab015600447c68fb502ce3a32255c0dd00c212fc25d84ab0c1706b47de44ab81ba0d4c03084bb0972452425484a71f8e3ed4158875310cd0d4e06e835300c10e160ba81791c590d4e25d8e3502ea12a425d8fc7056238d425c84bf1f7a06b48968db70042021440888b5119e19d4307880d11b6206440488e31042213c894874f1f9612ac8728fb522721e2c3c7854b0bca16b43a58d1d1a360e14189831705d2098c13480b11e56004400c804f009a09041bf83530b0645fc1f1c4ef0dcd0e1625f84bb1f7a179425584a708760f0c1ea8cff1d1a06043c1820501ae044407740dd80c212ec06e8f7883a7451433b41cf84e2407a06ec061097e12ec7de806109763f1c0e780dd00c2074c1f184bb036a0e140ac81731d090e161f181b5033a0ac425d84a91f6a1d4c33b88c711c620841c243e382d60f8a20ec0b1002e05421f1c4bb097244c421e82b109523ed46db87530cee232446688e511a2212c4348313062e0f8c1748269075202c479580192269092600c823e83a70ac406e8061097612a476d87530cee) (ReplayFast.packedGroup 6 0x40429cdd15b03a14e662898538a5db00b49765397898a13929cac3a1050d436e86d8088a7270bcc22b8332a723155c0d385ac91c700c424f88e2a3fb151c8fe538f85a24e3632e82a2a71714148f8486d90da22aa9c4c1a501554e1e85884d4a70b053c9c1c01b05454e06447913526ff009c0bb8082a6fb00fc245537b8762053a9bcc25d0c59095e00e90dd04ae0dfa39dc7390e7612da9bbc0110032090a9bac1ab015d4dce838906709014dc63f887ef0de640fa989c0290c224c4a9b7c5ef09d1146637083790a3218ca9b6c42710594dae02884c901594da63958786a6cf1f249b2c43720f54d8e37f873d105a0d94217907906b14d8620c8448a6bf04ec1dc535da6ba2c3c585863716114d769ae86450c7e30129aecc0d0c7230229adc6a711a14d6639b8794819b033404a48cb8a86232a9abc76125c146c601b91b0a6ab00a415c8084a6a7184480351af918a46ba98ec171263a4c8a9a8c4390f314d3e1538088a69b1d2c2c15049806641229a5c4b3217e16ac21c8792a36b06048da53498a964c6a9a3c4b50d254d160c085510b094d0e25a8584a6834cec99fd0b126454cf689e90d0a677008499cc17101054cde98c84d0a66b15440a752698d321a4c39c9268a66700e499852db804e057406c80831012203443d8d6b09164b6c29580f0a663132c0d680aaa65f06b41035327a26a4c9c44784d0a65b160c995c65b0cb24ca628585090dcd4c9e01f8809101a21ec857848b0a56016a992c11901e14c8e2ea84d0a6431a7c012901f11a24c664038896a62f12ec98c88d2a547008495153118ed6160a8d8c61d236149b625d8021262249b498b531f90fe224298ed0b101054c5e01f87ff10fa4c5a7d1cfa30ad94c6e26585aca63300fc0418809101a21ec8579317891a18f48b75315912a134a989c67520120212988c021261f2344986d0b101094c2e2a3885aa6131814300801d0932125c26390bca60f178c2c35305894a414a981c73d10594c0601291e2a5ff46cc97ec1b701554b7e2aa92dea5f715542a992e090bb21fc42e48e38992012c24b88e3092902460c28090a5f31d342eb856ca5ef0e1c38d52f58c5a126a978d2f101e14bce2c385850dfa1ce437352f18012016a3a1c0d9254910ce3a184330f254bbe26581b522614bb606492eb85ba024a974d2e1076e1d22973c89d11014b96277850c906b20d40e852e38ab615649705017806a405a970c6130c321b9a257d02d095d4b7e33084b6a197432c03952dda1c6152c41052db8a46122a96bc18525ad405e05b9016a5b3061401a92d78586025a96ac51317f94b4e01a80c9202d4b46289859aa59f183c80352cd8216148295bc045256d4b2e9608566a593180c963c6fb0c414b162a59028a587055c2a4819f0b3622bc458882310fe04cc004848aa36702ac8d980aca583207c45552bf8036035c120834901dd4af61659258826306741d4813091930be446452bb836e06e41bf51b3886a46ca95cc4f70a3d48462df9210a56f02f480a52b5801203c2959d1352563009c04152aba5560912957c0512205478e122803f097e478a956c54b0b054aae3ff91352255145e28b84faa553145427d529580424a5412248e1833e152447052a786ca06ea952c19f0a9204ca951c169247b48f430552a195ea126a94fc04d009e0dfa94ed26b096d45d68ba81d0a5370064120518f8a0a463a94cc125120d4a5e06c80f0a03f09bc80f52958ffe4a4e89a90cca52300d4947c2d1012d4a3605a905ca51700d404b5289853e005404b5287805a031c048528581ce04ca941c2e30066025a940c08324ff2b5c407527d8556021293dc2170c1949e639e83b8a4ef007493ac4f30a1949ce0d684cb225949c62f88586a4df188c24d526da26a0212935c65b24d3196437352678e060d7a932c6b30ed61a52931c0cf0062187416b827b090608f411f8705003201c4090835aa4c321fc452525fa1aa0c4292ec2fb0161496e8a786e70cb612da92cc6930d2e1dac36052578dc2147292ac2c50d25494e30e8f74a4a30aac134923b22dd492615582692491493e1558269249b445489b90f8a4971974162829ea4934454923c80d215e4622922c1a50161490e2ac86e6a48344dc042523fa476073a8f2c15d23c9202e01f802102ee04644058082a47b44dc041523ba26e4452437c65d0d251cb601680c72035195e396886f0cad485e1659216a47344d404452378ece1b9a91ac76b0d2147fe24f861d218d2366067804b0062127c8ff90c708fa01d430982770c5a2362919c0b505a2413a918c395245f1c141ad522d81960b74827522b88760822914c0370c3a120a913c7f30fe21cdc3cc41db815a076c058522588661d0c3cc52238c0218b2910c4b30d25487e055804d06fd4876277851ca4370bcc83c5219854e485e01b861d0cba08449038243047e48561ca835aa427151c09b52118a86159a806c121201947c62a191f0a41f44f404148d991b21262906c42f1059482e2cd920991662202813c13f0ab2156c81382a2a40f186434b92058dfa120a901c6fd0ef948062a584c72051023e01982d5011d47fe24f804b00e547f606c8161026547ee3a383b882130414084801ca3f31d2c33c51f78e9a1a9433d51f588fa47ce3808620a3e316e42b351ef805608ac76c80f4a3db012c00e51eb8e9a)))) (q (q (ReplayFast.packedGroup 6 0x544e287853caa23150c2b447fb818a47223acc7fb11ce1d62a87c551096d5206a40880c8e8705543a1550d85c61a5aa85d0d1100e207c9785509822a541e0aa9296aa0b130424e84e6aa071bdc38f5501914623c42b384ad0ce953fe0058224a9fb12ec0109327010953ee01081cf226e509aa7cc883100e468aa7bc4710a8612fc41c54f5a15e22449d054f3824a2422a78c03f144953bea4b880ca7df40b49f754eda88653ae98c9188a67b173499e54e98182501299ed37f02ee141499e54e78cba0a7a8fdc031093e11f2161c14523f5033616180cca9cb172426854e389de146a8c1c045230600c4251939703ca01caa70c69f11a153761558088a5ef108439983ab11ee1e1a429d4dd10a64bda512c4bf1449537e3cb9089085a10426ecc15d02c238ea434c8691bb142e638290b8871f0e3c38d54dd8dde0d3aa6dc39329b31bfc1ac47d98fb20e7c84c54d7831a533aa6ac6f30e3d1e263958788a9a71bd45805005a00a08a2a68c5e50409533e3b78586a9971ccc3c44235872a1c0c11a835c8df31be4a6554cd81b203d2a65c3990e4953261cc86f906b1458e8b1880e91bb1c1446e54c78eda1a52a62d27f0111530e3bb8694a983212c89a94bf82d202221cec39d024d52f618b9033010d52ee37b8b00835f1e3c0d785b080f32614822904d00f152e61fe846aa5a3150c96854b782e2021aa5ac02f06a209f411d54b3859a299aa58c18f291952be0c28096a95b0abc0bd8086a4fb00a493e537b8aa24deaa55c76f0d7552a63ba86e6a93b152c261949ca94f055c04150f78aa2061c87b54a58186455aa51c80d294342bc8c5403d807600f2a4fc051003952762f085b0a937030c9cb5499855250eaa4bd0af234552561668094a91b00cca4654938baa1352a48c0b922d9523e01982df0125523616f8096a91705b48075489873609441445487a6321362a34c03f28d22342a42c39706ad520e4489481a15e465aa3fc11703a151f61d484aaa8f74a4c26c547985e602a2949d293111d51de08c89dc84930044124547580322bd424b501f804a407aa39c62b0c621b6c8a0917f06e6155c41654718c0218aaa37c05f103603baa36c29d0036053aa35d38109a551a698c805ca8cf134c98c90f8a8cb234498c916ea8c72344a30c891215e3feaa2fc04504fe09dc86480a8a06b40d404350fb88ae43eaa2ec1852355516e1ca8356a8b30b1c83b5457a05e021aa2ac2e10cba50b2a29c61b0c2a1b9aa28c4cb0155513e9c3937ea89b07d40ef88f8a89702c40f480aca89316ec26b544788b6115c360448180621202a22c3ff0efd510e35684d8a8830ec4150543f85960d4a823c0b705e6024c0088015208e02b2a1ec2e5012950ee21e8316a19702fc02290cb2305482e01f85132416122aa1cc54702b604caa1bc1730b7e150c8bc543582de0222a19c67d0d0a2b32a18cdad0ce950be24e847aa85b08441d882a2891b00fc246542b8bc21392a14c1251441509e1598084a84b4b7c3735423888a4fcaa10c6130c32453c2c1541f85664432a0ec02102e24aaaa0dc11b122950660558209009a013c228541789de5056085851ca827046c4ee5411893a11f2a07c569241f483c455540d81c613eaa05c5e70d62138aa04c6fd0a194fb62ed811b27da1362a03c0b5280b06b447c509fa13e020aa01c54b0bc64c429d4d3a9010d50063569036a7ff009c04190b111a14ff69fe837911814ff603485b2a7f706d40a853f980d607b409253f783f201ac09253f58a96131c2d54859806a120a01ec03d10b12dae5bd853316d54fce2ee81d6a7e3456c9f7c89309a142ce8598082938304541a689c0a7db4c648c353eb80a2132424a4469873a11a29f4c1030a3d4f9e99b805aa7cb004494d53e3864e11aa9f0c4bb0bb613429efd29b00e14f761df8962a7b700c424153d98592024a9ebc17527ab0ad404453a3898a02aa533c18f012d29968e9919087af0f5c1ee83cb1719298e532931514c60ef4533531594ca0f041e38b4c9e7b4c54587863b16152d5e25e93a2969703640138f3d026d29965328b4b07a62d5a9e7c34306824f3a9dacf151c252d969da8e0896b706342084b55a7aa2d945aa83bd16b54f569ea8b5707922d329eac3c307aa2d2a463c021118d211e4238876a7a7040407e801ca7a306343b7858aa79f063422d876f081d4f361358b34a7971a7c2694827904e224a9e4c26b069a08aa9e3c10700394f1628e849aa7870d1410b914ea78308440178240a77f039c5cf53bd807e468a79ec827101e0222703c70506b9306660c8e069e070aec15c8f029e2b3c5479e82b51e193c5615782ab1e29380e1548e0298071bdc3924bf997f2300c50e85291445300e296852b18052fe65fc8a1b0a6a2ffa9ddc5c109af12f426b53b984e209ac6c14dfb85660ab41588dfaa5ef1bbc97b47f98ff223b298ac6470c7a303260ec4b5012e00541514c19856e37e260ac053092d28b686a93148e1728b43858c150a56149c60e4c15983214c4612470b8a661c2c2968c14a76f4edc9dc8c070c8a303a9dcc6430c8e30229dbcb0d161e190458453b58a26383a9d9c6ad11a14ec628293aaa75f1a9c26a53ad836a460a9d5c17726fe4ea68178566a74f42cc86653a58a8612f442d53a38b8213429d0c5cd09a14e7e0ab82b3010d4e76039807504a2) (ReplayFast.packedGroup 6 0x3a1281fd22726e240fc3658798a8cf098ca3356698d3a3f0ab33c2f30661599632891c585e64712b31c0c12cc30bccaaf565f81820cf422b82f3065d577eaef8810acbb05746af565ba05a15aab2cc04b09310bbe13982ef065d595e2f78586acab05d47bd565382ea3de22b2c5430ac9594626d86b8ac9f12b42b2564d85820cbab25c2bf066159263a789aea1cf1d3c87356478976133a3f8c70d0e1e1fc2b22c1a702fe45461d89150ac87082c07f820681a71adc0699642a487490c0a856438be613aab20d351040958fe0288494909f1d34427563d944224542708a1cac7715440c3858681bb0a948a080dca55b178495656398b8a2b4aa88c5bf2a2156ce0c095b282633ff4098829cac6f06042a89590ac6b05dc3a690daac673ee48808e88aaf712fcabd56318d423f0ab17c1410039427e0ab909f2c4d58b622281d6ac57084c00e56298aa20542b13c157254958961558f1eac47057474e562182ba358cb0fc1a52c2d58764098d209f1b12f47f1487190e23e32b0dc11902c203c2a3ed47d234d586626581ad0161585ea1683b102fe12d40a65615a1be19ea909c50f033a484a438c011002602d40d2817d10e1584e9dd931fa63e2892b08c7130e1e16bab07c2b10ea619ea208c2c7082158361588e1cac171d4c0b385688f9b1f3483d51a5834a4692b04c8912775581e209828f081d58163b787f2aad700bc090956aac0736b433d56018852119a8acc159022a0d348ac55ff90f653c2afec43f1dc957ee41192a4a2ef067c8bb8742a8fb1944a3e55b9822e56e2afcc42d0f2d57de93d86e6abeb4cdc122543b8d4e0ac4a1d55f383962972af8c7690b0557be0ac81d6abdb16ec6b853078a964c1a874c033059243a2af5c65121c157a62f18582a3af0ac43a9817323ad579e10882c706a2090aaf2c2711c89578e3c087ea8c93149432455e1948e31242968c28abbf430433d55dd88560ff423255db87aa214aaecc0df0039575e1a083450481575625d84bd1e89574e2ea8f56aba300b405993d88cef194433b55cf89a64444188554f8d5e553a13ac27d04ea0dfa569c5132b690c06182830115a5573607f837e90330ac440c55cb815a12cc265801d054a02a40a0c105028145960cf9164ab931a7c7b355c78d5a3f9aae2c5f71801570e4cb806b146545960ac9164ab8310dc21487ecab271324ac94d138562344a68fc4cb036a347c0a855bfa17a0072adec2c30549159e2a38566a513063c1669288a22f445c33d456782b6159aadbc2112b6d56ee06f8150ab7305ac0eb55b787620b1c14e55b5833e15242cd5117ab6a0c5a60ec2cd0762060c60e9117012d56d6478884aab6715440a6557b80fe55eaad8c3b1082156be97984b6ab5b061c0a64141886205040dd55ab888a0c5aa18d43109ad56a63b4914eab4f11040ea55a5808a00bc86e55a385ee02bc21583329cab05740b481771ca956862d4849aab3f18ec4d3559d82de05ec76d52fd809a4bf2acdc4570825566625a8694a367013c8d9559785ee02baacac0c100a223e40d491b2ab271c443898051093556460d2814cab1f3b2c0bd8eecab1b030417b81ab0151562e25e8fcea61b4c3426952558cba4952ac4cf010b8e3bd277bc5bb0ba63bdaac3c1771dd15616388849aab070b6ca61558182e24842abfc691096a160aabecd5f0e8636c2abdc549107155e62a385431d0d4bfe2658045017a4bfaabbc549033e04d2abac65d05e60a82ab9c65d05e65102ab8c3470686053a7e8c5c90bbe3f42ab7c65d0d215316a6280f4aadb06040d28d1f0f0555ae13e8070a487156c921520d8546483414f536384864d8c34b44d78b92135a19fc65d067d55a625a8696aacf223ca2455658e2e14faab1c7770b1155869c38082aabf132c0d680aea43f132c05843598e060d62864d0c9243d55762fe8586aab71c4c085837eaab30cc4199839b050d537e3bb818d216d517ea7b888ca86b03fc09353c98176517a98bc02b27914c2636a9308a04f12d481352c3897e4b0a472c8f911c94c5684a94dea41712fc90543d787ae4c525a5c15d16954c4e0109316a35f0ae498950e580fa4392429c38710a506be2f581ae9e070084a1a44ed85663c0a19ec0c1235d083e19e820e88e711cc276488588e62212a97c2cf2a5d460e06891829f1b02d47c654cb8842532aa05c4c3281550b6163942ca7a317c49e8536387de4d8a8d3c161234d441e2659106a9b70feca6d543f8cba50faaabc03508f949ee32f927a9c0f0e5c70355558206427285ec7132179554e259869486ab1b9c1aa8242936f26d44be87b5136d55462a881810b0d553e2228312aa9b1ddca9a44a181a212829c1c65d0d29484e2a1859a867f0ec49c1814886770cfc19d9212894313042509156aa9718047f955498a9617942c255478ba61352aa2c0c92091550e064904eaa830454077553f893e431aa9ec4a3218d54ee2a792e0aa731a8433a553789761232a9ac551030e1622a98c1a72a6154ce16083ad05e20a72a98c55702fe052aa97c65d075a0a82a96c2e5012554ae2e28513097e166aa94c5e109d1549e005848aaa4b1ad42735523874a1c8aa90d493216252daa8fc5db28fd54762ed9442aa3753944138742aa33131c25b4871829612c4055403d807a21c422455178ae212daa8ac4bd0b761342a72c4bd29c9)) (q (ReplayFast.packedGroup 6 0x2794320821f13d20cac4ea56df9a025b7c64b965f8976597ab6fc07b18aa5adc62f56dd868a492a91ed01719d1427e010909f02ae002491e56dbaa2a223c451816d27155b660138083101e456ca3f50b3804e42ca8f6c345068e47b2905c19f0a92482aa30c4bb007e51849914d1f8aae347ab6bc36306e204aaa4bd4971121025e1728096aae31544ab856d58116066aac6c0452b195b4e93487710d315b461618ffcaae701442649572ad9f046cb66c26f230d55ceb1f94752b7d47e630791f90b051f1638b87c4906b20d48c3427380a21324ac9827304f255ca728c1731ca155ce95d957286330c647fe56cb836a5392b64c76f1ef10c8647c83211ff9544e311863f2a26126ab63c4b72d8b181c31656c3901e5b068ad81d1033a5392b38d6710b055afe3c181871ef15af67db85bf1f7d34ee17982c11a755aee014930ead730a2ca388af5047d227e258858891271f1444f8892aacf4e94ab35463807e518ab58c03909155a9e252847cad2706d4058531b8aae06d498d534da38600dc241860f0c2e19cc8a7934cad2312148d8565f80424e6ab02c4592c0954ee2a6953aac135824a7855f5a64e0212af4c5131435572e2a595e8aaef0bcc16083b1053955ce058831b0155549626592c4a8835a4c2c551198762510414e84b3223152fe2e69387237951b61d48150a7ab067c880539b8bb657d297fc557036a052a95bc2db2ae549062a3815b109d2176238854310ba53c2459c0251165432e1d8819aa03305e4728c7530ad934ee2a8818728d934a62a1920a99e71bfc1af4cab818a4062459c2450572490205ec7170a26309203dc07b04f602f436ac2bf2cbd09fe935967e84c31dbca9a40bd80f600bc02280bd05e60844ae54229804e52fa03dc045017a08a4ac98cd71a06098480b8d2f1a3a326c25d827f198a49cc69485130b820bcc054819d034a32ac2a4859b115e22cc89a889327aa01ec9dd8cf31a761a7cb378d3684ff08a480b8c9b04c23474ac996b71a05098605e82290daa1b2426284a32a7a54943104229808a563405e822904c2238c80b8e2884c309848658229008a02f401888e31e423b5c01492b71f424bfc265967504fe02ac7288071033a4e6a95bc0bd11c64a4c76b5183a26a223c5ab50cb845202f4471882b1f1d08a6415822891f7405c6fa482ba306432a114c261256e08a480b96a684534adcb549577256e08a425f85c10a26405c6fa8de1065f20ac3a14229aaee4adc018802b097e011405e82f3202e02a4ae58e471bea06cc0d8820d0b9223ec19796911c960a9c16086110d3e3874267834d111e20ec1145577a56e405c71a52b784c24adc79596b71d694adeabb92b6a737020c088880f0bb64e6a95bd6b1256e3bd2b58d6b12d6f433489a888f27c15ac695b8fbcaaef12fc05e80452aee3b8c77d96b1054e0ae415a8efd05e63b2c32e80a9288259bc0ce8e571e0215248f2882700f55ac6abb96b0ad6b05dc8de96b3a05e4e2ab58c0bd008a3bec014803105e602a4ae5819d041a440472b81b3036223ec19796911dfa0b04308825b1d9555de9498169008a02f4b5982a705720ad47e38f792aea0bccab983a901523a34abb819d2d615ace0b480290112202480587431d1a20346b5887b0062011405e82f3015206cc0d888fb2d22045c51282c100125ab47bc558d80624372abac2c52ae94f560b193c980524f5248ec8932891098605e88e300620114ac682f301524f240d481a500e2403410a801d04c20394370862a916f1c5c61c482bab6a20ac45b44698a5a2472197c045017a02a40d980ad09660b14925944106620cbc00a86b308d149962599264ad2301c4b48832ead63152441188af2a55432e01884a32195582643f960896ff18445bf56af8dba1deab56c02b02d60d3407756ab8a26308a9d3c1030a41401622b964c91630d34114489b8bb64e9a12dc175069a401404441598c96226c44841338a26067cada854902b222bc458882310fe096c09956a9a02e381297ec4cb25f95a9e72192b789964ada925c2f3249530b65908c2b0c8e30b2b3bc02f2ced4e6672193991c5120fe56b883ead4b17542dd8dee970312f47214b7f96fe2b2c31f8b80ac9b0bccb2656a39a6a34dc1bf407b8d5201ea42bc6cf10ad4f1637286d927895a8632d8792ad3f420c206569d8216126a234c46900e159be16d86b32cdd58ee3bb963aad371dbcb1d54a98eca52a27e8c5d51fa15a662eb8fae9ca305a40ae8e50ad2f0b0414f56958d06160ab49c55103215a4607f839cad1f3cf46078c0b0c7e2c32b46c17502ba356aab2c5d92ac954c606b9530ad1709e4139837ead130fa40a8568786f20d9c093568581c6053a12dc0091449095e12b825b06fd015e110800900ae03baa36c3b128d945ee1d881509b3b05d46ce47758aa206341d88b5b029e1d943ba801b01c645ec15151ada35a4832b41c2c50d295a063a888caa64f12ec993552f896a16226eac5e11ba90bc6178952eacff1ddc34b567d8cba560ab3dcb2b16621eb457c5679874a049a97fcfa11a064bfab3bc341068a08eab3ac4cb036a02aab25c2f32c954dee0c3937aa33f1adc8cf567382de05c46cc56718ede0642a72c2f31ff94a4e94994e4acdf1164199566d8bb635d2af1c6c90da61c3caf1566b834a05429b8c343068a0a92913c17b02c6) (q (ReplayFast.packedGroup 6 0x32da68ac01f1a292ac603f8ab0a0d31fc4834546f804651ba978c02325e14afe00992bea5e712d497957778a9e5dd639f84b6aee7420405757718fee2012bb7c0b926d640f46595749adfe030cba4576d901a42bc95acd6b256a0162918c23f2462090abb5c5d1275101e638b8078aed314148ce92c12c3546762e6919caecf054ca855765834a030447c5763a26a223ca21576180424c9c895539b89764e6abafc5c11efd5d7625f803f263f170498f51758e8617240aa811522e94e7e353911f273d49d632e8211005e011430e9229240e007492c9274aeb70aac986518f82da463abacc6b30ed656649385757831643f2baac2d10cba024c25b801505860a8aba9c2710d5a4fb2b76c2692dd94f9e25d93e6aa17008c2e681192a155d463708620ae9f11147c2574d89661a42ba5c6ab2b555d2624e8496ae8f1b84366850cae8b130424e9156a7e7111408d93f2ae8712749295741818a4002029c05301be12540858782ae7f124c60a921caadb1314061956cac4b0accb124353858e0d4ab9ec52d14415cee38b8c0eae7305ec9e457378a261a846114f15886e1e4a276c4ed1e295cd615582b31e615cce372851eae6314cc510572f98a24184629cc5118a52fc65f8906118a25cba5f8c7a50f5a1e7c5f84c538f72314a628c7bf0f523142b97c7a50f3a2fb2628c7b518a15ace1b886e50a392d865b08b850f462e1aa3fc5c528fd53e69bf81772d65495e01f94f929e1125e9f58051098a125c47c90010216495c9bc572da29e12dab95c0c509d1097612e96c4ae5344f499c57278a8617049d85701aa7e127c02593092e0154ae0ae90b2a63f4c7c2685209944a4824a9557258d82530a46ac16911aa4332a2ec0b328b95c8e0c282dd251549c63b59270ae4305f4943571f8c1e2162b8ed5990b0d4cde2ed93370c155c6e32e97198aae130c25b55198aae5462b8bc2e514cd542e282950aae2b4cac25b5713808a59d2b88c4a328555c3e32e970d8cbe1882b85c2cd209d52560c79494ae130624a4a4821904202baa15c4c328555c1e0da85b0ae0b2c043f648fd91fa20e2b81c5d50d4e524c44788a311e2475ab80d53f23e647eab7fc0c328095be647c93970b4a4faaaedc5d127614d860b2912a91db23b43ab521f804202228eac183291929d6022921e94db0964304863294d7475433c4a638f6a576a3e1c1c526c10f5e53183d70f8629ac1df8a6c8f870f441e28a74820304043e18be10f5a31023e1c7ab0f862fca080c7bf0f7a1e945f240ff81fe040405556f78f3a25ea32cc6590c1958b67c286a91f015656262919eab0f02b421a80aaa93f527cac38df0a93f05b40b48e38a53700bc94d80768e671ccc1d553718c3a00dc11f4049805e08fc1ca82750092576291ec4c92b2946be0b280829ca7175cb164cfd89ee041c0724cef898a13a2671c6f70e4533661a28343057e0a72668c69f00520ae48d784a9261932ce02884c9092d31fe0c4943c98db09a481c4c55868a0d1ca4f432b830255c200fccb3003e31b41958345068e007402880392b1a3334b7a924d04c63154a7e8c7e999b56346384c7f999a336262ac34506821874120432ba71e0cac1a1943f18f50cae1a28347003a315404d832a98ab0d8cac6836f04320a041a0938f18aa31f41348937069a5bcc63f4c6d803e0d141a3801d00725634091836f06c60d046368ce719a2334c140802504d201743ff913524fa324c05a905d126e06241a68cee99a3007c1a28347003a014467e958d18da330415394fd0592324a660c36f06c60d141a096fe99675b7469a40578016015a195c65d26e1007e0188c71006a0cac64b96f52dba007c042880d215e00dc659918b247a3322659cce324923342195c035003e048c649832b19ce472c67e95f514af0d141a182a705e60a72195c035192600dc9248cd2824713341b7836306e20cac17e8a572df232cc660958d01aa31b472990dd006e334c140812304d229f2729d6f9196656346368cc12dee0144b2f8cfc9967563419596f7056632cc729888e9967295c19582fd099a0354b7b86a711a25c048a38cb2ae030acc028936b21ba0ba400f80851022435418880372ddd5bfe144823aadf35bccb7c56fd8f321fa2033c06700c60072aa7d1112a9d5be6b7c8cf0adf71ab487656f9998605ac1958cc3087a0d1432e8343054a0ba4b7a96f7010e204486a83130d5a34b2b7bca57192d5bd6153938cade70b3c9c6c34506864e3253ec11b1211295e53e8a56aa3f0554a8f56ed8d4e51a253ec2cd2dd9071e01181c38d5a09c4a3441bf8386071c0df8a7c8387285c0e189c2ade30d0c1a0896392c625a41e4897a94af0cac66182fd06da0d8c23296e719e20114195843d05fa0dbc1b196ed054e0b241408a572ddf31c41348cd4999b317c1348cccaddb5b9c1a28343209e026c14e538f868a0d0c9c74a5786860d045618a57011624eab75c3d507862e42b6fc03505c65b7ab74c4ad0ad55b9e01a90dc916300ac45856e585b20652b6fc34506821874121567784f659da195c32b198548f61379188865733a403d923d2dbe0cac62a96c182d2433440785db022e5b02195c07b06e20d8c1a283472dbe014400e8123006e046c66a8d2d006e1b441b7836306821c94143826f065611e44ee56e38d3e5b862ed947a865709bc48489eb13ae) (ReplayFast.packedGroup 6 0x48c140869b064a325c88a9135111e23448e58d00864b405c140427b85021b441b186b50d6e1c8c192827b0af20afcbe2457986da0dc41b783632d4634b436c86e30da259dc3108b7f19a909ee14083250d6a1b8c368827b1ee10c9614086b706c61b4439186b51a5a1b643718345068215e4b28832526ba24e4310432585020d141a183248af331c41408345068615e4192c31d064a0a722bcc2811a5a0d141a0857904de335449cc037237515e614086b71a720d8c368872306da1b7c3c986b50af20ca45648ad10f4e2b3a2bccd3906da1b7c3c986d120d615e43bd82c115921f045674281ab1a332c1408d2d0d6234e41b186d10e460db436f87930db233a41b78c71051209c449c84db0e2e2b3c5a38b2d0d1a1e844674939a6ba1a2c5624579a0d6233c3d187b50f763102140cd35011a1aec64b857919d2332c36c8939017e137c659828092734e5cac6849d05030a04638457999d2332c2f384db09c2125c66682819a0253ec696408d999602e4b858ccb0172413c66580b920ba332c1b180b922da131436f836d0dca0dc40468c55127202bc14884b70502119423388710be6062c3e8855d0a3e16ba140c57906de332c674958d06c60a0405c8ad519e2316c49d4cf1999602e4b784ad58af20dbc674958d06c60a0467896ef15a915e636f86d10af21e0249ccccb19d202e48b6836f2b1a0d8c14095952dde24ecb778343068224e449b83bd19e15f1e24e8cb2af8b1b8c3688f718c4254f2665cd1b003e198c35e4c5b999609a462d4ad586860d047b8834306820f0c1ea8ad4ac3b12ecb0e57c3806e575abe0c4bd2619251e4a589470c6e25124b6c0212619259e4b383bd12d95efe6d693aea53b186494e4c09981226b2599cebd16663aeabdec15d1cd55c3633e970c85435c3c150427786e609dc23657bb86e60a0a846c79d129d377e72a908d1bbe05546f646d78dae1432846c16d2119375e0b08dd6a1af009c86b4e93885610a45504dd99bb23a4ab9ad7351c760ab4700572b8aa215340725629805a299a530ca6114b546ce1bd91b29bf3350c708826f1bf1435e0bb937f24fe03da550c04501512986530859514a10e3e323838e95131ecc3d08aa094b329645444ced80360a92599c5bf0b763ae254ac5510b052a4654a8a910c8a296a45fc8bf166532f62e090d6991b10ac0dd4aa38f4e2a8a54cca95152e1e7454c4c898d6e5caa640cc891ef1311e15f90a4981b2bd4b2c4a858e1a1c3c3f44a5994b218fc5424c098c7e26a2602c63d135522fe45f8c0d0c82302a59ec19b2c52064259bc79d16612cce6048c050c76301a585cb33167a312459b8c4696132c2c584863d18092c265848b0b8c6a190c5854c79997a31e46468173190132f6bdd8ced02de32f2bddc17102f632c29d1c04f27455ee601090b4af6f013c17a80a8af4f013c054425384a65e9abdac0b311c5586e01185052c355ece0bb9312905f402c417947eaf6312d42da90bf086e179c3c95729ae5222aabd7c5e70d755eb63a688caad2b176c51e536fa6565a5442c5367a5b654aa472c4c501864dba30dc5e10a96030c0d692b92abe527447293672559185632e82cb287e084434986950c3618548d6873d0dce156425b57ab8e3e40ec3798690af5300b40598092af4f093c00e57a58e7e1e42bbcc5130b8614daafdd1d314ca1b9c38282429f4717c43b5858a917317547d193228f1f1e3c21a85b0845723e445c80aa8447197415040058456001411152098e8e48326bfcad31e125de46bf4ad395a63d641348dbc95a709ac1378d8c826712fc09948af8b8a15240cf84bf15a6482445780092bf541b6365906c97632ec41de8be2988b16949664b3b8dc21b6c2ae4a6b914623c4535485d897e217259bc63d166d2cd626284b696672ccc6228b350c6e2cea622c6450c7e3112599c6470c76190459957a3898212da248d0bd003a124445c57a186e60d94140579f8172406a9a3c2cd053d4a7697d929c9e2b4bec9a3467f8cfe12da531c4c30bd206b406192fd015e298c78a851eaf3b173426c519582b64652b9fc6012e7d4e260619388a3c700848f1579ba9e249849c5576981b2151c0119768af3305f487e5797a67620346b590af022a05a428292f0a2f706748bd5795859a0652905c5c524155e4e0b6950aa7cf00fc9f35791822e541abc7c01b02a15e36406978ba15e35ac9784f158dba154c78a85b094c716b42d785551e291d76322821d14c51d6e247863106f24272362c75b0d8a1d72bc4c341072a0dfabc3c41f20f941863d68c42971b0f7c1e68b8c973b131427140dd876e03725bbc51317391d2625884b30e912dc63e98796955b1ea43d68b3e955716348674aa995522dc4555859716f92aa65bb8aa90b222ab25bbc5930b2a2dda5c9c3bf07b20f445c94c5197e241846288beeaf0b0d9c1bc812aaf07184c92d570180625c028d5c0b3235520d608d8834af0301449b5977fac320352810c02520415df6018849f009601dab34d6692ef709a4bbcc2711e6d59a66cd826b1af145d60cf917497e31e145f847c387161f0ab18c6a32cd10bbe15f82eeaaf711c4abd55dd8d4e58c2ae3c6a72b8d572635395c8ab2b0774aee433f859e0cfa77bc5d51ded48f6ac9923c8e6710843995529818a565295cc4c32a51238eac688e2820f041c95c4cb78246))))) (q (q (q (ReplayFast.packedGroup 6 0x328c17e802729be1ddc74392571cf20144264860905d23a24138805d100a43549cd82a71ee2490a9cdcca519464e6c18884b70d3615342a792e10d214dc6930923d02d2057472b817502a64dc4746539b994a328c995952e8c1313247fe944b0352162c2c385090a165cac2d4914f27d6126c304847700394dc69b882b3007e00e406188e520021a6c17490372e8a39f29b8c03f0bde00e406188e529364cc4ba48e711cf639fc73e87770d62162c74195030e2e170c6565363850a2772924c15d1d2948f6930816902ba395c0ba8153249209ec9b18e771cde115c1538027247a3a8474f869f018259348e5826328d23a0291ec1190eee537cbac8e9f2b363a6c75286f924ae1c5c740923d01820e5c4905363804e0214993815d02d2395c9248e6f2607472c74052498232009c9248e612606021440690af230e09c474f5303854e0acc6958ea0a4cb5284448526182ba05dc74a46838d0612da921ce6705563972692c2b90052021440690af0c2209bc6924d358592084469a90e8a28b0e4c1cd82408ce712b43394215842a0be4a734eb3af4245121fac2d10cba1a5c0199283287e084487483f51d65485605a8c7ea3b7060c16c928a90c70dcc1b282888b5316a4a0a438d871a218a8ddc0c1234a069400b80a8a35f152ca6b40cd830a03328d6c0252735125e24e8496a2a70b149329028a1f30ab479f50b3a65648d2835d1ad0d29412605d88e2a04704b442c4355806e474c1aa5007a312206cb0d4eb799fa125227bc4f70935232e15988cb1df934e633083b306a5232e46582ab0c3a3ad2658c4c30aa612da656c4db09be267a465c2a70cba1a5c80382ab054e0abc69c8cb11d5e1db475b938d195a1dcc3a5865d004e05dc8118e5707620a8c00d82172486020c407902d119606d4758502382ee009c2a385cf281d401e15382ab055e32c47b8d4551a5532c632e8ea919621a5a759c243072a1bfe37f835a99630bf4658865d042246b432e9077287e10bc108938d006e4dc4121839504a201241444d398cba1a5cb3f87711d5200dc10893711a6b48541214d2d8eda1b02695c65d287e084430e803726c5349eac381ba9a4b401c68ac00b21f102f62e180bc9a030dcc0dd8ffc99e31424bc14ce7a9e249848f84cd996ce44a45864cd5a062133a669c811226a430444784d30952454ca9f4ccd89e214322cdc4bb0a2617042cd4ccb85a25ea2664c5cd216903260648ca8998f4f4c0934cc382ea42ca65fc4590fd532a682796e520b9324e92582f300325d0263ec26f1d6531eeb1586e698ef461c296864c866302b402683312b465a2a24bd6f9092d214619c841910a22fd2633c39f0e45317e1cf87e519c5316e3a3813f26d9315e2168d1697f757cc4f44435886a57325fac6f107aa0d3a37bc6f72a45043608693c6968f0fd49814ad5af4a425434a4ad1816e4122567d2830c3a48a499585812a1928d627e971e94470b940c787772e39287e0c7943c84f733a403d827b1a5926ae2a393b0868f0d0c1a3855727f51b962a185bb281d1b460108633a35e17a640684799ad60a0606c961a84f711e46748acf011a0a042f48a5704f6437401c863318e111a64d58469132918ce69286332676330a319c021101a42bc3058cc28bd3048c68d428199d25b74140436d8e2e144c1378b24850333a4060828108f22b3c0468633098a13a42f985e906de0db41b183712d460dc4372851f0da20d8c392808d1a0234e4693887f8e2e1a74371c513185d18ce68d8d250c6632a40b28d01262631c2319cce9018206948ed8343068e59aa23ccce9011a0dbc1b1837110fe11e495c863318aa501401b8123196e04ac1438ccf18c6046c13789088c67023495c83630dca0dc428f84a521a6048c65b812b2836318a23cc6d106c61c9404686e306de0dc406280c1024632dc0958c63023611e462a8633094a288c510863b143d11e6631808d06de0d8c01b8287199e09bc4ee89eb13d211e432089e490ff2b3c1b8887f018a03040918cb71a16318c8f18ad519e921feb598b4715a2317c6338bf521ba00e4512887f112228d4631801f0d3e4eea51ac5130da20d8c392808d06e22394a948c57025631dc38b811714692b465a38ad11a012fd6371836f0c661b441b18725011a00dc143968f04f612925a3c37115ab014426493c495a35acc36883630e4a2b3c04686e306de121401f863315aa2b442528d0b2d1e007c34f84bb28cd2b4636883630e4a02341b888e52a5204ac65f8ad11a552b56371836f090a18cc36883630e4a02342898ad5094a2fec5fe863b17fd2b5656791e30a261b441b18725011a0dc447295290256331c38b8119146909ee251836f06c600dc23c828704f52b4638b811b12412b3e80b8c9694af0314811493b85e6336249cc4c50186139a2bccbf12e5e2fd213dc08d0dc61b441b78363093a1c943198b0a811b09ec153938d011a15e413d82a706de0d8c49c8ce70572295c6644939811a15e413d82a706de0d8c15982ab14ae334a046c57904f60a9c1b78363127224ec0468c7b14af0d14ad28288811b15e4046493badea09ea49cc27b054e4e3413d82a71276345449c8c92927715e413d82a7055a31f435e89398172413a1a2c345068200dc11d457994ae09ea192c4cb0bca06b489f428186e201442649405278909ee666827b1a36) (ReplayFast.packedGroup 6 0x97c00e47c78f8e41ea3cacd172eea1e52b57c4cb28350566308815929c126964d2864513595a8e01396a2acef372c1358d84acaf595c1608d95105659dab51c0d1011159de1608f552d4659dc16782c705823c3c6688f68ad470b341608e14acef0b047b3566b893e4faab1fc4c1093a58fab2bc2c1058e5dec7b382c72ef609bc16082c71e1d590e6ea84c3283558e6bbd963584de3c3a862c69f2189588ebbd8f5f2c3709c41378f0aac2b137c35e55f387aa1d5aaf1c45b0fe557661b59082a1f30adc87c55cd82de0aec04355af9fb23d743508fd48b1f0da42c753e380da0cb41444bf5a6e206423fcc3ff27c51d5e3788bf50ff21d5aad1c183012d4ed61cd88ed04665eea376c6ed0c6e1c6a3eec36b06ee1192194c7dd0651217eae395c91ec9105620a885f0755380e7c184ed1c064ed2acac19b029d5576a4781948e5f0da41bc82888b63147c08585b087571cbc20a83c30755096e015825aa69712d49a550e78576439a9c2c65d270929ce3578a7281a7063406951af8bc646ba567d6df159d09de1b38276991313146444b8d87b22e32a6bc43b29ad314e3d68c52aa830584bb45523897e58e2a67c79b299d3dc61708f70a71313149c44b71885a2dc262dc3e918b516a627a85a88f9b10b43e64341802a406a024c3410091015e00080568eeb1534aae425b856a096a195c32b0ee9439e01390e6aa1b009cb1a54d797e25cba629c69b18a5533e26690cea97b008caa054b58e1a578a8acc02522b145de0aa9176a62f0aa498b51b5865646d22d2c5a5037552ae1668ec486530ca423541e7815a079c0584bf587062fd2a50c70506bd519e0068220a8b7098c0888070a8ab1ab47f5543d8a6214cc59650ab86d242aa973d2e70a71507e6ee81611c5929ce3518f6894e329c453787b114e5506e2a5850b0a1239faa0ac6cf2d5d50162a3816123394f1e32e83b1059e5e3c151433f82fe069419f538587620b3c9c241338b8a04ca89dc6b10be618225c4c6a91ed52e1e9e3816b22752df6388870d2d1d2dee5c38b8916fa1e945bd53fb9f0a0abc7b54b898f561ef45c44b8797062e1c3d38b78a4c31f1c84c836520f533b6676814ea3770bcc8dd51ebaaae414c27e860f2c2a15aa706c8f11146174c3a6964f23d5375e9308dd71c194f5e10882c729694f1eac7913b02f237b29e2c73d0f012b9e57385310a6a2dba9cdcebb0b9a3ae29c3c7c920f5011e02395d8a6e3155c2659706a61f10ac21480ae8d8b1b143fc834e827b064409e801c82531604821406787424f4c0338128a61308c4a2d529f83de3db2476c39b06461192432c86511d949261c983f708c945f62a585869027204c0435157aeea1e4a87dd29f016142c62c3812c99c70e7c6714ea5885a1f443c94ea38c3a1a4a74dc02927ad39fe96f917c9ceb10f40b794bc9cb70de41414cef89621392669c5d32f7e47da361c54702ce0adcb0a85688c13030c67744eb85c21a6213fc2e104fd128e2a7873b0b11057661c8c3b0f6a2f7a068c60902ba03446b240d38be2533a068c0d302ba034474640d380f6034a250c717136e26cc3d18978875b4e1c93e40d38946034c93080d102d2057472b802702ea054c36185f119a6396c1d68f830d4e0acc25043ad897649840b4815d1cae17c401381530ede46bc2c383ad010a44d444793b32c463a5c2e084ea875b153c22d876f0be20a9c2098b5b0df20eb4731c7990fd9396e2f88e711cfe46bc35382b32f8239ea669cca70b0e1dbc7c186a70566334ca134ca7a3f61424285953f0096127c01884b10a9e124c8f693090dcd1b0e3618ca69a5712f42e384ea994f00c464e8ca70d4e0acca138c9f102212a425e84bb283e430433a874b0c1e42dca9f8e7a994f3a7475180bb0d5a46fa64fc6a705664c3264ed03b2a06120a275d42721624eba251c15d1cdd034e0b4815d1cae009c0ba80d31cc639d435684a1054e0aac6958e5a89434c3c8248e7081a7054c0ae81691cae0344930802709420b3c3bb80d32ad21a6493886c081a7537c331801f0946021489a888f01a62d5c65340d38eee198c00f80d2894718743bb82ab193a034a250c16902ba395c93094df0eee054c0688663003e009c64f8e6b097a170485a82a701a7328c2c4927126565c92068c177249205743048d6502d2057472b80d301a25c42069c16902ba395c068817502a613ac06884a10bde39dc74f8e811d3643ec28984a302424e9c069872717fe1c5c75244eb894617bc27591570962595c4638e76a6071c5cbbc52438c62421c12f9000a47b197416794c2a347453cad744938e261c442494e83859634aa651d53b2ad1182691e815d1d1a1824930816902ba395c0ba81531946186c74192572f793a6638b85c30a793a0e2f780c31cee015422b90fb2c8604a41d0964c9947030c98197451cc9231e3bb94aa8c1349840b4815d1cae05d40a993710c12231c6518e8324ae186c74b4e839cfa030cba24ca3804e09c402e8803113a17bc08c80c311ca1ac430d8ca31d325d247388e830eee1c5c2e1858b09fa14fa74cd7451cf5328e92b8e9a918f4984304816902ba395c9b88027118e09c402e87ff226a509c06197450c3639fc92b8e98918f4dc401391a30ffe44d4a1396228c134dc408c9261247a05a40ae8e5702ea054c7bc86091d160acc4634609994a)) (q (ReplayFast.packedGroup 6 0x44468889498afdb1754bf657ef859208448709209014212dabf6c69f0ce55fae15682a91f055fa62b397e789fa5d9abf2d4e12642223c44a8d9911e220ec86a94f4afc71a7c3568f5aa8bf1ab44a44ed9a8be5452706c8f123ee3b64706564f8ea6593c68957df8aaa12dab49c4cb2d2544468889146aef300fc01181152fbe3fea5c5c81905620ba4bbc42ff85fe2e2aa3ed47d26155f862ed96f4afbf206ca834d91a8c63642339c6732fbb28d472857db89fa2162beac02f04224f5cadbd5b7008e2322429d7c51c8e11247ea97d50432141442957d5afaa3f9abdec0b32dbd4be61d88d1ea17343ac85c9184a25f155c81446738ea619cc89748538bb612ec268888f11463944448889902da045c97c88532f795f668ea8d9e90a7214c29f57d5899a416492980b309495f168d68e46a70b15449c2567f8cba0b3cb3f5385830e4e12a2dd4031c9946b6a2d91ad2fa9317662e96af1efd46b62248f37024646b4be297d925ba546c7ef57d9a8ba3a7abe2d7c50976176c268888f11e200d463a86a7055a5f646e397d10ca219d430796af10b15f6635381170976176c268888f102e584c00496ad2966367ab76c0252dd95f56a2d97d51fcd5f5e03d8dceab7310f426c88492b71456640b9158afab3cdc16897d52f52372abeac2d10cba11242668055004a176c12290af1122136434d8695006a4a2c2c096a6afa75aec7b584411e7d245608b8914afa3152c26584b6af973a4c47657bb8bbe17247f2574f8d4e3852a2dd74f28b6391ab81c1b50aae38741d8815101ae00ac8c7549381ae463aa2dd49308925f2cbdd945b25a63d9aa2dc4bb2e063e04898c2cd2f51438e01680b3008a438c89882e9033a0c44a2d81d0a9275f2cbdd84bb08923ce403d8f652b8e46ac0a9807b1eca5ea402280b30baa00b4a498895112e435441b97cf059a3e0abe7c43d2932516c0eb57cd914a35ac8c757cbaf7600b422484cd1fa602cc03d80451eb21a9c82782cd0d7a3dec21e89771d263db44768070af83003445857bd8baa141408b90d1103e03cabddc4492f765184be097bcaf9330746bc57c1af825f12897c753225d5f1680b8d94af8312ec22485d5275e223c45184bb2e065efe6cf8c1d280a3592bdec4492f7651846e757bb88923ccc8d68dc0abdf10f4af7574f9c8e332cba757a1869a03caba7c4491e6e46b46e556f5887a56e2812c65d20495aee21e974e8caf228c0ad85472616195c2b4530b80fe4c2a224c4491dad332625d8cc8995f170485a4449889232bcb7a4eff8aa20342224cec308925e8477f4847a67a3bb2224ceff195e35d422484cd24ea3bf2224cec311961124b5d8eb488931ab477d42ed8892211c1764eff9dfe37d293ac2cb24e95e8635388cb2c395a262ab968922453bbe77b8eeeaf1f12ec9d04fff8d3e3ffab01c69f29c21844b015783891218dc29b5779a1c2194433a5725ae4a134abb4c50519a95c9644788a328095c1e5b3808b150d59f60168195251d482690482a29dff405c77f558f806a52caa7ac61104d65c1a77fd58f1dfe413c16482cd20ba0a9c01a94f52cfa024496e97251cad5d261468aa0ae4b054c7618ecb1d6a3bd435380d9069a4eec77d888f04d6525ab3ed58f1dfe413c166967d29e95c762a185bb0ad159f682e81531d863bb476586a70ea659f4b898ef5123b150c2dd8569205a2472b3ec19520b9581630886c2ab1f32bc6ba52ddaf52132c96e54f59dfe00d480d8efca92f205c41d91ee9dff32bc0598d7487eb00cc83c943f04220fd4050809b205200743a384f928a537ce4528d6b01e532bea7a8caf2e3a3b5c01294971be90b6616c8a66995f5c746578ed709765d24ac7967d1be63be480f826f262649b4857946502a60a9c15a88910d361aa47c184d11dfe16dc3b784592e4a5812b3ed58f2e925c746578ed71bea3bec137926d28ca1a6c15a967d1d95563eba48efd1dae3bb46578df51df64c4c0b2958f256e395abb3c4a52aad5d266578efd2e5f0b74823571d995e3b5c75a971d2e5e3bec6fa931324da0aec76582112aee0342b97ceb500aa13348d88efcae4b1be4209571d995e2b4475a54f5a02e32ba87dd2bb21f5525e9939354a6b71534284940c995f3b0ca7a8caf27cd42cea4b935a9d5f10fc18b4caf9dae32bc0129724995f3abc76b812321663a9c657971d1bca008430e92292386142413f93271e7e05d4895571d995e2b3c75350b39dae3abc091971f0d361abc75a861d245233148598f00abeb187434c54f5ae3e3b5a757cec31dae3abc01f971d27cf1a9c77e5021a67a3792757ced71d5e408401185cd27cd40866f68ebb0042232cafa4eaf9dae3abc8108eeca7cf04649f3502189763b0ca7a9020ae4b3b0c0e18efa9d5f3abc75a976725055c7e01f971da92e2342757d6f91d5d4c6698c9514a2f305ec8bc5711833a06d48fe8e56ae0f19ec00283d5062d5be630e83f4adeb01ec6ba559182fe0ec4ac856f18cba0a92a6cc0bb15410e56382839506b947d620294d8a2671aa489941c1a3ea431a0dfc1bf039207140e089c887c71c041f156e5816a5c22361c7530d855b7e2fb899ca757513c25393aa984f30943d48c26adbb3e1c2dc8f88ac031e8c3d489b281ef15f42bd841281e703dc00180f2a0f725ac49683c712c9345eb0090f084bf14242c2425984b2) (q (ReplayFast.packedGroup 6 0x360a413c4bb090a003432b82d910e21124991888f1146175401a84cd104e4bbc05997a92356054c4398ad10d5a3c3a568c5f7133a1a2c24184fd24223cd2439c4cd1e1a1af435696de904f12140068871089251846c242d98cae003424288710892209c363901705b11b1e30885d529c2223c34f82ad02da1b1a413c65729c2223c4788485001a21c422485d50d3e228c3398663099a209c6b186bd2f924bbcbde4827a3b63c5a32bc00d0102121443888528bff21c400642d9983a195a125cc1d2fc9089e60e8c591f05083e1358c58801b0034568820e801f00fc0119336801b12144398449041e092c01f8055001e1cd404084cd235a008c7fd81150ffe398440b883b006a4c1413782d90c1e39dc1a696ad001a089a125c20f25a6003c6b2420f904e39bc007cd571716317472f8219007e01fc23880d928c63fec011869f0ffe1ff4007887b2a6e092c2ff820e9cbf06f40408485235a358e34f94629aaf405c4138b8b2a361cd46ca92dd1ec5317680b8b8b104e1cd462e8d572a364b747b04d57904e31745c584cd090a364cbf3977898bb332c41380350e6a5c5c79f8b8b037a0b8c6ca803f1ff61ffc8ac8f0e97171cd424291e10891209e24288730892209c25d86a709a6225c41b8b8b0e6a5f8401a94b31ced2e2e41386a7090a21cc22494630976134c44b8837112a4354447882311e2198c09182fd0e6a1d0c6ab94b117163a447bf8155099a045c2ed81d72fa6178c35e8a3d180201ac4ce4b8ba9621a9c2668485260a183c5c58c5d2ecd355e25d86a709a6223c478889521aa225c41b8823090a11243a18d6310763a746ab80b3292a397a74ec6a7090a1124a318035099a4c14307906b296635e47bf82ad1d3a3ffa835c2b1262e19d46c08e9d8ca25f426b1c4850892055435380812f8a52c474e8d571ac63dfa74ec48501025f14a5886a70892518c6cd8e91890a11246abc6a71aad39ce0c791aa9cd309c4a1d4e5fa5ba3dfa6b1d7a909960a9c2ed90e2904f1214439844905fa1cd44138d6329620b8c7c1843d0e6a52c47c1803f090a112408a8ffb02d6200c8ad85db03ad358e242882710e602048d684852ea61122413c48510e6112417e8735104e358ca5882e31f063a743568ace9ac700d4413848510e6112439a8081235a1ab46b1906b1cbd358e4398485010246b401a87352e2e1ab42428873089239dc567c5db2b71209e439848508920bf439a882705c652c47c184bb022e176c9f895ee85c752c42669283245218741718acf0afa1604386870f0fba1a643f686c0904f121443984490e6a020426691ad1ac6209c73492dd1fc539a66e293052fa2180c8f997669ac721cc2428081235a112439a8827199654946e34d57822e176c8a388492bdd209e2e488270e8534b62528b0c90e7478439ac73510e65e52654cd2d0d2d22c6a318d8c8e6b22c443980c90e6a3d72560d4631b8122ee92f880491630204242887310a603240e3c1c71b8121ce45d80c7209e0b240648f33067622ec06392870312032425d88b11ce63a449e58611111e20ec98b88731cd122c619d88bb018e4a1c0c481530192036456092d30056413c15384bb1e7e0d347ac93cb0c22223c4468817107621ec07a80ef1162149ca934ac181b20cec45d80c7250e06240a980c909761a9c269888f111a205c41d887b1efa00ac01a834d23de03d407782630222149cb588070904f209ca2148bba3ba032419d8dc11eba00fc859470786be2b0219dd2331fb20326242833b0e0e112406488bb28c2359245dc33b0e0e12ec24284492646223c45185d501921334bf44735816e32a2383d1dd06770cec39a88bb1aae39bc25d84710e0e223c28384d291771cd419d81c71176358c6b291ab016655726b1c1c70592413c0638d649aaf3a0c19d48bb86761cd49d9888f097611c438347358676020424297f310a51cb60bc950a8e0f208ca3e462983125232107c20f117618a232bcf3f21f25fc219dc33b2ff639ba283c69f1ed10ceebfe865706765fec73084850a0e11240b685d52766223c3568ea1055a1844363c5052a01141e9d9888f102e20ec016826b18b223c445180c7250e5c240a997eb1f063ffc256919c8a031754224433b838e4ecc44a90d5111e20ec47886ad0676358c6ab82ad0c2200ac1358fff29ea0c4411286511ab60ba410693468677071c6c293b3111e208c8fe91a7083e11c425d930b0e6a058419d80d9006a22543fb883b102e228c356848504d647bc39684490baa159c27e85010a0e2164307864f0c961c1c31286c68e5b4ecc4478817107600d406c826b02c247bcb7296ec8caf5ff432b872d2cfa406e17297a88caf071c32b8d6498b300ac0bc82a9069a519c8f74657806a198c00f81c72766223c41188a3097611c4242930b0ca2195c62c901b089217542b3874309fa360442c84cb25f612da32bd3b3111e208c0b0833b08e212ec01a8663112a1fdc45186ad090a09ac80d84490baa159c27e85010a0e2164307864f0c961c1c3128656a3df0aa41a691eeaffb3a7cbfdc4bb27dd1c0e3818858addb3e0cb768d9ea7df17349f79404aff3525c3ff57f786ca0d5abfac0c722d95fce05a916caf2b46acbca97a8a03702d480d57f18ea6580a6dec07b1b794c7e03d8dc0a22312ec98f506b84d652cc8888f8286830b4432e834120d5) (ReplayFast.packedGroup 6 0xc4418b8627082e0bb2226c8b10d3e1844a7088950fee43540e1800d0976133424286bd1c2a09ac15686c719a6193cb0183170892393438a874b0876105493980bb0fd648944b5400585b2001219dc1c3001a392a16cc1c3001a09b603d8d5281b709b438c864e800b070c0068e150386003472588b104d61ab40e1800d29c21844156960302b2223c44a8891192a326431288f1107643543fb94f50cea001432784ad0caa1bbc38b87590a2213fc06d8884838722c419d97b30676008445881c3262609ec0a982d9090a3ccc7878cd72cbe5d742248f350bca03040d684cb1b325edc226845d21910cee19d82d9161301ec6c2433ba67a0cec16c8f3305b23c3c16c95251e6a22c49d9888f226a1ab416c84bb222200049868083055e316478b44a1911e123689a90a086770b6478782d911624ecc447913521423ce216cc8b109760b6480f90af11224e8424282d91162334425d826f203e1ff4a3290af112213442668055094a21ec9be848d0c460cecb2f84492eba143c250848504de5194b2f84490d362602250cfd921a63f8a19dc2851e7a2c2437a8b010a56277216cd33d05b24c7c16c88b10976397c7ae42d99d2222c419d848509420b62413c76b0be25664542932d0d29128625086a90052209c15382b51d3a344c0c69758904f1214413807b0182374c6e392fd20d7434c84e9402894312ec01488d1261a223c15a91350106054c15397591a263a743bb94df08ae4c54acd86f90182128274ec07b1b3d344e03d8dd286773a4445884bb1cbe344c3548d951ed612ec242833b090a02ec9398f630b82144c5684d13916212ec72f8029099a1214468930d111e0a9c15a91351e7e020c83586c11d3a344a835d67f0c325c3ca614e9d9cee0342748ce9d1d21401686684489d3b22c466897d69d2322c466884bb1cbe3da273bc5f12c75397e01486ad2eb536f606c815f01e93666060932e9993152c060955f09960c9425b82f72d4131ae2fa899c93030b1463548b1930222c262ec00d1aa5260679b80291302317425d931d1fa9317666482b5054e12142248c5d267a36466de8f7b01823642664c02919923f526c8c45705e6593419982630d3651926abc3c90de21d62635c0c12aea492c1798019066602b405484572aa6069493c49819302121416c49818052355c63582b518ba2604993975d0106549462c8f7e9303260403d95251b85260626684850b824444289803900f61294060897f13020bcc62280a898d700a425d90b51aae317424294fd0b6e0bf413d85c10bb201ec0608c6b1b86373426581ad21a6500caaa94189b0717646e94d63869a05d40794d5798ba355c6b1869b018253f415382b9056a4e4c7c14d63818200a425d930d28d20ae415a8263200a3e0a6abc07b1b9e030403d802909760ae485a8c750b6e17048da8dc71aca06b4a28803925b5344e0b48448995f003470a4c5d98ba3d9a64fd6451e7d1d7e3af87ea882b0f0c20a4c5d91623cdc1559251005212ec2428dcb104e42d47ef85db24e6112262cd38501a12e2e1578d2095a317c43b5899329c6146c2a685829583144c4cb48b1801a391a439c2fb0356536242fc8f111461d4c68981792dd1209e25d8cae8e6b1abcaa34657897617fe0108c9e8677226c22442d9ad6e112216ac6a705665872125d0cb02a1071e0bd9680819712ec05bc2b30d4e204a047c027193d003604780b7006a4b5c00640b7811e0034a2e80b7011e00340c284cd090a00d48f0844901965c5c79f8125094a05ac6ca81151389032e242808f23c211240068185016e133406594b11e7e05ac0e385070d7a129454341c7890a112405b885f1b21032e05b8f69090a023c8f08449016e397c6ca40b7811e00340c290fd011e4784006945d030a4a2c82e80350102133424297c50d5a4c1406597170c320d7c05b40cb899a1af42668485011e0034a2e808123c25f1498286ad030a4a2c15380c9094a3362064c2712ced02de15380352e2e4c14252868b0d1e3364b838b9f182209c413583e11af1023e0478735019202dc8ea92171fb1023e05b81c705aa550c0408485016e1cd40e3808f10a61124064869f1581023e065817d011d071e0e395d1016d071e04084850496214c06486632fc611240e388b084971cd40be90fd016d032605b82d92a8a121412582d90676112405b80c923aa485c25d85d509a2225c41b91d51f065bd47b4433bae420cea16cc24b016e1214064979923aa1124a3092171b9d092e05b95d1090a0204125885329c2223c451844911e25fb405b80c928c25f62125c0b72f320322113c2b11af102de80b80b70496089c6658fd8844f003405b82270cae092c8d5818329c21844447883b1eba4c5c7be424b806a121400680b7044e195c43884491afe092c2ff8d8d1b7e1ab401595a305b236622ffc00d016e195c242887108925d4c7ae424b8d3e22c4156824a85b30aa41a6949902d6212c41d9467292d089e79980b7a02e02dc16c8657001a12ec24282272e4211249918895112e435441b8ccb090a5c8422485d5006a02cc02291ab02a6060c7c18f690d5a5f3a113c0b705b2195c00684bb090a17fc2249323111e2254448881710764354857901f044e365401a95a30d5a09aca4c8d9e844f00d46c993b9044d02de16c8035001a12144388449104e01ec05b92eb28c2)))) (q (q (ReplayFast.packedGroup 6 0x256168834102fa0252494cdaf0a86473248ac5cb2b4d059e0b38ddc91e70d34044916307cd234e086852091a306247bc48b9802a4a3a0eac4450bae0752436c86d07c91a4e06c9006853f0a7c349820d259d22c622285d717bd221e0b894b71022203c86a915b088a45ca442c1712ed50fe61fc916a801b00341358d40876b2cec25b40498062187474182cb042250fc1da804890a74b8c25b47f584de3c323c3c6ab1d5d1d66604864718091cc6b348f3e85ab1cc47bc426d84da0b546d947578a262c72398d7d32bfa3ae232bc513145d19062898bd285df01b411e42ed92922514320894a85ab09b46c5826b1af909fe00e84f901c909b6bbd8f5104de3c1a006d77b1bf1001e92b8e0e800300041368007001a1d5c01f84bb090a4a8c22482ed0d3e1a8c6978feb0be246d49b38e9e8003001c00687570042000425d848504fe1124ae488d30eb24c32136c2ef0eae1cc400680070002195c16a878704da0eec1698d908f0f0bbc0008007001a1cc43ab82d524da0aec36a8f7c8caf195c7ac931324da1d66068961f22090bbe00682ef000d1d5e0068007090a1d6494a844905da1d5c16a817501a23e0c2a880d31fce1aa47f645078a0e3d923abc7311fb10bb6b8f800c85ab0b54006400fabce2324a2c400d801e003425d848505da13449f085c10892598c6e342ed801e000444791350eae0cf42428001111e44d4003802705da020a38cc2bb1a41003e006800f226a223c4688719001a373c3acc001099a121400691b08e331a9c6ca44eb8c3a13aa007c007001e1c648828d208e331c640038001090a0bb2007c00d000e003c9588d9d0002001c00792191a41003e3ab800d000e000438c800f2c411d5e003848520091b56b0f80d085df121494a844884f3115c10882f32a661b54177969704f212cc8644731800e4e04bc742d5aec2001a065d33f2b99003603d8485000e00340b4844905aa05d479f80d12c3e0002006c0cb001a1cc4a708f668e63001c959888e8e334ac400340cb801a032c00342d5801a0b54003402fa8b23b12006c07b005e00347b4427fad6e001a006c02f000e0004242827f001a0bb60b480d12c3e112213fc02f000e571c9ff426d82ee5952017c001099a49d2007cf71000100360ba8f82800f00bc003800d0976003c136402f800e003413f974f1c2a451c44b8837112222642ed8663000200dc01781bd099a121435e8e470c4a0bb47ba848309fa045cb7a85392aca14fc70e85131c9a1c543b78e430bc61fcc51e93f713390bb6022800d000e451c44b8837111e23c42ed8c9b04fe00bc00091c3006e06f4091848528e2185c8a78211003a041c38c8e430a260bb45fe806b022e28ca38ccc9b2386132ca0d8e7f096e038c3288de1269a045c0aa85e303ae1114726427f80020034266848504fe01ec8d88e4a84ff003413f81591c8d09fe01780012386001c0de8123001a326c7258e150c3a070c13f8acf1c3913ae3bb84ea8ddf1e6c2fe46c7935a01ac526465ba9c648a2017c00d1c7a001ca30800d04da00ba312c4a501aa260a017c4cd090a001c0de8853001a0564312802f195d166e0358928805f001c25d9323111e23c445185d5037a048c0008219001a166c8eb802f193638749f7821127ae56dc6f04625837a129409280d51229166e9918897106e224444c888f102e228c2ea811702da1414b7a956503ae03cc8ce88b90a8a1d5a024c0490485159638b8c2e8a2314b44c244ff8b761592243d6631c850cee2a3960a800f001c0068e4b1c8e538419d800d112242bc9de826c867700040068007099a00dc70a86bd1c96391ca708891215e223443d869f090a112419d92730176390c289899708871484108810c8677003400080371c8e12ec26684851aa61294138937d161a461c9b9852d181d0bb64cb89a9090e584a16cd0872d7218aca6c82c70db645040d283b88387142491440dba6564af2021c65b2fbd001e003805500021334b4840078002133462e807b24e9000600681c300023812002c6a9224d00064588001203e12ec3fe887b26fa143c85788912642007c0e1800d090a392c64d94f12742390c71e854b0996434c25b8449265644cca2d4001867601ec00688b1038605640038485089200040e1800d1c2a132c19d88b105b212ec2e684d1112a43544478817000a198c00f81c3001a11c413594991936010cb818de08087228c98585670ca213f425b92fb27b5000600082ec80835d1c3154007867600040e1800d24e6390a000c33b11620b6425d85cd09a22234445887b112a43544478817000a198c0e1800d090a150c28991110b3612242cc8c951932385400080070012010c020819d0c4a1094356826b1db2110c17494d901b5110e3988315110e23cc3fa84430f0d0b6616c833b83863172176c1c3001a390a16cc00505b2070c458800d02b2121417684490386003470a81c3001a0cec71e95251c851136b3f8f7e867722c42ed84d9112a43541359499111a222c0e1800d2a4638f470e93851bc10bb60e1800d24e602ec0188e43038622c400684cd090a17042898e3d15a239343608c9d237d05663568e14800b001419d40dba31e1122002c2d91162538444a87f70d3e184406d8005038600340ac844d1a85056634f861129c2223c478889521aa20ec25d826b055a1b1c66994f502b2) (q (ReplayFast.packedGroup 6 0x49168f811a5e391c7d388d91b96008485a82b505963cda1f5c8430eea1e6c16d8ad50b8e0fac2fe8bee87d7210c3ba879b05b62b542fd85c7133a0b6c5bc879b0e46114c18f8a2312f60fac1114a2398ce426430c86988e47171c61e879b17be26d45c687a30ee6267c80e87210e462cac5d683a5043628f475a8f33108f072c48e47758f361aa442188471df634bc3ba8a231d3e2384723484790861aa442391db25da340e77d8e9f22ea372a423c6a91c8e53e47ea4843837a210c9168d03108e37d2681c79b05b62b542fa84570b8e03043de416181a238f40b08de08eeb0bf413d82db0ee92fbe16d87772b321e6c2c1897b19c626d25c8d1111b7521de18f88768eeb1ddcaa6818729861a643ba870124d50c6618c88f89713564c6814b59af4a1e443a084b692c325847654a238bfa288a48ac16b12292d4e23597d317bd2b9eabc85491d092af605d8797210206ac5504aad9d26119a43bc2d10cba409434a82230e7a4242421c79b0eee560c0c682db08ae566cbd287210af11df63a8877c888f3a6c81781c688372bfc5568b42857b2f7c5bc8c3d175a59ec20d8447043621dc42182bc94ef0a14136894894df2e2469a8fc288ab2b9c22a486fa4523a8c39c92028f8330f455e859718450f2e1e58a6916a60f1c5ac43cb8f820f741e58b908f8329dc1e28a6e8f4f2a4c5e083c7175904060808b8d0f4e1f043d78c4e8f4f2e340808bef0f4e2faa165c2cb0c3a21ba5e5c17f2d091bfe3bb82d70c3a48a4284926324425b4c8d8836b15c61bfc9bb47a99796303c3d48c128b7b3ed42de8fbc9d9b433c2fa8b8c8317062c9414b9b8b0607dc2c443cf97360f3a4b2c96b135e0f244b24e75981e304c3ce8c109a6b1aac7aa4b898d5e2e247b349a9979626a45cf4c7f89fa48a2629c2cb2be931463cb879106ca1b2c391499faa0648a227bcff309ee08da3d5c99f0f5626b43d389b0933f268c4cf87a51339141eae4850697e75decb3b43f5a71e0fd25f8c1ad2e210c8e19193b481bb1b7406e4b8faf76562254cd03b171d177e3cd85de8f731ee454c4b938e1e2e4a04acc7f01290f8e38983e297d312d49044be587364f8a5b5c36f16d52f1e2a992a886530ffc1944bc39ee2485a28bc5530a2d2efe01b95fa977b421ca3946c58de21b125ddc2af1ce921461c188508da712d49b740dd8da6037241ac5db10692ec60198d3496d70de48d942a1a14a0a8257cc4b32f61298eb7f8a628a2f038428b477d82f6503a36dc6cd0db61df2540c36b06f60a22180cbf72e62303a17fc30105fe2be24c4c57f0bf5261e2248ecc879f2fb453f83cf177924c64c48986925f07cc0ff858688ab2dac4fe43a79262177c49796991db90d46093870a84fb09f41a8845502420e9a4d9c1b52d1125ee61c8a8118751efe5ef8b79060a2caa3dac7b512f61ee43df89b292f725e43d8897a971f1c84826823c92633bbcb5e8ee4925f172c2de8eda8bbf177c77b85c71dcd24b6498892f0f6224b2599cb330b92574a5a2c9ad13621e744d749b5987a30ec3d18bde8f7b25d44ce87ad13451eae3de87ab13692cdebaf8f7887af0f5c7bc4aa38e4a1faa1e1c97712d60f0c4d74a818f3a30f24bec97d15021efc3d689b4953f0e147bc4a81935a1ea44d847b5935e26b43da8976873b163c1ce4951803613ea1e8c3d112a129ee67e801c8f6f270c53d8a8082bb05743db8c3f0f7e2f8a3dbc7b90f6e1ec45f04a998f3e1edc5f249b7936e5804b7b8978929b2534846894a919f233c59b8b2c8f2b10e43ca4a8995322a245518a9e931326143ce898895c71c4cac2496993fe2e0c2968b7292c310fc5ef43d187a20f149ee43d192c20f444b449a7934e2ec45e149a7934e0f541e48bba934f2e3c1e18b96934b2d1457883c915c525f64bb89790f4a25f2176c2ed134a191c32189a697375bac5da83bd178d259e5f5863717d1258e4b1896707860f544b0416782ce3de25c9c6fd2109059e91381671c592e36080906518721ea45ef4b5597262d545c68b9b078a2efa2bccbf10af2314462987b117e52e4e21d8b9316a93f462e48d6e9ddf3f447774707a40e1c1a8d3c475161945ce44890af2d9d35763a18d5ca2c735a43a18d58a2b33e748ba8e7ca2833d14a8d8e64a26753ac26c5111822a3b9a880cf6b0e2e3d62871cf5f1d7e546c7364aef92922b34577808b14ba0f1c1e083cf15c22bfc5a0839323e9407e80f8af8a1675dec75f50318baa57b24aac43926b1254e3cd85f492a325444a983bd12a9407e59787a31661401e00591e6a00b0ba4a254f3d80a24dac92280d49e270b3c7bc4f0daef6517a76ccf0b055e3dfa757c5c129d93a763bb8ca29d23214c3484d9d901e456c8074d9982ca151c5584d918e2e5eac2fa8c389a835dfc0564d27a63240aa689cd270155221e2ea86af110d334e71887171c6d14e608b8538995f52e44964735aa9e1cd264cc2ab216930162828c04992b0aac8804c5d8b9a5d8c93e4c5995a23c241578f1297131ab45c44c0995a23c141578f1095a30ad45684c058b76150c818944895a30aac79f4acf8a8605e466a400d801a353a4d4c3d51821140e28191ce928b0d7c382861927b520fe015834d262e20fc07a44bba9c6146c2a6858886833a6c89a888f101221ec25d8a250a264eec00584890c6a096a129c2530505) (ReplayFast.packedGroup 6 0xa9c18b812517f5211eb0d826b1b01210e01a957290035d4c6d246f38d4e2004224849f23f654fcb80870111d20b242798b670de61432400c8012e02176c8fd849f0d4e30042fb857d21f920e6b7a8f7e900300047d047d9aea637123decfbd0f7a3f743568e412dc23bca3decfbd0f7a035435386250fb213247ef8dc705661a9c40047f9aec6430a3eccdef1c7e5d4c6a647bd9f7a1ef41e7c49f006259ac26483cf19651ef600084491c4621e444d47b9856609ac9a947b181a60b9c6fd8b668f4b1734bb44785966657123bec0011e891dd66b88773824a046448f4723824a045c48f46ffaf825ab2379c2a7056258a47bf46db8bee32f44ce46d38a12460234cc12d07c51a462fb85bd823612460928a3c88a70acc65094b68883460425b43eb81ea0906960856a84271dbc8e1803708b6034c9e885f10a9e15348a787f323a6084c37c906704810f3ea3a84908713528c8614327804e5e42107c20f1e4d0c7eaef942685bb1e0482191c085af0b1c4ae42cb959a4ff44ff42bd859a2b320e1c28504da2d0a067c1c3019e025c2e18fc31eaa1e6c53784530eee3de421f8bdf0fb222da0e1c79b019e29bc04b8f551f863ed42de81c305ae38d415e81c31eaa1e6c537904f25160b2c7718b53080222c216bc5bd1f861e6c13b8b79057b1a1c6c84277855e0aac7bc8f711e55070e3cd8a6f0635033eb97879b057a425404b82771c6a170c3bb8f790e960bf413d80cf1dc611040b781c3054e0b5c795802911e5070e68e87771ef21dc40e18f2b056a2dec3ec8b5e838718740e19268819f1ddc7bc82fd04f61bfc0678f2b0fb20ad43d5832716f509de3cd82bd212a025c71a8fb50b7a150c13b8fb50e960b747718171004e503a16ec79b019e1f6422b8b7b1ef221bc15a8f2a819f3f0c3cd81010f7a267c80e80cf1e5659ec1378db6857b0bf413d80970f360af416e922d0d2a0c7c2e583a719761b4a18fc6990c321e6c56a831f0712319c4bd431f8d3218643cd8ad5063e1dd463387a4863f1e6c56a86990eea310c30c87b118ce310215ec2bd0b860c7a15ec0971a3a0bf413d879b057a0efc99595030d2a170c0ae95f90f710efea10957e857b025c71a8fb50b7a150c9c1827785b60b5c7bc8f2b00521df211ecf211c520eb47a5421b9e420d347bb4097879e1e6c04b821b047a1a3c827928b03ea262211ec035090615ec2fa421b812e1e6c2fe809700021e6c1e782bd043608f44a987710af61c7c8fd91bf1f4d08f610d80970f360f3c15e823d12a61dc42bd871f245246fc1428f6717e6252210dc0bb012e07a40ff80010f360f3c84a82bd047a12f42fa87710af615c438f9229050a0efc20d8ffd09922fcca8b86831ece097458540978f360f3c84a82bd047a171c4ce821b059609dc01a85c70eee0b9404b8b7908021c8a165c0c705960a1459583dd97e63d9c177d6351b29086e2e382bd133a1e6c1e79095047a0f7406a821b04ef2d4c23589611d85086e3cd87770ee61c7c080840107f60ffc5498bad16f20bbc1f5821b16560e6c13b828287d73ad479981711c090bbe30e82ef24a50f762e382bd079e1e6c84a899d0596535408081f303f2536c5498bad01ce28f21e7c2bd0b8e1e6c18d85fd0b8e0af41ee831b00021e6c421832d0f2e4894bd295f906ca1a443da835916b207d41e784c91eed0f7615e85c70f360f741f585fd08a71e6c61d845307121e744818c3887d713ac15e85c70f360c6c0c68843065a1e5c91297a52bf20d943489083081d0f7615e85c70f3617d418d43bf9e963e9c7148e5f1e410cb62bc81ff16890c6e3cd8c3b08a60e243ce905518710af611e879b14dd08f618d82bd07d61e6c1df90950bfa171c4ce83dd0db630e40808327065a2de4595823d29b62eb410d87171e6d08f630e922911ba08f236dc7710d531e6c38f43dd8b8e26743a58663003e1e6c3548101064e0cb45bc886f1656536c5d6821b1e2e3ccc1ee891c8d531b6c42b874b0e1a1c8437990990fb21b9c5d683a517be1cf451e8bc1077a3b2c4238f7c877f0af418d85c70f3617f418fc79b08a60e243c2897b073e0efc511431b857a0fac2e3879b0d5258b477d84410dde0c6c84a883910ee04043fc8b7b120a391c3d582b5063e41e479b4905a5da5c8c68148778f36267c390901d0fb23cdcb3d8b97043a086c5ee868f16bd20e63a586a91df61e6cb1684410b8e3f540b99511115644f441c81010ff221bc5bd8f37056a391c43b904e8ff304043cd87f90f5520e63cd899f0e4240743ec8f372cf62e5c9e4821b1c8e0b745af431b8b8e1e6c41c95f9063520e635485c70f361dd441c8fd512061e9462187b118811e963cf87a5187d240e6718c670c3255fa41cc5c70eea12f43cd85430ea205cc2b489031886241445087a5107230fc3288c6711b3186434843598c3a0d62421c79b2a0640ecbd587270e3e32749ed974d08f60da41b386cf0022129428e96c50935114e3cd8c3d2bf2425418d43898f360e2215ec2c505790efe3cd899d064e0e264da831b98a2057215ec8430f36114c9c182bd0ee21c7c06091be857b171c1f588430f362b549c181bd0bea0bf43cd866316f2267492a90910e7a2f04111831f06362f7c5c68b2b077e0e2439082bc90871aa422947b98eea0c9c4d1879f13411dd63dc906117c5114e1f584bd0b8e))) (q (ReplayFast.packedGroup 6 0x1a2031d0c7046216f437086cd0c02146c03183231602047a191c03110de0b2a08fd68f00d34b547c540638b7a1814370803105960c8c08f806300d24044033939d01ca0694bd3432380620c8c23e93730b7a1b8428d82cb046225ac3d892d51f2125ae2b78bf8864716f4ba38322910b144c70f431f804e0c7a2dec0310381102eb5a8fb0864708c43488bf710ae211a165d5dd0462102c19185bd1dbe35b41388b530596142c092811913d22884142847512d50b2e76f8d6d04e20b2c8278885024a04644f442cb9dbe35b41388b5f29623de409282b10232288c44282ca96bf3b7c6b68271050a3ab4156812514452d4e76f8d6d04e217dc76d85b916561cbc2d98ad5823228f22dec40b064616f4092811715aa52c47bc82b1059227fa56ac28504da049408b89e88b7b08c419185f70b8a16f46db4965850a09b459546258cd65442191d5dd08165ed419143c39d264a7a191c40b006a08c419194e3016641748278625132e16042be818f012226747bc85930b2224cc4d894ab0872259492483c290ef18449e64323806a2164059905d209e263c1538625031e3de41918977087a261c2898877132d0c8e191858f1ff2011403846258bee18944ce4a23963227a456680e901162972205c40b01aa5774092891f022e04646b64989ab26132402880ad18aa00748a78905a17a12dc3d2c25d0935102e1e7840a8c4b17142dc8eda8817102c3d28231081618943508edf1f16478c6d9462588161892442c285225246423d2ce310d421892205c23108161e94a7188851c6237ac70f86a10a26045c5fe8a3308ea52ec0378c29185e19145914885abba538c15984fd110a12344c385c51a42009c0b4811710122034407900b1ad6456c3a180f128fe5bd473c80d7033a5afa246c4bf0a262ff44cb847500da30a459186390912123443e48859dbe3e2c2e2851302d2308c2be8a8c90ef146c36786e1110a18823d2c2310f4a37ac018847d0906387c2898e310d42045cae1851b0a421b3c370810d042218823d2d5dd081608c47e18f8f05660114018847d0906144c3d291c310ee22145b98997047201ac5d280eb146522169d3852106d20434392822f170614cc4ff487796da305c11795be8f4b009ca13880910f6289400587b91e55102e118840b0bee538c3d285b910ee38c4b9b8e1e90ef538c3d285b90a8613f42fb82b310ee1a8461189050a26261a43bc8851dbd1e967d886a110ed102e11885f7081616e446e8e310d42141460d440b8bee3ec476d86a10f4a171408b93a714790f5e20583d692d752c45d8496185024b049c548d1854e0ac4468928a923b0354b6f48f3856623ca482c5431109240e348885691e75ad46d748edad6a3e1a46ec2b32d6922de20a896a874f0e9c4ce48b18a263c6243bc5f70f4921be02280bb00e5215eb5a8fb489ef13dc7c347bd9c3e144c01887bd17f9211e2828e2c907317c461148018bea2fe23ded4e308f91e9676d8f870b8a5aaa38ace07072a01da348c2ad056637fa27bce1f2c4a5ad2118cfbd04623d847af84f70e2a1a448f08f611eae3d7c348869f0b9a1e943148f7f221e228c19d97991cd51e966c782852c462c3459584a5289a4a32348cd8f0d3e3af434885db023613644478891102e42bcb668f0b29623dfc6c78ebd023604940b58ffb123e28f44e58009011615fca5e89ff07be293a348c69f1666363c3488ebc8e2b3d7c6c7869f19c209ec7b58e0f0042334478587150f0a3d5c10985f11efe441488a930d02ea0464408880d095243048578d6b269a13f49784785a67a383a38ace0f2dc23af227bcf611ebe1a7c38a84f7250e5c84063905f2e12054c735904f1eae3dfc2a382a70ea647ac24f95d50f4913de7b08f5f0d3e3af40008f45093e47ec3c284f729623dfc2ed816b180215f4543478580025c047a247159c1e1c547858001076e3d1238accd11ebd13de0008f45093e1a7c3c2438980de2924293852d183e419c62542319fc608c41c497f307123ef435387bd04621c5405a84f6828f051c00e4715850a1a9c6e19623016a25221c4c7bd07123f7a326c4c900a21c54326921d24dd0e2672183891b8d1f666688f348f7b3ef400082310f7a031c82787d91f3e471ca9f82332e011f66063904f0d4e0b2406397092e42211400097011f2639ec03093ee8f7b3ef411887bd000241247cf43b7893e012c01888e923da42f4b2c84950e2212cc23f847d0c02187c81e922309e61b9c8788379076e03923dec0012092388c43c808e8eeb00047118cd11e3908c63de8fbd04623bcc7ee87d900025ed47cf46f3a9064312118cfbd0f7a08c47ef44f7850a211c4a443f9a0a6555c659860123e508c637983f909ee35c413886a7100232f4a588f7f05623dfc6b881250eea046416589e90116218c11888ed20e5200613886a7226513de22484c91ae209c435382851d620ab456682cd1efe2bbc14a828f2da212da1fcc0010de6200442185db10ae0004400959300a2132435384d9112e20dc1fc94b110710fe635384d9112a435444788a30002200409185f70db621bc9458b7902a60ac47bf8125147a2e4443b88590c2e084469c8bbf09ee0fe43df487789fa11d42b68671186921be353808b05be2a4c7bf81731cd236ea42bc285108e176c01a86a709b2225486a943b16563dfc2fb8a67031e) (q (ReplayFast.packedGroup 6 0x13241388cff206e10ec1748ffd1e7a076c0d580d1207e297202ec11d00ba36e46328c63042504766438e371916084a02ed0c3101a42bcac9918b047d00f60e18063059608c42ca803d1ef20ac402e8d491b5e1d4c0bd8087101e40b4494405d84620b2c03181c30b2a00f42de805d1ef238b42a182710b7238b43a98385108e15a408c802310be22943ff92b480bb08c41658063038616f41388595007a3de4158903705d201742648ffd1e7a0674573816715623a1202ed0c3101e40b42a185b922f100f62de81bd077618c4138864d1c5a342468382b319fe00848619037101a105c857918700ba047401e464d8c62150c32682b30b72587c6ee941f108e4b2c140464d8c6216f42dc81190c9a0ba4333c27111764622326c0510992512c9b58ffd03c228f2318c8f31a911836108961f14f5165611880630b2a070a221cda1094a144c2218bfc8b2b16f401b84a51b6e09c4586872f26e614845fe8595056622122cacc0f161a336445f825511825cf227bce3109923ff479e819d2c65070eaee81c288175cfc8f941c380c60a147e18fcb038621dc79541c3a0da0b2c031826d050a13dc20588d104625b947bc8aef0be225945868475244a4d140e183b90b2a2a9a205c063050a09b416584f711a25b947bc8fb50ea62d0483788590dfa102a27bc4f700c609b414282cb04621a4456682e70c1a063452e86310cce193471b8dff27a2469c43b464d80a213241368285218640dc4088a7705d21fdc7fe944b03c206a44b289e90a6214d458c864d167d199e6dc8d4901a61544b2e46319f8a38c477f80d28c1b1a44136860d0c62199c71a8051099240dc174944b0b722592333d6b51a9118c67168daf1e4a430c40687b9215e3452306c26d1e6e38c47d885b90992014481c900512c913de031826d050a34b2246c34d1e49102e9e28aee80c75774031438982f613da031c063068b0edcb8041c1818e238a031c2cb0462018c9439721018e21140c4904f0592070216cd4e30a422164117810c83833de403282d910b204b482181c11162144c7c58f872dba581473c42d99ef2183c83781c11162144c7c396dd0d8639e20e0cf7918621d4c7d88f2504d60d3459193091749047e01895572e8e0702032d4e30a3601a442c4063859608c4031811f046a0d1403293db05b20e242898f911c3e17c41598b790a5214ac5c194bb13fd0e266148b730ce20acc1588c312d9238da16cc2310596018c08f8235068a01949ed84fd00620a9c2058f9119ea3e2c70f8cf7042617c40138f7902ea1234044880d1ad6183431883890b021fcc0f782d887132a4c2948a9a85b3084402280bb00e2007416c838901ae18dc078852b187118c661a8529189118366118a8d185e060429a92971cf1102e11882cb00c6047c11a834500ca4f6c2898c29081638c471b85f11846123461786450a6a2c8c0378a32891b1be483393c08817144c6148631054e4f6c2058f79091a009c0ba8089151a20240c085811d1230c4333957a8817123411fcfc51a1e084a032c2310596018c08f8235068a00c4205860d042208fc12180650e0a49da306c6e11c3e0acc30646e18a262dcc15986e0881708c408f82a70816387c7c396dd0a860b1c7bc817b11d9102e11882cb00c6047c11a8345081600c4481806f2171240e11882cb00c6047c11a83450816144c6148031058e3de448189691c61240e27e82a7091a240a4b4c045017601c4145906716a5240e7d885430b7205ec9d446318e221c345a98d1088170a9c205806b0c61102e153840b0c1923b670f84f7a8ae45e2205c51306461be44b5434588ea187c20584f711da0a9c15982b1068a38dc64582131ef123b623a861f0c2e183c3d8851310720444ae147b19f2233d470f8cf70be2453c9a287b10b0520e628983231466305c81d853110711ec63a595df2d4513de27b88ed05661ec2476cb7316da149c4ff806b12b913de27b806b054e18c6560860d91da387a27bc2390c1e183481d872508c20b1c7bc84f70a2628cc60b8ba517ae14c41ea8c230fae30c2306c2c71ef20c8c27bce1f1f0e5b742a1960f21be45e2205c06f20e208cc4b482b30646387a11ac0310885047e03182cb04621a4411a8903023e288c17384f716be116c20593db0be24f3c5c880d30a161fc439284b5229e4f0c1b386310c1913de7c588771e31102e34884f716f6102c43b96b51e49288e5b98a230a263e2a08fc69100de047c9ed9067171a2d7c5c882e712d12d7e7968b5f1f892e462f8876f2bc5047e036811e971b3e2c78c86112bc12dee7188dff16bf18442898c2896a730bc31b8c2a9207538c9ed42358d22018c165823108ea01a428d823500de01ac5a9811e846b01a428d8691046208d44818b5396a63f147c593d10a260b9c5b94b5394460b9c9e88f911e5a144c1358b22920708c4034851b09ee240c3704a23959a2dcc13588b09207240c11842358d2201b4838823512d20b9c51193d1023d288e7c8851312d728cc60b80eb174918167c583238a2628cc6178533182d047e56084f680d31b3cba84063806208c40318323023e1204a7190b925361be4034411f84620b2c03183230c0a4e9c30f8b0128e2047a3d8ce1f0dc3211c2898c168c0b00c443745bd9c6223747d843238062431c119822d11a60c8c1598b6686474b5470f4069a76e) (ReplayFast.packedGroup 6 0x174047803d07b6110465e84490d4e17dc36d859b023d11060478227046200f402e83db00ca1a9c9439721018e413c2e081bd132e26740ef81f703e217d44998977123e165c1c589b10f9652ac45b89ae87b71a9cbfa85f7197a02cc4ce427f8d921b5a113c05d2f6a023a02ec08f007a08c402e8227006a1a9c982860f23c2112426b8001111e2254478883b21aa09fc6d394b31b2e0ac440c94f528620ba4af58d7a84ff1a9c01a827f057b5dec9f6427f8d4e135c44a90d5000252c416494af22b239a48ba8e70844f08c401e808f00ba09fc14286a700020f6c22485c909ae223c45188f1044e369c6d18d7b0ce60ab413582bd1b2d089e22486a709ae2244857889521aa5deca1d8227082300047bb4227983a089a1edc03d000208c4047805d04fe0a1435396e507b616eca24888f114623c441d81f31e221cc46cb8f73055a349c012861129fd0f6e0008da31f2a02d4786427f8d4e5fcc22484d70002223c47893050c1e09fc1ed82b11eed0f6e000867b1f321d4c7bb427f8d4e135c44890af111e208c00091d51aba089e000919922b10176208827f00ba023c01a803d046212aca5983db055a089a1edc5c102461a9c25e93af111e225447890d50fee2fcc01a94b3050a2cacac984c908820f6c09289e8895708c401e808f00ba09fc01a84110b820a1409186a7097a5dec9d78b2b111e225444888f121aa1fdc85795930992461ca59844107b60ab41588f372ea63aa21edc11112922b3418b808b17f60f6c52e44418a12142c2b7844087b7216458c860f0cf60f6c299864f1d91104604791e104fd0b7e2f88b2a84ff0174047803d046e1a9c1428cbd0bee2fcc595423780a2132401a80b510e2413c9b588f9052206a4146827f096d07ceb078a352c9d0176047805d03e603868e194b100a2132401a8c552b260b24108904f295e00745d897ef19fa185c8c0849b0c5a038412e8d0083e700f4047805d197a014401a86a7046212f49d7888f1122208c85786db0bee07cc11b82c921fa08445bc8153003a0ac406b92a51efa475474a42379ade462c77441f38d4e240447f84bd275e223c45184c9274a194425b81f3046e43f4255813f2fdd08de16f948d16f2054c31241f3899212dc6ba8f011df643f425590e105f609c462d903f16550176047803d0d4e08c405a905d289a47844ce805d1555023e01e81f3047e104404741f383e600f411884bd046e13dc047d701011d13de01e81f3046212f420882378892172411b4411876e023a0f9c231007a023c8248410811f00f411881f3011e1a9c06a84f70e4634fa27bc4bd0b824ebc44890af09ee1a9c06a912489ef462c6f844a18b763f4220bc61129fe40aa0f9c03d03e608c40478d551c9209c4757408f8462023c01e41f3807a08c40f9808f082d110e9f592131ff9105e3538285001a2c3425284c900a212f435384d3112a43542e08b2b28960ba418882ad1c091046047823f800238a20f9c03d046207cc11f42dda59a08aa11fc4a5006e1a9c000808f1a8e389413885c113062c3460081fb0e5e4dcc5108521181e08be2968bfc83e700f411881f3045e354c11785f1006e1a9c25e84d3112a22443fb90af0b8213240288211003a42f4611849b0c46391c1388c76845f084c2f891c3006e1a9c25e82b30bfe4eec44791352b2613240288c550422021c00e81532d1a038c2a8917f234507ce01e8231097a07cc2db93af112242bc11f822f0b6e08fc25e93af111e228c35382dd0a8612f4282919d280a13fc56781531a7a1d2c6a283b108b6104216ec5b7047e12f42db93af112242bc8c58e4685970b1c660959309920144a25860d05f2126c91196c521d61cbc007423f897a08de25093ae83e700f43538231097a134c44890af011e07cc117cd4b231638e20f9c4bd0d4e00dc11784d3112242bc44788f1114616ec2a188ff1202216cac984c900a2315411b81f31aa508de3288037054e19a43358c35187611d439d84b705ba299422d84f9046e1efa0f9c051006e07cc108801d1c8e387485e82712c9e308c2939186811f12f4047422f8d4e1704600400daef600320f9c2c716f1073e02584f309de303400e41c3a9e2220c403905082cf17c40c6845b17224f44a5d820a823b5bd40139239106100f601e8fc680c709c4923921e807b57740e182cb007a5d5c0318db703860b2c01e86291ef223440318231023a3edc3bf875305922e1208ec11d059243f40fa904e823b18a47bc88d1023a3ec42a1875302f216e408c91eb133a2a4c9fc8a3c823b234413882c921fa413c56681f302cd01763148037016a1324028905d209e4dac47c9587289a077402e822f003a42f411f405da0461e6488d403d8386018c165803d00ba04747bc82b1039e38c46a48271094a33647ba41cf8596018c0e1803d00ba00dc11884432186203485784171f22073c7e24417823a3de415885f1082e538c2528bfd1eea300466c859304e22acc0d29632882f430c40690af238600dc241860f0c2e1ec40e78fc2823b04741098f911f8a53ec6dc4213a79e116c2f887f10425017671a806300ba36da0b3c863207d0176861880d1ad642bc40890d50596018c0e1803d00ba3de4158816723163f120b3c03700a213240108f7902ce13dc174811902ea0c441318211003a42f495f823fa07a126a0b3c5f100a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a48de84fd10221204860860f23ed19b638b86688cd71a44352879b1bfe38c4669826b0c22193c45e91f68cd309ac43b903b167d197e01893728cb7102420293bf150d1936b248f3e8c9326bc3a78f6e8c8b01b44d640058bb21c5c44980048c6307fc5f6462982ee1d348de950d101e12b4b2d46258f363de43bf964886570b1c0c685512c2e0ec45e5942d0656197c0f592f28c1b034453445ff8b9e543425693b08b7b2a740fa8c3a80eb49cc03a459b8aa6147a2cac6ad1f4d164e28285cd275514fe24a947514f514de57a801c895747e424143bfa83611f21c3c17f040d01d60328075012b031c04a42ff8b9a0bfa0b3c0011f3101d6032807502ce238c0e7853f1c99059e03a823f1c6a01d601880650cc6059c00f84ab070e3dac2f8876b150a0efc284850b265648d423a861d0c264b848a7807521610e1e33180310a6e127c8fd91ff0096238c38a853f193a3f94a2a855f097a17041d68c01173e303c0ff857b070e26a43628c108a6f000445a8fa10cc6007c00084d70d5a17045ab83ad111e44d469082a7104e34140248f2289af00047d344ab82ce019426b81cf116a1df47b38f4b1eba170428985050a8612ac0bb88a1114a335443d8899091218ec29b44d78002135c0e788b51f3a3e4c356946a89af000425e81cf0b82135c35683ad29f233e40248f1a89af53e47ca4491923e265c2968527135a419c4c7416780ca124426b8f6b19d2337c01385f10ed6059c41383bf2aa23de415384fd2656399c068923501b21874783834d2989135e03284d7092114fe65385f10ed649c449781ed20d25df227bc577205101d605d886f03de01d226bcfcb1f86347468d85f10ed6059c1df95511ef213f499580d11d1a48d406c860f0c3a20fc79544919eaa3ef42208064891f4e9c290865b00e20da472d41cf8062127c8fd953f0c32073c286444184ee215a1a9d4710c565d1c241432f80525372186c08920660c32047c08f2df90196032803d1ed10b66289832e846308c401e80651ea612f470982d911363b0216cc065007a3dac11882d91ea6170470984bd09ee330c79f42d980ca00f47a982311eb616ec2a193b11c2503867a980011e910196118803d06a6164c0328f550882132402897b501c2170409282d921c61a7c26b8843111e225444888230fee42bc44c91630236461ca898a49091e28cc24888591456183c324449189fa11d429f8645148d0b662c98353046200f40328f5508825ed409284c901c2170401a81850aa252bc25b82a70ca23d9c34f84d7286222443078611215e226442c84fd05b2046c8c386450a7d0b666bb811729620b644e5444181c200042208d89023612947a3869f28511106000945d2281038675f85c1097a1124bda8d6909a2224485781192d9a038475342d982d63cfa032c3530b2600f41188065166617dc76182d92f6a5b6c6c68f5902361a7c24842d9800212f47a182d91b124e844478897114620dca1b91951e7e307473242d981661102032c3530b2600f41188eb91e9a16fc2fb80651d72362c08d812502da141448d8a1d1392289c23a808b0cd9019601a97b52f5202cc7a0851313260b640324593807a0d4c11b8f5509ff00047a544f980023c12220c0011e863d1c2dd869f13390d4e01e8e1506a608c4220803d25263b0a24cc69f18010d4e01e8e1506a600f47b5849909ef1dbc22d85f10fde2e449e8818d01a652ec2a7964089331264220823106a600f425e97271b1a00842e08b57216a223c15c91351e121b54895449984620d4c01e8f6b1c2a12640b3c0bb02cd12ae0bb919c80eb01144378075273a404ca6c837303ca40fa24cd4f91eb9110601e8f54885b12c40694353807a08c47aa83531c290f6e388849886a712f479f85c119850bfe2828ace85bf1714b7a421385ce37ec4ae408f8fe610b43f4405dafe6112201ec08f00ba00f40008faa811f023cbda8212844f18b4b2c4213811e084c02e803d046247842e095c705be37246b9951d112e20dc6b981252dea045c7c194b1050a089c4f442df89b2224444b90af106e0b7c113918b27da3be216fd4b11f06462cb7a8ef88427023c02e8231007a12f410982df0d5a4f9c7e98dc92646046c4488897215e20dc8c3830b044e45740a98173291a3e0a16fc5c10bee049451e82cb8232045c6b94213846e023e1a28213007a017404795c701aa0d4c01b91c30992014447c8211003a2624084972b22fd084e01e805d0462084c72285c12886224485782fe842700f4ae3803d00ba023c11884bd0b824eec1d6888f112244d48578213050a089c16f8f3a8427084c7f4918b1ba1084e1098b8b1f05023e1a2805d007a0b2c04782311f0612f41ed86ad1c8a372415797b887b73e0c25e84d5111e224489a90af07b638ec6df82af22290f6e7c194ad05fd0d4e142822712910b2e047805d046200f425e82cb123a1ab49f38e451fa64d046e442cb807a017416586ad1c8a4cf47e942cb807a08c425e808f09aa2244857805d05fe0eb4165944f1e610bfe6a8918b1c890b2e01b80510992047c163849b059626745bc83530cbe09747f981e705fd0d4e163907706a6027491287c0844f5dec9dc8dc8823f00dc306408f807a1704118405d807a08c4113805d011e047cac7884508921a9c26b8897106e00042e4945d1eee4594740411f844e) (ReplayFast.packedGroup 6 0xc43cd8c9d03821e6c0008f470bb25cec38b8c39024201ac626857b149a03a461040058d46070479f874f0d461e6c0008e091e8e176400291050e2e04841e08b83189a0fcc5e241f59eaa03b60fa88e303ea01d411a874f0e9603b4352807900621e6c0738c9d0822063485b81e3044e057213ec5130ac9089e5a287b51a72416a0fac2350e9601e401880750f36039c64e91c303ea127c653953f23f624bc30b85090af21c3c8f686e70e7e12dc263879711860dcc11341f581da01d411a874f0e961a9403c80310f36039c64e81f5082108d607680750d4a00c43cd8c9d209202ec9398abd04fa07fc35282b3046a26ba13ec0e701760114ab580750f3649cc55e8031193a2ab44be41ff800226b438b8e2483df1d94a5483e30e225962076c07500f2039c07681ef0e961d3c7bc818d216e0edc3a5874f1ef2063485b86a500621e6c64e84bb03fe387c66986e31c5d07fe3a781ff1ef108d64ae83ff12f907be71a807501ce03b40f781ff85661a9416b41ef81ce01e401880750f361a9407689af23861dec39e87391ef207bc352899d0afe15ec2418211054608e483d41ef81da01e401880750f36039c64e91c30b6e07bc3bd87370f5507be03a81ef01db01d4352807900621e6c0738c9d01da1d2c3a78f7903eb063485b81e302ba07fc1969089058e2d6a0aec79b0b0e057462b897a83c71d2c3cd85b70f661eec3d0858717d6315c62740ed80ea01e4018879b01ce32748e180ed06aa54fc3078ca70d4a1e6c7bc82b1087e445c131977d03da07ec0fc8587211e0402076c0750d4a01e4018879b01ce3274076831b03ea01d4073807900621e6c64e80ed06361a9413e85e503f6078c2bd84830c1e0c7c717823510710c7e159831e83c71a943cd81e284fb1a94018879b193a30e413e8cd286371a948e1879b1ef210fc18d94150ef61cf419585e503f615ec302432b97be424c85387a6863718c461d40ed80ea01e4018879b01ce327418d80ec83eb3e2c70f8717056607d218dce3504fb1a940c682b304fa1c5c6888d0f058e0cac306427d85661a94018879b193a07d61638b8281db1a947bc843f0b6e470c3cd80ed0ef6153c39c873d0e6e04040fc90a71a2e08442c28369228a427423a8bf881db31345f6853503f2293a03cc0e7006201d43cd807901da1a8c05d81e503ea1d3488089ac83eb01d43cd80bb01da1a8c4d7827d00ea1e6c01880e70176079403c80ed0d46070600089ad0e2e3d1a076c0750f36039c03c80311c163d347a8874d0b9e1a7438b81770242079462680ed0efd04862de94d5187207d454d407981ce01d409081c10e9a1d3c18d8167093e0d543cd80791ef50c6e3a686a500023e6418d8355893e012c1db88e92c8a131c75b431b893e1d3c3a68f7b0bb21c5c24c8c0f03f6197cbbe41c180ea039c05d81c102421a942ec80750f3600c40f28211058e34e493985f5157a0c6c080877907f6187c121427da3f61bf40968778838301d4352879b0efe26bc03a86a50f361dfc09081c10427127c60841c180021e6c3bf86a50bb2018461d84d503fe223c5f69135087e428470b412180ea1a9407380310f3602ec09082130e9a38b415981e504fa0b1c0e04213824202ec03a80e70f3607bc076c211058e34e43bc958d0d9203b20f7c6a5135d07968228721209a40ec9ef41e3a7ae0b1c3938b85189a0acc6694121817604820e0c79b0e4e3fd47d8412180ea1a9431240ed8d9e1b341aa40e780ea1e6c07380c7108a5c243bf80ed0d46193403a80e7018e21143cd97090efe03b40e088450bb21a8c063970900c2413c153879b0efe00c4267888f1c1a1a8c000864881db3d5403a80c72e123de43a792870f361a9421f8bed03de07dc5278c3b20aa14d462640e781ce385482480ed01ce13e403a80ed01ce1a8c0009355226a223c9dd92731e8903b67aa80e7a09203b411f80e681db039c03a8031024203b40f191ed194e54fc8fd87010a12009c6958f3519ae131c73f41e380023c82076c07501ce048479981e3093e03b403a41e380ea039c35281210002164c78d4121a4fa44d444786a5224d03b6159862881cf01d435280310f361a442ff81e3093e079464e80e71bfe38c4669865b0cd22e0c23a806f05ce063436a40e783c600c403a879b193a1a94073806b01da46fc79b40ed80ea1a940f1849f0bfe0794073806f024201ac109818d00621e6c1ca848300d2420c9f495490cda3e2c7dc8513174a305c0768a8c872b01d435281e300621e6c64e866a84271a9410940e783c600c403a879b0bfe127c0f28c9d0d4a1a44322818d0daa1b0c79b8717149a2e0c54d80e701a22ecc9bd855121ee0e5420280170b0e07a403846d58f36327424180692a92181628d86050e2e29346108527185d18163028fb88d8700c43cd8c9d0d4a19ae23a8fc30cb71c5c3088c488c8b1a443528f7905ce1d3c4ff8b83170a14d42998b790af62db20f2c6a50f363c947d887170cd2413432241e38bfe1a4403a86a500621e6c5b382e703c638b423e81e50dee334c60741e596ce0b9c0c68a87006211f432d8a210e96039c85b8b9f1c5e0e54bbe87bc83c71a94018879b1f6a063423e8a8701a24dec2a8964521ee005c38a8b9f01ce288437b81e503c61ea44aa85868bff1a4403a86a50bfe19aa32dca2116ce196c60846298d4a)) (q (ReplayFast.packedGroup 6 0x46d5430fa02e059418785cd1aa626ac6b2427f899209fca72430f82ca5b2c187431f836a524c891430f861e354a18dd12128090c3ea7c8dc685ff501472b42e1802e126a16bd4f91b890b4e32e9682853f23e42648051053d03be3a280ee856f5e4c77c428b85160bc40dd429f8516344a113c619044d0a2e1bc810b093618b4b6283b484ff55d4161902884ef55d40a2c145205108d601a865d240e131c25b92df0aa62fa400c821715c61b9a119c07f10b9089e935885282cb059499e979311f5084ebc9844883ff31f477c416582ca07fc8e58213202e121a109d0171c52084cb328471118a378403f95670d3e391a109c5bb042637841138e1d067657fc45042278182115c17982c106661a6cb0442139c0a03040d2820f1c3a1d4c15b82f3015e02a4258801702a2052c1d48153069a21b4b8e420f81820bcc160911883ff472c0b280011c5248b47d541f985e6492c00c80a882cb07e40ff91cb000203041078001004201f406084bd0b76150c0f48f7705a62314740816526c21b94ab088090cde199447e41ff83f2472c00084cd23623eaa0fcc1f9239600040608f2104de084c74093611b3220340ce90af03fe40ac9998fa08427000406081a503fe083eb308fa083ff349c01c947883f300048e58fa683eb1cec094906f10b107be971956883d30aec1c441e58ace4b04a83412f82da37cc72841218baa1a7c862888f114623c433940ef8e8e12da076c6c10bf60e9a063c0452f960f0c0384079855e0ac4719404984d6184488b40058092001404686c108b6031c0c6876f01a601e407681e8818f49cc06381cf0689031e02480c7025e048403c8b81000a1b043b6845b0d3600047118e210b82150c282972519aa376c0a980ee825f048402480050d821a6c35e81e503de537c73b812f004e034445a80011e8a1704ab041ef800a079435e81210d36073c00085931e85079600286c100921af43b6845b011a07940c680ed01a607a6167967f1946576420941e5800a1af40e792730242001435e80490d3622d47b8800103ca170478e8e5f1f39079600083ad289e3c6a097cca701a5048602480c71c6a3d5493980bb00920014360845b0d7a1db4090818d085a4f4406985f1225a142c2a7820b26a25c12090d2731f7a001422086bc81df0b3cad840c7818e5c22024c049108a49cc82480050d361b042f886bd0ed6554409781211e7e03bc7048f4502ea009c9dd888f226a3a0c604808881df211470a927302ea009c0f28e6b01b23a0c785834d2792203489a8d6b111e03d407785312c8d07967418f6706823c3a090c12f0092001436085f10d7a1dacaa8904924e622d442281210002385c7388b372a5504860978049000a1b042f886bd0ed655448249273116a3a0c2f8884524e64124018869b128a00040908e251c4637f42e082a904d60d345a88add0d160a2c2418ba91756419c31b8bae825f3d5402480050d8217c435e876b2aa23a0c7bc8049000a1b042f886bd0ed6554482480bb008a49cc0f28845006225140978fb91e4e3a1c7178175004e0aa413580d903de0222097c8451c6a17c43b59551209200c4046869b055e03440978e7919ee3e2c78c80d90a9209ac1a69497109607d40ce91e5105207a441241f590e602ec55082e905f20c3c806922a83df204440681e9908235ac8f7412f8be21dacaa880d1055e412493988b50062144c7e18e8d1e560364135834d292e2d3c56d887d0d1612242418ba30c6e419c5d34049a4e64124002869b0d7a22d40978f5519963d7479f82ff1c1e52fc15a80491db104be00286bd199641249398005116a04bc0f48e1d267a3df20f4c69b024208fa0f2c031091d078e0bc8c04825f3de409780050d7a49cc0248e351f6a0abc01380310112204440688411ad611040f14049a45209fc02441e3841e3ee20e0c4c725bd057687284ad071104861578120825f054c9438384824305d440940ed8ed617c404682e129be511c0698b5b244a153c2a695690fda1c34a2940e9855e0acc7c1409786be53241ab83930d96398a04ad1611f060acc70b40798d7a0016824800480eb0abc4668086800b0254002807500f249cc04b8f62812b3d5403cc07901760114ab5800500ea1e6c4cf9273157a29bc04a897d09d62ab203cc00500f249cc43c8075012e1e6c5379273017600c43cd8001012a176478e8845193a0eb40ff40e1800238a49d58f98812b02ec93990cf18d501e600280791a3a012203cc00500ea1e6c53780951c6a3f0c795827704d643b493e82e91022435432e87871e260a7a002d049000a0384824807881cf174c2e38fcc80f3001401880750f3601e435780e901ce211403a80790d5e001405d80ed1c4e3c7c2ec899d075a17948b840ed800201e2074c0bb03ca26b400087171f49039e03a80790d5e1e6c05d92730bb231aa03ccfc7000b039cbfa80e7006201d43cd8079238632740768ce9000a127c653953f23f6185c2848f550d46238c074818d03de161c49781fb065a5df483f823316b503a667488e31e7e1d3c8fd85092a7e185c018879b193a470c109877b0af616045c9873d020207e4849977d04660f2a002c07503ea1a8c076807900621e6c0738c9d238600140c680e90e9642dc0f1815d03821e6c0f48001065a3d1c8448717178a56cc54d8abf025e3992074c0750d46) (q (ReplayFast.packedGroup 6 0x5e040e0951925f6154c17482fb18da20b479b9401054e3c5415182178d2e1b0410b9236828f50fc1088037028e3a0a250c1370942036a09bc65d099212dc2a0959301b61a6c35686151faa3e0479b94ad02f644d444781372a2a3f7a09bc021099a036c17e97812a320ba409b8e9e894312844b644bb82ee3762250c2fd05563164b938ed887330e641bf4499a26a430a247c2fd099a1a6c357803c891312848188dba880b0b3cb3f821524450b0e26497811ffa0b4481482c304450c3626480b5080904de157912b1012402c408884104d2493c186800b001208841de81368803173420044878b061da473f4441ad1a057c69e442d816a48542648405aeaa23e21fac4cd0d7e29cc4ce423185ee4dd20ffc0092979036e0ff80db1b29052e1fa905881b7036c0ff814b00023d2c118818b296200d488e84cd09921014208c6bd00ca1e6c64e8b590bfa11ac08044058462062c28384cd0d7a00d4a58911d0232049476184050bc65a52202c46b2fa628621f6d4b1238643a48b582e106b60d9c911423180023d2c13d84c92b2608c47b482e3806a5c5c32e82d102fe40a490393c317d10a2e35e80650f3632745ac85fd020252cc23542318cc600d488e85071d863c3c7b385db051507ee40b90af25e1036e0ff84ff099a09ec0ff814b05c6036c0fd8f6881b7564c30e80db245107ee0ff814b05c6470c26686632b921af41f682310f361c7c70a8f670bb21c5c08c947b135a30e40fd8a4c87db07fc0a582e32b2613248e184cd04f6152cbc084b704ba0b82171c14b03fe13fc1718f0f1ece0fb47b142e385c6133413d8f6900a21324bc0854b096e097424d85152b264cac94e926b28061dc4360956e85c73d9c70a8cd11e1d062e0c582e283f707ec7614235898e05fc11a414b83fe052c7ae42d3a9de3a6a13fd1cb04fe480416941ff83fe10141954279818209e419e4405a02e07fc8e58d532d8235d2200c5c11b750fbe13789e883ff405c0ff43c186be142c38143b784de0e9a117cc0f045e2882178c34d13e10b4e264805129ca492c95b82f115ea5a740dd42c58ed61acc16941ff829609ec0ff8167047e0b1422483c1099a46c40008f21076e3e9a1e0c44900023eacb718fa6858b13341e091b100020b147d38fa11e420fb613794eb16ad0f06060800100421334b3188b51f563e845c485c1216a0ae415d8f2104f23dda162c0c125fa41ac6644277a9e209ce28992e683ff052c13d8277078209cc1f682c503fd0ede08c90cd226e5b320ffd1cb08023e341db84d1111e44d48958891215e04648c3816903fd0fb613d82c51c950a2e08d828a858b564c264902904fe0b1474e43cb8b8238fa139d4e924025394139819d036a392c79c8efd1fce3a84137815710690f0613b827b07820fbc20083ef23960fb40108405097a172484f90b505720f2c69d8e60880b1f647ef43ef84e653a4a72819d036a0fb41f78809101e44d4805915b111e101434f8cd109a6457c7304405aa3e3a7a1f7d12b26aa055c73043ed9d6a334477d43c1878210041e091cb1702381447d8e4722e64f2a1e0c40504e709cc8e180370a96564c264805105e6539415f941b1f364b7c8bf8c47036a0ee41f683ef07811016a748e0511f6391c2ed811b0d3e0a2ea4396cc84ef101414582771fb10a2e2088fd884ef132402894e5239609fc13b828a8823132402894e5249640a457a95a0880b38f42028fcf08023ccc8c19354880b53a4776811b29d23bb42ed94e5033a2352200c03700a20bcca7291cb042258bc62343fba212506a1f9c01726f50b862a584c7283639fc28a82e1178d0f6e2f2854b098e506c96f8e7f2a92160c28a818d0ef616b49fa81af03b21f1c38543cb85720aec78b43c38e260f6a1dad4ef07690f062c4889f15c6453a1dbc5c10bb63bca1dac0d122550e9e06c815f02cb0d34a37414b82ca36540b2814b074e00041da95411cc90ed64388212874f000499e8e08829705940a543958abe375a1c4c34120aa53544da434180ca1e6c2fb8ecd12f611aca2284012515052e0a5838882b3132402883448297052c26480512b2613340ac81b50aae59d47fe80d52a32049408c825d093614541d385070d7a30741a0855f04f63cfc0bc8395139613f4b6a885913fe39fc14d86fb14220f3452743a7868200d413d95a3044e3cfc42c817909fa0e521a0c55f099a0d021cad0d1100e207c97841598296157c2668b3302b2141c35e80650f3617ec0928ad482b309ecac984c902b205fe01a928f05a219748149207204d05660a584cd01aa157c59985f7024a246c08d9020829708dc2af839502b2052c3968c9e8297133433186bd2b92157c118879b0ba61d341d3877f02fe13240289245034a0ec4ac881490ab6037c3bc814b0d9a4de21d3c79b0bea30ea0acc1590abe0e566eb950a8713550473743858cba0b3c8148f1525f632a21abc5791ed50d5626480511d0619741679029042a2cec316849b09ea14742ae83690d961d8c3a3835d0d2a511c20643459ffa40a416185a925425bc20f1c8f926d61324028902905f22cec2d492f482b33da4264912f067e078c1a2933d02b10d1670897271ebd052e2648051093642f428e85590295078e79f81e30f090d062ea939a846b0b4411a430f92a626720b2c165061e0caa19dc4a510010cb60d281f88657) (ReplayFast.packedGroup 6 0x7c353979d0016499406d400b83c6036c00f86a704be0894159802121864c34408880d226a12a488690c11ad6223c3a5867509b2183c2db95510016464427e80211d3e046406892968017007c06d90c3101a42bc404900b1022210435382b300424c3425e84a700ba0bf4266977b1e6e40e4926918705d2002c0048ffd2f0208840ce92851d2d097e11280db003e1a9c8619135111e5e747ea42358a3a16a412f422580ba391a0f1c05d01b60bf426680d5003e1a9c33186bd0ee5074e011884d230d018644890af111e20ec13882ad004a105a02ec1d30002133402e91e1130e078ca5884cd003e036c353866303a601840008fa71eee09c4516943a83c713340e9805d01b600048f08987003e1a9c15e4121855a3ffa02ec1d301b6000400f8fa71f3209c409086f300b9048606d81d300023e9c1388f99099a007c33182fd0d7a1a9c14280e91e4202d41568987159a04841668f7683a713240f180db003e0bf433184cd006a47840e994b10822086e264854b23860144b73959307da45fc7f982e0842700d4264805120a607be659853f207a5a4a0e9c01f0cc60fe406d84cd05fa1af435380e92ef60a140f191e1046a074c1568877159a11d404581ef00ca0f2c3cd8b8e83df152cbe892c90b11078e26484cd003e198c06d82fd0d7a1a9c0f181ef00ca1e6ca6785f516b20b241fa8a99016a0d020f7c0db003e1a9ca0381ef053e07bc06d82711fa907be0f780db003e1a9c26841efa80e036c13897931df5078e266801f0cc6036c17e86bd0d4e08dc142977b03c617dc65e8b2a83c7007c06d977b046e1a9c14f801f0cc6036c26682fd0d7a1a9c074977b050a08dc0f182ad159a022c52e81ef095208d4bce8dad1ffd07be00f80db055a1a9c26995cf111e225444882e9104643548578ffd062e461c0e58bf083c7036c79b81d3aea63ad20bfd007044900ce01982c904220eb400e415982e6074a076c0012fc23dda00fc00101da007c6d540ed800203b400f8faa81db036c000801f05fa13340768159006a062cb8b8f2107823ddc10d826905521654982828515c250cc345870682b3133406d8001003e0bf47148fa70b2a46c47908e5f18da493c25c88b505d200e46a040ed8002007c7cc80ed04260004b72872d1eed051e05a9330826f00e4a2840ed81da494c266801f094903b626680db0002007c07688b51f423e647908e290b76009464c40ed81b6000400f8f991e4238a493e880d226a42bc4478fa72df640aca2182e90072586428040e784ba12da00fc0e71b9e03b4264959301ce007c17184cd084200d402884c92b26036c17e814b0cba0b44216902902fe04dc9478215240e12242fb8b3b02a618b424d84d909ea16a44478895112e14742ae80b11146435441b83690e761d0417487250d2a1b043f6843b062a35fc85182fe81db039c00f8dcf099201440768147205103b62649593205203b42a7854d25c259fc0ac40ed899a108426490292b26036c17e82c302b20b3c1aa80d501da078c3b681ee82b3123c0ac42c3899a1324ac980db05fa0e14161848f85d2108406d8d531b0a2fcc81c442181b61ab46e543cb81b6123c8f082fd099a5dec14286bd007a1bbc59543898bea02d41c44345a896079c08042b79bbe064c483429fa7da3bb211ad3ed1df5039e11a80e7003e036c17e84cd2b2613241a280330592413c05a829f2962470c2088bb105c2552c1f6429f81ce0d14164904f016a036c11a95c7053e09c415b8fd2875b52bc67e434581b608d4ae380e7046e5dec14fd3ed1df908d6073801f2b26132417180e72b26052c21684c920520b4410a80510cba133400f80db05fa5dec142817f006a481c09b8b3b0bee32f43168ac9093613d428e855d06d21ca439d87470e821c945978aeb1662233c59683cd084241f43758864826f1324ac983850469039e09b80e71c9503a617e977b050a2522073c13701b6571c0738f8d09a62244857918b1fcd039e07380db026e571c17e84cd0992564c00f97810a960ba417c84b718da5b1417091c31e71039e06d81372b8e0bf426686bd00420a7c7c6803d01ce0eb426a9561111e44d488a80e907963ce214fc0db026e571c17e84cd2f020ba46368f39068a0a7c1e5912b101e44d4816888f09a6129c8ce8fd8879705a4465961f09750d16074829fa8023f9a10bc1250232242209bc01f026e036c26684a10cba0bf4ac984c900a212dc0a382172402153c2a692e12cfe496415383452ef60c4486a889509b2199c1e542178992564c06d84cd0942197417e8217059e0e1414f421781b6014432e84c9096e051cbbd8217099e13e470c82a91c0113e606d977b09421346a75979c899f036c5c08051099212841a295ce842f036c028865d099212dc0a3977b2b26133425082fd2f020704a8c92fb0aa60ba42678311054e3c5410b8be8899f435444a979d1c7912863568e46826f197426680db05fa564c2648051096e051cbbd81370a9e1534970967f24b20a9c88a881121aa1284188834585d20d12250c69b0d5e48d4a2a41378cba132425b9593099a036c17e8137059e0e14250829f86aa0354076829f0eda214c34b4355867e0d52250c69b0d5e56643b69454826f036c028865d099212dc0a38137099e128425e958b1e6a31747ef44cf80a2197426484b7028e564c26680db05fa)))) (q (q (ReplayFast.packedGroup 6 0x10860008e5c882f0004743441180023a12200c0011d1d0fe60008d5e87eb000473c43ed8002399a1f5c0011ea10f6e0008fb8879f000476f43cb80023f121e1c0011a210ede0008f8e875b00047c443a7800236821c4c0011e310e160008f8a86ab000470f434180023e1a195c0011e810c6e0008cf6862b00047c84311800236ba187c0011b710bfe0008d6c85c300046c542c380023c9a15ec0011e0d0a7e0008d7c85170004756423f80023c9211ec0011bfd086e0008f2a83e7000466741ef8002382a0f3c0011c61078e0008c8a839f04641db41c1898e152c25b418bae8e1a620b3c26f0c22017cbb8864e82b304641d341478002001475c412fab263212091c505203104861a6854701b20faa04ac0951c1103b66fd8c1881b7140c47a404b91ee532a00fc5050a71002e282834d022e04ba000c00b099a036c002804b0892007c0008f4b0b2a5b8200fc0ed0096002c06d801f006208fc0c59717099a002c002844900023ddc7a58fa71e42165421e82a9024103b6266800b01b600140768001009611247a595c72dc103b6076801f024652c4025823e8247002cb8080ed0016007c0188001296638a2076c04b0002002c26680db000a11247a595c701da21248a3412184d6176c889411f8ed617c42c140e1a4ce0d7c28593da8097002c018849f00960174a9f40619e0a18447a3405d899207bcab9401f803e059c000800b00c2332c00f800b00c23e9c03d8f4b1712133400284492b1a38a402e84b910f254744479135295a0e147bb405d8016018400f807b1e96165426680050a020172030c001003e1334005807b000a14042248f4b1f561a9c0708e2901661af4030971306363a02070c6a708a5032e265838480bb038463f823c803f007c1e7800a803f032c02e811f1fb2007c08f80cb01b601747b495c70b25007e08f80cb0016048c00f805d1c95047e0e7800a81b701ec00540cb8016133405bc07b00090176005807b2f6a017405b84a71c2a3d7476185db276102de005807b093e5ed4091966b00ba012c1e18e151eba3b0c0658f3f016e0ae40a38f0e816f002c03d97b51c2a5724a90405d80ba0bf4331800b0096133426497b501b6019405b84bd1702562c77a82b3110d02de266805d0cc60bf406d80650bbe4ebc44791352142017400597b5016e38f206dc4cd0d7902de005849f2cd6143cbda812300960f0cb5293af111a222c05b82ad056207047218e051c3a56d408f40b7899a0bf4005849f2f6a5a949d7888d1116198c6fa8e4308860ba439a822480bb048c005849f00960f0c2638495003e017415682b3056238140a38e1c80bb002c24f84c70d4e02dc254804b092a143c02e933d1dda176c0908e952d2605a417480272142045c46d9035221a2044406860f21aa35ac44c8481062613f406d80f28243176c9cf405d8016048c00f86a7093e02dc253804b078601746fa8e3d02b238740908557036a5f541d88e0502a205b48ce802b01ae5f32090c00b093e012c26384951bc2056c67e94050a0a036408b88e9114a38146b591a8816f002c24f84c70246007c02584950cc60f0c05b82b305620484b9a81471c31070624f804b0786378c6f3814791d25f5467e41218016048c00f80b7056601749d7888f11460ac4156800b093e012c1e18e1d280a381408fd7d51bc102de0058123003e047c02e80b702a6377c0da9151170d01762e6805c823f4ebc44791351a42002c091801f1c7a37d49d788911132225486a888f102e228c005849f0096131c24a850f0d4e50146f0969305d205b4282811701e60c4418995010ada036e3ae853a80bb176c6f6401f893e012c26384950a2a43bc1e190532aae180438094248017002c19580db00ba16dc005801f0cc631d46388d830b8217346e38dc107b6152c28595f081b7070402ec0db00ba007c1598d2101b6007c353911e80bb0174005832a81d3366c3088d7880bb0174074800b1aa503a601a84c9003e036c17e8663099a1af4032879b16b203a48f0828a81d3133400f866301b60bf4032879b00161a9c200838900c1017602e800b1aa601440a3800b023e5f443288121111e23c4074821b1b090706005966c8243002c00f80db0d4e59b426c411f8016370400585cd01b6510c00f86a7111e228c47881f32f7d03a606d8121003d01766e5800b8016017406d801f0d4e0bf426684a509ae09c407482b3218625b4a00924d102212a425c84bd05d200e48608675015a02c430780d5035a11fc01b877481d3002c02e823e80c30c3c032400b8382078c26480510016036c138805d003e1a9c17e8663099a1af4032879b16b2018401b8c9d01d20d14174811f062a212c86a9135112a430c5c084d2823f0144264834523861e6c21d94d702021cec3bd9517023e1e92074c79b01aa17f43d54061899a007c33180db05fa1af403284c900a209c402e86a7050a03a406a81e705d2436400f80db00ba1a9c5c084d300c238120f3cb4303ce512c57f87af2cf507060f1800b00ba036c00f86a7099a132402882fd2f02152c25b825d09361454ac98271038200dc8e1825f98aa39fa0e0c66305fa1af4bc0828501d2035417d81c105220c945668793235e37ea0f1c00b01b6017400f86a705fa198c26681e30566008481b8cff12da1fe4174910d2f021eec112c6bd00c9078e02e8e3d01b6) (ReplayFast.packedGroup 6 0x107cbc38113071a068a0acc6d1067e1084155817700c6114a02cc15900b2088424a42378dc6035c881422184425fcc2ec42218bbe001425084d90c2a430c01b880d1ad6141440586ef076e035c95740598bbe001402c82210942086c2ec8615004621c43a98179024210b2110c00509a613443c284d7062208fc2468871016a08dc01a905d04d210441a0815320a20364bfc40598bbe001404084ed004e199402c80f50435016601384d7062208fc246808904d20464408880d108242bc6b5805700b105ee013808101ea141a0accbc302f60564919823c82b308842ef8005061a134c26b8311068221c4134803f02b21042186c2210bbe001418685bd0dee0b82186d23303de0d5413481190a0a414440d86ac84430884186823c8443088418684d284430014110830d0b79088601285df061a07bc1548269023214141a686ad103a2b5c4208803229608820bfc269004a42bc801817e82f705ec00284cf047e0a7c4058388899f177c00284cf06220d0401f82d2899f00a42ef82b5000a5ce44068d6b099e14141a696b51b7a12a41fc85e9899644ba267c7730bbd05ee2ef80050cba133c11f82bd053e05ec1578087101a35ac37296b50d31133e32e85df000a0ad42f484cf06220fe4a8c96b50e81133e04086650bbe0ad426780810bbe5ce44068d6b0232141435645e98052177c00285e906225ce428286a68bd3020433285df056a17a4267c4d700c6133a2f4c5df0bd25ce23d8d3850bbd1eae6e686111b0d1ea62ef819b087a249c41e89068f4f219c7c240ed81da380a006c00d1bf1012621e875300911e962ef90f905620af23c3c77f08d65f4c7c2874d0d4a229c5f1427584ea3e6a3c2c4d7055a08fa288c51112fd073e7b38f0f1e7e073c737440b806a102a3bed257076d1a567a592571ec5102e34a840a8eeb13f498147738a0a04641a690d68edb540c81d88588ecb5dec34942418a0a090414041d38a0a03640e941218a0a04823a7c69b0d4a0192266c74f0ea613320c5c943129614bc2948535127e2504aaa89088027004c0c581068c6718cc22147638da20fb23aec6d107e91d1e8e1935b0dcd1d1600282e08e830014254473dae7240bc8bc473785725a8a0e5c4f10e6d06fe0df89b90396294a2b6c5d10a0a05b43ff88031146205c8ad856d01e60f548ae47399786086a39bd40911b2143239ac527121107362e285d11f9d072e08881cd03951cb60cb8869124d1ca645187532fba29aa024c6a100911c861c2826b0711072e4e88aaf039629522a2c50502da174408b93b121ae4dfc3908545101e08648ad902d1ca6075caf9856c824705b40138123214107ee41881fb1065131e2fb891b0b8a17442634123901a048c40747278bc2152c8a6949c8e47144c245453d993a177438b8a3e8917122c440889d0a791c862af87208087130c021865d177a32c438395f68d5f130c35784e68e43141c01484d12672203c8ad880d1ad617440b88081022e14148c793b103a21ab406b854122f5048e6b5915b205a174408b8123231e07442ef80d722f51c7e24e84c1092611ec995856f2f45062e24e9411031611fa1afd26706be1c1442c47158e22288451e84dd123d1c4634d963d09b6137c48d470f938a272426e89068e0f130c658929c8e07483c8f846f785520d3401a865d05a209b414287068de745b4bbd403d8d36426c01e46ef82f21b8a372c2810841059e0128166818f0ff40634049855a0122371c0232649007e2e8801e85c74e3c17146df897e4b4213cc93b04f100f617e803c819f163406740dd8dbe03721b3c36716d51b862ac940c8db7132c87d43fb8a960fea36bc73b0ef11b56a81903b232107a62a185b903d11b0ea7195e88d5f5ebc272440b89821274a08840b08fd09cea788505023216e413941a7895259141fc40f58a0a05dc2ef86af056a0d34408880d2d6a21ac6b586ad1b7a03d408c83f901ae14e425485570ea6069ca3683e48d5f19949e485de8d5b1994bd085de8d4f0d344068d6b1b791a8e15d80888d3f272c26f89c48d33546416141d384e2074a178c11705e11a56260849d1eea00dcb1f94110c2e13bc28e869186f218b460a46738df241c47cd466d8bda5a6a335c5e122f919a6134828a80f3555c2be905c800f350c0038e088003000403c43d780020f5a246c001091919960008a9e84db000413642d580020b5232fc0012af1196e0008cd28c9b0004a0f464980023202322c0012ca518c6000959c8c530004abe46258002318a30ac0011f8d18360008fc28c0b000468745ff800231922fdc001194917960008d188bbf00047bc45db8002321a2ecc0011c6917560008e328ba7000468545cf800233d22e6c0011dc517260008d1a8b8f000465a45c1800232e22dec0011a9116ee0008dea8b2b00046ee4593800238da2c3c0011a4515760008d1c8ab70004686453f800232ea29dc0011f8114e60008db48a0f0004794450380023eea280c0011f9113fe0008ee089f300047a944d980023d5226bc0011e9913560008cde89a7000471644d180023eca267c0011f6113360008fb6898f00047d744bd800238ba25dc0011f7d12e60008edc895300046d844a780023ef2250c0011b6d12560008fb4891f00047e5448980023d3a240c0011d71114e0008e8888930004772444380023a2a216c0011d19)) (q (ReplayFast.packedGroup 6 0x75c25e8831226a4284197850324520b0a1c5c07b000a17f43cd841707ea114c2898117142a27843f3826b00ca13ac2104361816601ec00285fd0ede54d4132c15501a21652123c07b03de0fb40a381570721068e018847d00f600142fe879b077647ec9ed80fb0fc2068c03240fb80da01ec002841f082203ec55d8533156903ee1c58419038a1f0c07d85c70b82261c1e7887506c2091c132862721162c82208c06d00d60c144f0830b0822570a20fc06d00d60c1403d8005083e109423c89df0616104451544798a5a071455b4425930e144c25c441f860a149c29289eb06162934208c68b2c290c16208841f0a4e14944f583051401107e20f852d16de0c1458d441f93be0c144fc44118822107c2998b15060a2da220fcb25060a2dd2208c9e1060a27ea1c6c07b000a17f43b795350f3647ec290803108fa4f6c02280ab113e08940a9838d00e23fe409383a5059e0e441e68411083e14944a0830512b5107e4ac8305127d10464a5830512bd0f364b889790a4a25ca1c8c07b07da12240a388af06550e36838806f067a0d064c589990a66246219ec33d132214b448b433d8a4e1494490433ba86a5d24663432d905e1d0a0f2c5d1022e00ac28281e48017174400540d781ae4dea089d33b101e456c08940db80fa022425f85130b72150c404880f111653dc81686df0b32194c32a91f12f5a15a421280db26d10c7e527879d14990c46180822f29c6163484e810b181e288455983910a6a30042d18c13084a0c4437486cd0e021bf46038e7518221e2447a88df0dda1c6c605862f276d0c46a7185a10b3a42741b894e309de1c4c73f430d8032492a17fd16d1afd0ac68058134846f08dc25b423f837a157c7c285d70f0d08de9a582130b55088633182fd037a157c3bf846b2fa643fc3d342158dba155410985b10b55084e2aa9774841f151c257924083d31ac40d1c65d059e531a0c1d2e10f1a1d7a0bdc68b09c5037636580dc82974d443f640f5800a128202cc49500b2405c02c80f50bb2052c2e6812300424cec40690af048a0eda0a5c05902f617440b88123022e052a0bdc05901ea17320a2c4c92aea0514a72414bad864cea091c07b0941044e2e8900e81eb048c07a820f2cc601ec08985bd0b2a19344b084bc822701ec08985390bfe12a413c96b505720a7a089c1772396129c282938b19ce229423c83f481eb048c08997652cc6199403d80f50b7a12f4bcd835481eb177c03d80f50a7207a425440f580f60cf401085df02f60aecb5a80f50585044e091966302261762091c1232cc60b6c22b80c100f60bcc90d91cb03f20854b26966f259a4e54826833a8247030419686650332598c8e5807b13021acc86785f5094a2a0a089c65f0bbe0cf430a84a7043616e439e405980b21252065c2af1e05016626c80590226068c10980cb030646aa065c0590426032c2e6814b0bb2576c2a081228427044c0d191310b9a17442ec89ab0859068e08981250b9a045c0d18c1d0226173406582212bba044c09285cd022e032c11081a3059a174411b82ad042608fc21042138196049408982cd046e4a2c01a82110d7a28f42fb82b10ce6293410984a51441084e01a80510426007423a8cfd1456149451942b1948e090c3388407149d08fe3b2829e846f1af44ff41a381aa08fc97c81a28443045c2e881250a72008c0b68221046e1ffc401881722b60a048c7915d2916110c06b843b033a060c0df91230bed088611f814b8a8a1752065c4d90226032c0a5901b0bb1052e0a585d10226045c092865d2de60b3c11084cb2052155c2a9823f006a481c286885908fa4becac984a4847f035415b42219ee217dc136828513c5068e06a84c68197068cac681130aba032ca7c84a68347052c0b88081024a045c06a81a3098e17a40c9414b8226052c2dd82e5006a5ea4ad182ff1cae04641408ad7100644e41e7414b996e14fc08988cb2d6a032c25c411389b2052c08985df0b9a174421e85d9044202cc01691ab209e065435e80c725de00f42fb8bde8443177c08b82210a7215b411bd1390a75088621e81730ba20ac43948e4e8297044c11081ef19960884240811303de049408b84d50bbe052c15e834d06be09b414289d68443044c1108ccb0bb108862e685df02e6045c1108125087a174411b8117178609b414284a513b908de168938f0bbe1324ac99029046e155c2fb89c9142e27f4813813f08d61d9c50783cd148108de168819511722fa2110c0d50f51069e1ed845302660e12089c0810336044c24080270ba24334a7c93b1101a12242a38d6b063e0fb2089c5df055e18c4043880f22b6044c2e641a381aa0494483811702320bfa089c5d12de9016624a805902265b942ec4159a4ae12f2089c11300b2001425081590346587c3b141a382b2587c0d1880b0eb9068e0d190c3101a35ac0ac803700a214140bb823683470084319415982b20af427c82b90a0a05dcb5a91bd091220346b582810dc654c41f641598042185410d90c304d2046428281772ed9044e02c81131ee248540f780050b7a08f41349215067e1a4c2ca411380b23dc402c81130e8a05640bb850509aa33a41408d6b114a47c4065848882b30cfc1f6411380b20eec00281bd004e056414f82ab0a0a05dc8de96b510122034407900b1ad640b40d3854701b22d2c8fe856b01e2) (q (ReplayFast.packedGroup 6 0x6c1b4807b000a0dd42368031193a0de41be958d008e132c2a586db096e0a640db810d0715011e03d86c1000a1e5c2fe8101091d006e3cd803108fa01ec03785e3044a332c00293db00da48a41b4837905061dac1be958d0c2618648a7858900e21c941ba860f0036177c23281910362011cadd8aa1041a0a4c03580fd00ea173207ec1ef04b60af203ac43d00ea038615482af047901d65b18b5d0a6627d200dc79b00f601bc2f18225199600149ed806d24520da41bc82830ed60df4ac686130c32453c2c4807102a616dc8fd954d059e091c03a822329ce0ecc00d92e109f6143c0708987075a0e241fa82ab27a90386aa6807b000a173425392c3085901c61be958d0c2618648a7876b06ea0da401890291996028405391df198e420c07e833b052e554c59e87e7081901be3cd806d06fa4f6cac6807b024e0894265854b0a2e121a036d3db2b1a01ec02280e106ee01bc03680710f360894093c76b284103eeb38934280e300c464e807b00da47ec02280e100de14841b2800506a101b602280e100de01ec002806d0bf901be26581b924b901b603693db01c20d9403d879b0ede112c2f1806f087210c40d38071044901d62dd8355097a22bc2ca407186ca48a4345969e80df47ec2f1852100da1dbca9a80e108961e6c73983bb0b6e0d941b9803108fa4f6c03d8005008a089412392290c320a0c3928265024e01c407d838d03ae1092036c0e106ca0dcc018847d23f64f6c03d80050bbe068c03a85e30a4208e411292290c320a0c392806d087604f40e2868b085e2a840358305028e01bc195413d8ed60ddcac693db0c2618648a7858906ca1c943f58183086e4d6c55080b3032101b61b293db00ea178c0d1807b008a08e411286190e4a0ddcac68613229e0dcc91482830ed647ec845806d027a10a421387d301621d2497089512de104f62f1813d04ea11ba036c1a300ea178c11c836527b601ec11286190e4a0dcc914828323f61f9c237806d04eb1c84195423980ea178c0d185df27b60d9403d842b087210c40d38225038b1f6c1ac8314834f01943b58619154501d60d185df00f6001416a85fd037201d20d1c03108fa4f6c03d8005008a1e6c23582d50d82327453785fd17a22fac0d3827481c300c423e93db00f6001402281a301c21e6c23582d50d8232745378bd117d608e40e285fd04eb514403585331431071603d80050f3611ac16a81c517d508e603d80050f3611ac16a8beb17a2069c0e2c52f17bd069e03d80050f3611ac2fe85a70996152c2bc873b0df61a0c3bd40e18346177c01891fb27b6563403d800504ea069c0e28521037615443708239058648a43b586130c3203842c4813b062a0c8c34284b7013e031c4b14323aaa62d543ee925a862b1a2c3f38b54858701ec00281c5044908e603d8a950ed608920e2c1b50a96178c2c292dd0321069e13a803123f64f6c02281a70996152c2f19403096e160c1c586030ed2041c8818620834f069c8fd83b6834f47ec2908275034600c423e93db00f600140d381c50b9a01be2ef852100f6001421e83eb091204cc28983ed28ba07bc322811700de271c2bf8a3707b20f544fd8a0904720382037c06b00de59e4b4389991282422c31f8994838b177c018847d00f60d8421e84890b8a144c55c81c5132601ac51741a780f600142e685df23f64f6cac6807b000a0c5420092290ed6184c30c947100da04f43ee8f6d0fca11943e9839b229e069c1618513094d0b0e61682c30646129a161c63b0c7a2c920d3c619034e1b8493592e8827b177c253851317ae2f5409e907115ee18f4306413d97b61fac9128bb9071a0f24a428b9480db4f6c30c876b245200c423e807b0d161f9c3f0970d2f5204f4550806d00d611bc1c6851309120f6c13582c2871b2f6450a8533179904f62ef803108fa01ec0028045071a01ac055889f290a2d5414b813c871b0e3405083cc871b01ec002950f071a12da200c07b04490e3632485730f6d0c5603d8005071a0c541cfc5c5094d0e367b68465073e1c2a18acbcf17a614942938be129a6285a13ac1a30bbe47ec03d800508d60b54224831504ea01d429085fd09761714320407580f63dac1e5800508920114a288a752a4a02cc17485010b261a840b7807484eb01ec7b58031079647ec64e86c1000a068c16a846b04ea549428086a117a22fac292852f17ae31145ef42758b0e01ec36091fb27b656340028521037617f403286e10aa24d5c2c141a380f600140d1838d07221b0413a81b52a9a019213ac1a3071a39cc03d80050722164c224819d0802055c13a85b72db109d69ed807b000a068c0dd854b099612dc301838d0722161c018958d0b0616143bb8407258e102413a43918ede54d4ae581ba871b01ec3cd8a6f071a1c5c306438da3f600c423e879b193a01ec3608c2106c201ec3cd86c10bba30e46228c2f0a4e1b1a0d1c03123f601140d184cb0a9629d425b838b020e0a6400e426584ca03442dd438b8996152c9a485b50bc6084c3c941a3806211f49ed91fb2b1a011403d852103460e2c385806b015612c48db85831ff21dbc3bb9095118e0404112438b8e1a327437a876f0b065cac8dc914e834747ec290838d03460d8603d80050b99068e8fd803108fa01ec00285fd0ede54d40598247034601ac03685b706c2075e1c5811722ee) (ReplayFast.packedGroup 6 0x9f633e81c684eb12749f597c7098a2e74b59871f044f19740e341dd898a077481441cb89de072a0eec49d27d65f1c2628015096a13d40e3942f03971474ba38690838f564c309903d0d2218b436c8ffd06e6214c0dd415b82b622ba064c12d22a9005600a913b14c6371a021c65d0e0e1ac4a05956f093a1d9c0214015898a40a489d84c50186125c2c68015034a08ac9c4801104ea071c63a84b50ab25eac0648483044e09ec13e8c68838f55b46e0913b03ba0cfc6cf40c9896a55b40e54015802a030c24b913b019209d46e08d9f1ba6071c22388a5113236146e58dab0eea48a20eec6b50d36374c2dc8751038e22a44568d951b9610fc3e24015819231d46cf84c50b1a44ec47282750186125c921808d0bde0b7406482970532153c2a692e10906004400a80ab0cb207748a74299898a19fc2c141dd833a1b2c3b883b90b16160cab481dd03b215041538299134e1be4385429991ae170c6b342978a16142403a927b24b5032606480c3092e36542c680c3098a0b7489d82db08ae1ad419b8dd316b2372c6d5904d0a261c5c5ec8c2f0f5a30ca064c0c90527131481440c9896a12c42c680c322760324a8282dd2f56372c13ecdd31b561aac13e40c98962163489d8b590186125c16e8dcb0186125c89d80c90b86374a064c2fd1ba636ac38b85130526494c14280c9160d0a4e26d8c25217641344cf94d50192407a13ac13d1aa5096e26294a4849317b406180d30c1106e60dc9596848f16dc4d5423993fa27ec2948a00844713140da8d1f2e320a6c057420d8172523a08ec793037204720f7c4c516b1075e54e8bed29722e120e2d4b7205e54420d3c74100f612a20d1c019228a119c144824907ee4f920c1c82b093a0174006936280bb1274028803700ba3dd20a5c53d1ed5034e0c685ef0d76231c069930708b6153c0c1814b040d063e25f8f4a8307063485d820b208a52ec9e841418cd2120209ed6f9027a01640c7808d03064a442bb81470b025cbc0a083bb0782332c168828504da129456c8ac507be2c420c7c2d1027a01640c192910b024e0a0c1c13d00b200d4002847d094a1324ac982e2828f1324ac99714828300d40a082e514ce54b405c8058828300d4bcf85de827b00d4bcf4123a6a21e6408ec437015d04360de812481fb2c143d08b0281e71bf436b40f1897e1c8a06bc51b0a421b3c1b48724818f5354a8192ac80ef04944fb406b80d6000402a812502d6046c1dd843d13863accbbd89ba80d7000402a812507760af40b5835f1381011eb949580800301dc0b4810d00ee03cc02c804701fa01ac002850b0a1213f400085df022e009c063880d1ad6035c07840c78002177c85085e5018d043602c804700021ec2079c06b000a0164285850901fa011c03d80010bbe1354063d5710aa20ec487b918119da029ca87404780d601ec02c80770102001427e81bd04ca563402384d507da036408b802701e2205480587432d5e1222023c06b037a01dc040826501e601ac06390c700f601dc07e8117000a00c40de808104ca13f4022925300ba011ca38810d14b22714b439010821b009c2298f372a0e49fc19740c780d601dc0028059037a020413280010bbe11d406340fd80d6001407e847500ee01ac0a980010bbe01640c380fd093e0434063d67f004e045cac6800509fa01ec30a90a1101a203c6b5915b2a0e508c2fd80c6821b563403d80590102001426a96af048d03f602c806b0002177c0c3815300ee03ccb3f806b000a1c0403b81530002177c02c81870afa03cc2c0807b008a06f4018925300ba011c07e84cb29c62fe4b439013014248f416782a10d8248941f487ec81fb13dc00240f380f6001427e861509b20acc043880d1ad60c9c216407780d600042ef80591ce61762035c123005b0b84079830f005a14e403585bd056601dc043880f22b643d2079c1bd00ee049408b80010bbe01643b782e1005a14e403585bd056606f406a8907010e061c404880d07f2402c6b580270c52541c2a585e3215901de03581690b7901ae02c80012b1e177a016c0590002177c3bb8123005a54d41fc80f32962063c50f858b0b1254bc03585b709520554142826d033e4a2404e807681e7016400085df0eee00b4a9a83f902460b842de95250952067c0798c95053d03ce0008f710bbd00b600085df00b259fc0de802d074e03cc26584a908ea045c09286c281e701642ff862500eb1c04678402d8e0217fc3128059099233c2000c4a1005a001403d805904365694ae880750e7200042ec816f0aba04742ee80c7ad5e0892059d593063501d603d84d8805b01640de84a1000a01ec03a91ab005a02cc2c08093018e4b741dd8219000a52840de8963008a03cc1478aa081e70504149801c80eb01ec03a80f303de043456b880f045103ce10c807b077603f41739525000a01d427e816b069a00ac08b80f315ae35ac407883301120b7c25e40fd8776086400294a100f601d409e80fc821b001427e810c827b00a40b784fd011220346b5810d822e358a07ec075077606f40f7834d05e210f41ce8b4c80ef29442b98aa480eb0eec56882a903dd01c64f9936d13e901be331874e80db0abc2e2811c80d7152cab14005800a0162023c03126e61bd458080768037006c4fd8b750a662da200dc01b13f214b45b7401b8a4e1494500400580da))))) (q (q (q (ReplayFast.packedGroup 6 0x131415a8029043200ac21e80891022203c86a915b008631c463a8dc71b962fccba583171ba61a6c32e80151aea02d46e085ed246a01d409340b582de16fc0e291650e963a446b2404380f200546ba82b5005610f410c8285077631c463a8bf3008611ac561813302061a0405a8dd31aea371c26285cb096e044426d84e102aa15442fc411182da137c0b340b582061a04005800f1aea0444b8c97d1016a0b3c396416d92ea52e44954167950652e45e4411182061a04005800f2fa25c6426f8d75016a0b3c0cb8a78820700ac0908103001e35d40b38133022104860908dd282cf0b3cb5d413382a604cc0b68dc082675f44343866a8223040c00784c302222e7415381670a965f4406382370d0a1a1c099957f03ae45f43ad94b917be2f9c3d989671b99059e0058103001e35d405a82cf14fe5c6c0cb41118206003c6ba802b001617846e081111a9e35543558717088a05b40b3813282db003c0b68d7482672faca5c8a9a8223040c2f08dc1001e35d4153802b02e252dc408880f21aa456c6e9844503aa394c0ce811102420c4c17481331ffa0c440b3d055233504ce26e8caf233504863558dca8207374c01580151aea11146e38dcb098a17143558b590206466c5ef4103a0aa11ac85583ff168a3fdc2ee897b09ba0c0490e822e816b06f4167846a80f3002c6a9402b85c200ac00a8d74805b01440558d130b523fbc2028af517d100ae170802b037e363c32e84c50b8a00b46c6950f031d00b60058d43178635dc014802b1b1e05c4282870280570b84262865d258a5c646c68d59178607946bb400ba02e365400582fd017202d4015400ba2da361409e8dcf005a002c8f080791aea4e5c000402d8432002c8f08035209e35d4a598091000235941e084c501d204946cf8d750002127417e8219050a0d3421e893704d65bbc08b8da7141a281c09984db0652370c1fd92ac805700b46ba400b9b82002c827905d00b200ac09e8219059a3e0c1af8195069a088c6e28059098a0b2c092840b05ba47a46d4400bae16367c015800b1ae903a63508dca805700acb848d9e8057370409e8dcf0ea621c40bc802b02423592033c26f04e23a9a02fc26f04e23c12017c5470481003e017800f14c500be017800f24e6132c02c854b21a612dc39f879306ea441c0088051213a5a9a017c32500b1003e017800f011a17ac304402f8b92003e00781ad0bd65844265802f00be01642a59149035e598c07492c505ce019c0b394c90206528422a410382060e5c76341678312003c01784cb035a01648a4966301d24b1403382e70bbe152c0d785eb227e059c76291a5002e586414d84b682cf01640b383d0831300bc26581ad00b2152c0d785eb227e584423087cd1d8e24bc97e416787ae2d540f687c70b021152074c1ad005e016402f800f031a1dbc22d93d129a2381caaa8413081e0a3c7fe40678f4a380a02fc02f035a17ac9a48058805f06b42f584cb2dfe030c97e955f005e1e3c21b859b0b5d00be06185eb035a4bf4b0893a308a2081c26594190222557c99880390032004400b861b22765bfc007879b24e6095c0338381074a0e5c0cc93910b5a16bc017855519de18249c3805f08ea09f40749639208103a6161904080bf421c34d8153037a03a402f8f3702ce37247b2924f1c89059e79b816700520ae4044880d1ad608ec6e541679c22091c6a7405f8312059c0068d530046017c3ff88171bc20a0471e4167839e059c78794fb1e41059e137861102ce2ca42948b1e839f36546c28bf3055a18445bf828f05790626152894681d306f40c4882d04fa03a47c182a5134a0a8c15e863715fa0f5456f40e9839e370416182bd01d21d4c15142c397e636520e7c9472ef6073a15ecafb1672105457642a5a7720a7c6c942a395e62b941de8b02853f5dec3fa427d9ece372c123cf37004a5dec02f87ff102e08ee7ea82811d3d0666061933100224bf489d96ff001e555428f80690905003e0d685eb2c22132c00782472dfe030c9d192fd2e66506422882070b3606bc06193310032004400b955f25fa186c12b806722da0e5c11d828f058e347c0cc4247801e091c0d685eb2c22132c01b8059227e470c3c5825f18aa0fea12fc4ef020e42741b8804d18f5091e00781ad0bd649cc01b9611099601642a591c32d4e145412f400f835a17ac9a4800f2662030c02c402f8bd606b49a48c8900b1003e2f581ad099616b42d782470032154c2aa90bf26924e44b08800f005e0a92007c04d0032004404d827d054648341a191d3001d09f616380590c121f440cc8206848f004405a93d883bb1e6c53786c1159905ae0b581751bed056e0928a7c816f0c3c00080b7089103f607e87bb0f5e2d220aac0010cc64e5c0ad80011aca04f40aa942b1b82091c6a9415582aa371c0ee800082b700046b281bd098a4e5c13e8da9053e17b42f38dc102b6371214fcd931b923744222871712de41544c24299898a12d457c82130b6909f602888f927d6561c08585a482ab000413e80b902aa05b40b58d61292a356a13ec0d102aa34f20eec0151aea35940cfc19f0659063e6c7818f1ab20b646c441bf898a00546ba813d00a21274be397432b264fac0ee8275011a1ad4358827d0e3e50bc28585092656051c83a851d2a1e16a42bb857506d242ac058835d037e581c220968d1a89) (ReplayFast.packedGroup 6 0xa12033c067216501f6007807d044608340ca407d801e01f40c9410789b6041c65685231321041e29285291319004e00f80b920ba003c00f80b900265c2c0ca41038a462782076c0b9209e555c42c84db22521db41ab891f12260c2c48440e993d614bc4f140e3aef6242200fc00f01d2007c08c80e281d320ac092401f803e003c00982b6803f003c00981931bbe007c05f8003023238f400780bf024a000c06280e91392174472b8de503a637c2009c00f036a0d1c2ab8087002601e605c8222803f01e400f80e39056000a00fc01f01c6003c77640e3803e003c72a8e5700424a04140401f8102003c071801f032620ac00181710ba2003c02a811b024a1c3a074c4dd1389007e07193ad00064cec4068899010e143c00f4079801e02040438557068e06d4009c01300f1038e007808101c64eb4001811b01d2066c092807d01da01242ab81b5278e56ba076c087036a132c38a85b726e2084c07684df093a274c08381c913662862076c9cf144207247528a1281d3021c1a3801325fd038e415800f1caa02040c9811701c604944e280e9022e241c4e2869f0006127407692951f2903b6001806304e20c2418189bb138652244df40e98006127494a8f4281c701ec0629298810f155c59a81b509964c6c2da82990bce10cc20e407f8232000a03ec00f1a3e432c444407984964bfa029d2fd0a3d01260298059099606d4024405380a6031403d84cb0aae06d4885834705e602c47fe8011094a0efa029c1b509964762024c0c523b1009e27680ec802b54d40c394a926b6038c9668782801706941c340038016354c00a8003009237040aa8102802b00540018dbf0092005416b40038006002c03e81111aa5000e00a8dcf09421314029804900060054005807f2ada1544a878d750ca201e40138169010e436c46d874b0c1e54d454a8589232211ec17385ed03de42a426d8b610f55021e00180e91b2901fe03c96a310222024860808702ba359403f813282bb15246b2413389422cd432880d92016131402991e5010e0674b138d750bde030c8a184aa80ff0364b51880910f6402c25084c500a601240018015001615042a6854f23ca067404396271aea17bc06188e52e8a08ac09180ab011a2aa401c80d3144a0b9c6308a6480a7128403e807f0ca212b40248053090a0574a7180790abe040c27e82b30caa194c6e38c7318de131459a8513004e05b4a87856f0aee15d4404880d101e03446b28a8b151e402c6b580d9299a459c2e184731aad01fe0ae805300f2040c27e8015010e12fc6e78dcb0566144c350816d10222024860957b0cea3594099956d00fd05b603c815d2d4608a4ab68d74810f01246e340539b5612840298d75093a096c0ae40538092371c08180790982057402480150a12127404393eb02d2067c28e806d1aca3e0c0c38052810f0574260849d09261424285810300f213f402482b327d65acc8c0950f010d059e2bb8b3482bb002c6a98dc10206012400a8dcf02ab23746e3413582d22722043c0d11aca021c4068d6b064d04ce404880d10f62264bc141218d4a56aa024c07900fa0124088c2b30207000c6ca404980063654024800f1aea000403e8117004e42840b4880d101e35ac44c915b2846374c0818d6501b25e448c784fd1b821dbc9564103801e35d400085e7263619b4287801f1b810126024800f1aea01f40008003002a16dc2f085e71b820884090815d047d0126081800f1aea3704a5b881110d64304b39807d1b96367c3508049177610f43a983e72c1e361413183490c1e4632081c00f1aea01f40008103255a37543a58153010e372c40897d10d42430433b4103801e35d400084c318e20fea05ec1250e2101f600a8dce800700540018dce80530314262901500320bcc0578b352d2e56f2001c0bd00b203148e480bd1b82000c03e810300f231cc6378dab16120ae401480da8207002c0bb8d5280fb01e40bb80030a8602f402c84c5018a01f417991c5057e24ec3288c751b560cc413c94f70d6e35d4450884f1ba5000e0018dc6817b0bcc08881030006005405e8d7500020314ba0936b002201346d58dd31b96371c2e585210a261c5c64e8c252ca22ffa05ec0c126d61284ba08011009a17bc08880031b56374c6e58dc7193a148405e4111aa521282081c4a10006371c06284c52a52000c24b82dd0206413482a90f2820736ac6e9887f1b9502d634e856480ff17146ba4003801e01e46ba8001018a01fc95c8dc102ee130c1799015015e00640ce81b51aca13a400192410bce374a001c547114222ac805913d026a50e41d48003269e0a7203fc079001e35d400084c3018a0bcc05781b501a235940ce901500221adc00a800b25be04740218dc10a8e01fc2db96510b3e11f423f917f09fa47cc2b38c4711420ea4158407f8016003c6ba800109861adc06292df023a010c6e0807905e602bc0da80d1202a004400a807f1ba61d342eb8a970ef2425c902407f85e602bc0da800f0325010e06284c305e602bc0da90150022472404681b9001e17841fd87271baa4ab424181910d9e2d1c16082a0805701fc10740159786361425080430432002c00a8d75016a00ac6a98dcb1b3e2fcc01482ab03d2374ca60974a816b324c2504015802a128204bd7f7012d010e25084c5008603141869014808701e400a8d7502de)) (q (ReplayFast.packedGroup 6 0x12403d80031bc237d49058e2881bf405c72640c18ff602f2015d0171c8602f406284c5037200ac2a586b722ae405c021402ba02e02f400f80bd0d6e405c06f96651c8603047148e4d097e11c480b80491bc237d40158e3c8183023406284c506ce0124028832126d6561c689809f2ab603047f740dfa02e390c80b8df5017a1adc26290171c8e5aa407b8b5909b601ec001826f0c22037c3318e4d0b962ca483690972076233a07bc0bd0d6e031426285f909c9037e06284c506ce012403d831d050e027c05740c1a6f2181c59d8b34817b405c2ec40a9809210b204fc369254d015ebbb87988093012480b80bd0bb1012602481a5018207e403d8003004201240d280c12f6e003c80b80bd026a177c02b86b901be199417988c5015202bcaac801709620a9c0a8808907522044407886b205a027c26683e5069a086a06fd1bb0093037c80b80bd026a177c03d800305e6012426480511ffa0514a879693033a176407b81170ca2129c087864521ce487c27f880f22b6245209acd3b01bd045eb188614813f140426896810a05012605e85cd00f6000c02484a7202e027c8f185d881ef015c05e848e81bf02f402c40478042011a04fc0bd076d015e05e8059058a4b6405e807b013e045c02b855100920bf413d80030bb2129c8f1816901660edc09a8459030e1dbc13081392b5a3ff419083190f0648941d782f501ee037c1cc8cbe827313f40ce81fb232504d608785b70bbe01ec00190170bb2129c781864523c6203c8ad81d1033a53941db410f8bbe0a9c82380f98bb20aec30a409f82da02f42e6409d8a161b4a02bc16d017a173405e804902da405c02b84a70b8a01ec001811b0bb2049409a4057817a05c480b855102da01240a981870bbe03e4087813b013a027c90e931102e601ec00185bb004213fc15d86a3102220344208d6b188e0a2c1a6805705a5027e05e804902da154480b817102a6061c2ef80f9021e06740aa8099013e04e403d8003093605cc2dd802102f213fc35184b7101a5b141e790af04b246241378037051505e62a882fd04f605e20b9c0bd00920e7c0b941798ed6051c54a4173817a01ec001811b021e04ec0ce81870bbe05b40928153202e07445078831106644d440b90af0bb23c0c7fd83c503fd055603d8125000614842e684a7023617148c98a2f1062144c89a83550e32454c30a410f81f202f403d816d024a15440248003021e054400b90bd02aa1734253811b0b8a28bc28983b682ab13247fe849b05ea5b1a087d22529ca01ec00185210b9a129c08d85c513a2290c2cb8a2e81f302f40c385df00f605b409285510092000c17e80f906d201340d880df021e055491294e50b9a129c28d811b0b8a1b3c28c89d1148628ec1ad81a10e12282c1798339140a09341a582ea82e305b402480bd00f6049403d80030b9a129c08d85c5123505b605e80c1034a118c02c81810be2081a0aac1b12b7500a6328802882673b547798d291dd502f66558017003205b4655801902f2062409980c5017a54a40a9905d092e0124649807b000605540c7817302e2478c4598f2e82e702f4a9480c502f2054c82e8e3d02f205cc0628cab003205e40a9905d2aee38720c7c18f1c4205ccabb8e16831f05c47cc4155831e389c0b88f9682671314062815505fa09ec09980bd0d6e5a2cb25418f80063f8c8f18e4a83131314062836702aa02f4a9482fd04f61adc27485f302f2054c82e81891956006464995772969062622c8c79089d05e60bc8cab002e006403d8003023605b605e86b7018a131427485f305fa09eca94815506ce405c17980292aee12d4662844f02da0cca0bcccab003203142628367017a1adc27485f305fa09ec0aa8c9300f605e4b3385b305e60a740578333027610ec22787df08be26f44e6866f1a6d05e66558017018a131405e86b709d217cca94901700520b0425a816d852a5652078c51301e228cc31d8a30829f05b40a789e70c8629120b7ce251f3a5ad47ca416d949227a431c8a46829f18d431e89e4819b37b46f782731bd102f626280c50266012406680bd0f2e324c80b82f3202a02bc0088019034a55dc2fc877f193a2e1c0cd8a88819b03148e480491fca02f403d80031fb609cc7d640bd8092031403d80032ada033405e8fe52392393478091e31f5902f60a7804900f602f20aecfdf1c8e3bec8f18fa6817b55b405e85c30bba3bd205ec0032ada046405e40f1807e03c20aac04d036202aa0a7c2fd04f6131406291d902da053c0aa815d02760bcc623416b82d629344f4863f149105ae0b589e70c7627aa0b5c63d0c8e292a0aec4c52a1e324c251952f232234ec8d04155834a05e20a7c16d034a06c40ce813300921e5c64984c5018a0d9c03d816f054e05e4a8780cd0aa213a4b6285b71956005c008805102d6120c64e86032e1e0a5496386c9029e15e41bf815307362d140aa8efb0d3a3bf20aac00302aa253490f875902360574712416b80f6000c7268d3b1f0a05ac7808155222905e602480c5098a17e4274416f80f61314062836705e655620b6c1a500921314062836700f6295c274847508ee17e42be950f1956005c00c80a3266a05b414a92312ab105b606284c50092069427485f907e632aa0aec03f1c8e390c2898717097e122a0aacd9d000504ce06284c505ee06cc05741118c3a) (q (ReplayFast.packedGroup 6 0xa5414880af03b201e2025d397093a1314274808d248649ec013804b0d96198403e8b34809700a49cb849d098a13a4046924324f6009c005801705ce417403380ef2a7a0a1435d879b024604a40928097265206540818b35027e01fc0254103805204941428003052a01e608c804b809627b44ec83c913ad019e00796af00f20652005d397093a009c07780172a7a000c033800a81df427497e94e28017002c04f404b93de278c4f089d90b22012c399409f805254f400b8285042e000a005c029004e131427486bb001e092422d800b013e0a5407791551669027e01484c509d21aec22d8249001e06f4013953d002e0a143cd8003013e082c204812d02461fb46018381023227644ed841513d9027e01484c509d21aec22d800b0492003c013953d002e0a14a5d8e070206102404f813a82070b341dd879b081e1f240a1810302c2296a081c1030a524bdc593414382c2297a081cae90a522bc2013c0292a7a005c14284c509d20234001885909060044ac380ab20020be401382e705222cd42d48067020643240a183a52081050e014828500060464098410380520a140018119024a04c2013c029098a120c00880ab2b0e2164a9e801709d21aec0818143001e4bf4092845500260e4401341438052040c2628483002202ac42c939709d21274921927b2a7a005c35d808d05ba00a40ce828500061c2c820812503b25decb1181a502a235fc0ab814282a3162cad48584828700a41ca8d2915223d1a081c0290906004480082f9098a02acac38859272e13a424e924324f654f400b86bb0f36023400186f921761f3c3ea81510286009c1dd840d0536040c0778b3507021c74373914f0aa604640aa416d8a6214ac58a415580520a140aa815713be275c4f289ed043e158433886c482af00a400196230b7235fa0aaca0b1472278c50b8a4114860874338872b2be5040e014828500064324aad92bb0232040c51c8a3b13c618e4089410382aa040c4ef4155805201242e29622804f00a40134151874a10d20a1c0030232242a04fd30f0285005e01b801721d6027a0a1d5c10fda10e4057409f8052005c8c88037272e131427486bb093a490c046918524f61be4382922f072601f425b8661013a1e043f68013024501f6278914f0a1900664f1852913c1005e01484c5002e02bc0a180192a7a4e5c24e80372322013c14495e707362304397909d20ce218c27486bb248602348b6927b00fa082c0a2809f01ba1d1c3cc90430fd901f601484c509d202348c88017015e54f401b804f0512579c1cd906710c61aec0a490f10cc20274094807d1cc50526077935e802f00a4a9e872f10c6013cbc4814326ee005c01b91910512579c051828f052245b48258b35167a13c49cb84c509d21274921927b011a05240a280c90a16468a0a2d643003d050e014953d009e1cbc4319789232200dc26280ab20020844121801d052213cc59a814301c9013e0278251200104ee0968e62827304644f089eb0a52278a03dc36f00f504de0148fa505663d1a09ace391be238fc71285d1023609da098c9df0206278a08bc49d285e48749f541138052000cbbd800d2c4601248f18f46821f09545f240fb8b8a09da073c7952ee5037e490891b0a522462062c029000600340b48048817b00a414280032c465dec6bf8119029e09cc7a340a98d42252203dc02906c60a24aeb4067aef6595a024c02900cd00aea4080ca805300a4649802900b2549401540438f3e0c7a015c02900b209fc015821b0c1a129c03d800304de070c1db403989924fac659936b11f216a4073402ba43600a602480390052003c2534029805200e42e640298072010c06283b705e600e401580290436037c3064029805201ec001802102ae020c40690af1012402c305800904220afc0984043807202a401c80430b99012605e8039009203ec1db4049807200a4015804900f6000c01f8a2510fa157489a82790e6e086a07dd1cb017903de02884c92e56241205ec039018a02f42e640df805201ec6928002818b012401c842c808701ec00180290042055c9554039898a031480a803900f6000c0148049076900ae01587fb0056472c024844300f6000c014802109fe055c06c804309fa4a048b440438056016427f80430a06070406f854b0052020402485e301f5037e03d80030a76049427f811b0a021ae408b8717149a1b5482683ef0a0d010e02480bd088500ae30a80df0056003c7f1402b818a037c015807b000600a401080f7101a42bc77e8157048a3e7c02181130c16067409b40f7805601ec00180290042529c77e4043818a131406f802901023f648cf8fe32572152c0dc91570085037e014807b000618547d594f10a26478c7f388811dfa227407b8fed02323a62060c0372d4d02f64708028805701247504029a02e00a47258c93017900a6015800f202e390c05e802b01ee037c014807b018a003c2628367092e405c060879705fa09ec64d90c908ba043c2f78049000638a46f082331c7900a601480bc821f131424b8e4305ba170c4d18e290a262f4c61387a329aa268207bc5f31911030606284c5046100ae060802b202e007c05e40c18182405c721402b818200ac80b80bd018a4ae472140c180560bcc05e858d018a1314024807b2e8202bc0268c8d03760cd419982bf20c500ae060802b202e) (ReplayFast.packedGroup 6 0x3ff432885a9166900ae0148ebf1da637c48b788cb2475005e0148ec2801700a400580c3017254f4092801709fa464423d942f050a1374015807900f6035c098816d010f149c58e407b80264ab46ea80c724c21dbc5fa4079a87a03a2015c029002e13f48c8953d00065decb1a80292a7a000c00b84fd2322002c061804901720034bbd942f1e8e3cdc0898505007e2b4c45982d3255a3d943bb8730802f00a400580c32a7a049405c8003002e00ac2f0807900f6464423d828509be01fc08c977b001a01245138a29145617743218f6b1e8e3cdca0188b3009501fe08c89de80f700a403c801700561784262854b2212002c061953d024a000c03f807b050a5abc1b883632e66300c09c407b8a1614242f084c5042a152c884800b2a7a00dc03d825f2652021c9a48099036e0394b15407f8a964424131807f2f865aba03fc02900065dec67496ae80f3005c01585e1098a152c88497d1093a32cca1786d9013900ae01480170016030ca9e81250172000c262802b2b261274b1f8cb3285e045c02e96b3282e0dd41bc872f00ae5b1459a950f00f215bc04f807f023200344ee409f8052588ca3b407f800601fc08d85c5139203144f1407f80920344530402b802e002c061953d024a02e4001807f013e3e8476b8029013e1a542e2815d023600848cc82710e2a1ffc01586ab102e3eb47bb97910cda3a0204fc0290d2a008492b8ef5048a1ffc89a9427019611347f1407f8052000c003811900fe37bc92b8de880ff018471280fb1c7d01868cc87fd10f638a4020d4f11c85005e014800b018654f405c8003003e01fc00b80070232033409a9139039a200c44e9398802f002c061801702d205dc7764017aa7a000c010800b0172007c03f80c30082073400b8061119609c40b792571de10106a9e8003001602e400f807f0186049402080371eea46441a984dd29c6027c08d8a3b0e2a28e431a815c813f008400b8061119609c408c816f0cae3bc2020d53d0006008400580b9003e01fc06180410092018203fc4c5093a58fc0e5942e808300a4a9e800302360a1400580b9003e030c09287110082137438a8a3913c6190c08940418016030c05c953d08f60104014800302360a1400f8125017a2772030c0171196022440690af22de3b443818ece802f00a475d87031d7900462858509098a01e48d1400b8052005c00580111eea136c24b9243006e4644030953d1616013c4608b0b232203bc23484910c6a567a030c6f920ce461200bc01122da005c24b953d0006057400b80111eea002c26d80372a7a13142f986d516b201844be8fea80c300a42f984c503d64c3c05593a30345005e0088f750016136c95c8012802300a424b800b0b6e54f4001801100fe17cc2f385ed002e3d1c75f8f5f1eb2507408d8e112fb609da00bc029001601fc2f980172a7a0a1424b924300060494030407f8052005ca9e8285092e490c001807f013e2c2a03fc02900223d9a013c0291e8e000c2f085ef1ebe478c761401780520044a9e8285092e490c00584db20a611ec00b950326ba3d9a00bc02909b60a1492180030be61f843588ec326ba3cdc7a38f6511663842008c0292a7a0a1424b92430016005c00884db08f64d743f09502802300a400b953d050a125c921800b1616004432e956f0fae5eaa008c029098a54f414280032ef6005c013800b092e0044055819d24862c2c03f809fa08a018203fc5b70be6179c2f680a90265004624b9243161654f40018011090652ec030c119029d009e01480172a7a000cbbd8285001606f400184c5023624f448484db01fe04ac1d282ec802f005c24b8fa6802f54f40018f370016131401f8017249e391a00bc02900065dec1428859002e056c77d4017a0ba15f4827800f10e2077c0648820801700a40058ceb00524e5ca9e800b15021c3424e92430006005c1388946802f34bc005d397098a13a424e953d001604f43588061002e2f0c01486b12486000c142977b004e3fac4a386f92a06411449b893f01d62422013c02900065dec14286b12486009c4a1894f128e1ebc3d0905529aa2c0a013d77b0d623cdc723807f1286062c346905501f9005e0148027002e3d9a030cb59042a0472013cbc30015005e26284e9001604f4a9e8027002e1a0403097d1003d0186014953d098a13a49cb849d0d62009c1428f6b05ba00a47a580291ec6170c3ab402780520bba00bc029272e54f414284c509d2002c358849d2486197434b94d5128d002e014953d002e002c8278061004e3da401482851e72392c03fc2ab1269009e014953d002e002c8278061050a009c03f809f126a0acc702409f8c220ab4565407f9e6e0ab449a40278052027ca9e9397093a005c01380ef0016413c030828500fe3cdc7a38e111ebe144c15c8ac6813f54f400b8061001e027a03fc0292a7a4e5c24e8017004e03bc005904f00c20a1403e8611163e2b2c15c8b6480fb00a4787406780523d8a030c02907b9012e014977b00f9002e014802709fa4e5c26284e9093a005c046953d0006002c173905d02a6019c025977b0e6201e40fa806100fb0a7c7b24079813a059a030c02900065decb118d7f02ae1d4c61b8ce700c1012e0149397093a1314274808d004e002c00b82e720ba019c077953d050a1aec3cd8003009605f482f80c903ea04b404b84b70246)))) (q (q (ReplayFast.packedGroup 6 0x1740098083101a42bc122813702dd009e035882b0006002c262977b04f6011c02f80d7004e01d40254027809601ac41580032ef6017c06b800b008e1864309827b001a06f4262914f096e1a0c2c1867d255a09d4013405f80d620ac001977b04de01f2025c82b000601ac00697970225011e035882b00065dec13d800d010206f4005906d219a2024805804704de045494a805f093a32cc9f5860107c64b1c02592ad02461d0c063953501fa02d403b404b808e01ac4158003022653e40098128808f0034415800300d65dec866880d1ad6204442088090042002c2628107009613f48f995090c06036ca8797190226011c0914107801a20ac001849d252a01fa025c06b1056000cbbd800b0c1e003479b811500960ae437f810720164a8c94a800900fe32cc30092c702aa0444956953502461d0c06d4155801a20ac0018021231d01ae00690cd101a0034857806a82a34c443b59440829f002c0a780690a36147424e8cb306f2488a0a7c00b098a00dca08847d11a60b741168a6d09be05aa035c82b232e000a014c02900d5017e014805e80df00a4037414b8052052a0a1c029030505060148140827f00a40ee413b8052089209cc0290d5d04d601487a481eb00a407a40078052001a04ac029012904ce014825280cb00a40324131805229ba096c02904d904ae0149104825300a4b0d41238052588a08ec0290b1d045e01493fa822700a46bf411180522b4a083c0291e7d040e0148f6a81ff00a489440fd805213b207dc02924b1035601480d481e700a473240ef8052336a076c0291e9103ae0148f5e81d300a436040e78052136206dc0291cd9035e0148ce481a700a435e40cd80521afa064c0291cdd031e0148e58818b00a423540c38052119a05ec0291eb102d601482e6815700a47a1409f80523d2a04cc0291e8901fe0148f4680f700a466e407980520a0a027c029051101260148284805f0034415802b8006046c0de812513b9006e0148e14802f046c489400d8056030c006904f054e20ac00d8029002e00ac0618497001a41740a9905f10e25b94007882b0006012479f82ff0ea600bc0148e6504e639aa024c02b0186003441586f30005005e014800b002e11d401580c3001e131424b82dd10560034827912920be04f400180490152013c1388fd31fba09cc7d2404f80523d6c7b082731e910126014800b002e11d401580c3001a417cb72905d027a003c4158003098a17cc0f881f701ce1dfc08c80ec802f00a4015800d027a005a006c029001a00ac0248017a93617cc35d8938801b00a4262802b001e030c024949b0be6039c0058939207620ac00180170cc60444344800d161e2c4c588879d1c9900360148003001a1874af28e12809300a44158003002e38544158003002e01241388e46809300a401580c3001e131424e82dd001611d44158003002e01e403d804f074623045b283408057012405c802a8093026401480ab013e002c23a882b0006012414284c5093a00ac09e806900a602a426d85b728e23bec092800300fe0b2c76a80f11de501fe0148285000601240928ec300fe1a84591852713d102ae014809f001611d4415800300920a14262849d005604f403480530152178400940a9a0821bd45808087826205b40438b1680a7014c16e409f9056000c00b809f006a37d204fc085013345b4015408588fa4e5c0058701098a139cb868b350ade002c380970d199a2cd2015c82b000637d400bc017005601540058099010a1874bbd807a8133030c00784c5092e0b7402a800b04b617bc4728475011a027c03d870d20761bd43ea977b1fe2160a042c0c3001e131424b82dd00aa002c03d82712ef600dc30f808508ea0264304809f160202a44c689170a56262a054c0a90a46149c48d40a9932614c448c409f820e264c4c5852f1331026600580c3092e015403d82712ef600dc04284750c3e003c26282dd0be6136c81d80e70dae026404f8fa8813326dc5a281fd03ee1a9419e892d01323f4a04fc0211fd23f846998d311fae0acc28980db0133262c2b1899a810b030c00784c5092e0b74005949b08fa16dc2f984fd01e640ec07389310a223f8413b8fa880f700a4061800f098a125c16e800b003601eca4d8939127a16dc34d804f20e22304288963c80f700a4061800f098a125c16e800b08ea01e4027907111820a241cd870b067a0f3426d8309132d01e6061807a8037030c00784c5092e0b74005807908ea006c03dc941127e148c2938525128624244a585f32089006e014804f225241c4460801a80f300a449e912912ad00ae00b800b119601e4015849d00f63be4138802900aa049408c89f72252277203dc029002e002c30e977b00aa044401588cb001612749f58cb3098a2b14342817b166a16740e3402b802e0204005860f010a1874bbd802b1196445491f807b1019021603c8efc80f705fc7554079802e232c77d923f00f23b5a00bc07b0186005a03dc0291d8601ec014800f00aa002c2628f691ec61874088849722763c3c7b38f4b05ba40ec1b68f6a80f700a40078f630cc6002c2628f67092e3d2c16e851300f617cc81d8f6b0d7602d203dc029001e3d8ca78887d226a008426284e900f609cc7ae407b8052198c069956d1e7e39bc0b186a280f312749f580210016183c3508085102240dc86082e92a72) (q (ReplayFast.packedGroup 6 0x342f8805f004210fc038834d17422e645d98bb500de07f4299804080e300840f98f37229e1c5c5cd8bea80df2e645b88bb6808f011c81d85f10b99011e01d956e807b001c023803b001a04f42ef80cf007a164c2ed81e30b7655442ca80d902be314cab7823d0c1e20fc27e8126807b033c2ef813d008e00ec038956f0b1a01ec00682af0c2601bc2a790b102a600f4039406f8a162a14037932880f72a142c1957f024e153c30c806f86c61c9404740478b1a00ec00385df019e0f2c629956f008e3cdc1a680cf07960f0c302858d0c32184c093914f0a12051c23a851b16ee0e1201dc03b0ed6001c006813d0bbe01ec062800f00e2033c012c4bd004a0f6c157806e80e301c42ef407b800e04f401d876b0ec201ea03ed525097101ee2ef94d500f601c605b8593022e01c203dc00d087e00840808bdf17d61e442ee8717001e0f3a01dc76b0ae200ec7c2829300bf040c09e80b70b260abc038403b80f6017c2bd8571052641e409e9029001a177c01d84c900fa1a3c015977b027d01f602a847a80f754942b882930ed64d942b8857f0af6177c2fe813d245203d401094d500760034015977b027e106c59f8a5d051e07ac32d814d01a1017e02f8077800201ce07a85cc80e30f2c2c9806f82ea00f2024c251009101b625e81c306a901ae2d4822a802f00040de804f002d01a612e801a80cf003421e891280c706d400784cb0bbe016408c8061009e02bc68f9525051e03e4485405f898a011402f80ac80ab0154252406180aa0352027c0550249012602a804e8057015402440038056000a018c0310005017e05f800280bb02ec0014045808a000a016c02d205100561dd8014802301540084013a71a004a029c71304bd012e0858234808f33cc04b40438cce0032020c74b0085001600280c0807b018c006400b8016003201dc0e1001900be01e800c80570114039402780de0032012c00f034d00863cd8130803f09c4006401b80a2132424d4015811606142c08a0313e20f241ea80708023008c0038089101a42bcbc5918709fa0042009c0070cba40a4a9d80fa802348a4096400d800e039a005c1352fd6141a004c4990ffd001e00880150012027c009801100ce003400380b920ba054c00888af0191002600980070172005426282dd20ba054c01a8011001a06f441580030122049408c809f001202f4bcd80ea801320ac001800b002a51c40098011001a019c2e28513143603c428984db145d001e004801100260054415800680270024008801b0026002c05c813d027211d4be892ad0c0645b4963401580161274659800d037a20ac300862d2f0a0024bb780030236050a008c82b001200540088003001a007c03080208023003441580030236131400580112b2612749f58cb30c02007cb59802b004e008401291d1029d009600f849d001a06f400584c5004900ae38091f300ea4b9200fc82b00060044bbd8049001a06f400584c5005e007cac9849d27d6145494e96d72825007e415800300225dec024800d0056010426e800b08ea00bc00a882b00060044bbd8049098a02a4389803b25f61a0c2c1801e80770dc4b99402f8042010400a882b00060044bbd8049001a06f401784df0236049401d89e8805f20ac00180112ef60124015800c80430054415800300225dec02480090042389424e802e804b089c6594021802a00246488c8f00223cdc006882b0006002c9808e3f00420ab4722865d0e0d008600a8009004a386c006882b0006004479b93011c7e046c6488c8f2ef601240de800b024a007c0a289d5004210249564025801a20ac00180111e6e009412287ff1076205c08d800b0c1e0aa437f4041905600340de8125001a20ac001801100925dec53e40159056000c008977b009200340de800b098a02e409e849700d2005423a8053127e25040928734802b00d405c8084802300344158003023600442e88027002a1c52013c00d1056043200ac00b1056000c00a8271004e187401dc0090d42392a013c00d1056000c08d81bd001602e482780ff29e50046a4880091c7a002c30e80091c96003441580030236005489c87fd10f620143fb87ff11e209c4005860f0d42192c32786230e2e5f1c01380111056000c006811b22721ff443d800b0c1e09c440287f70d42193c38b87ff11e2002426280411c9a326c64b941b255a1d2c3b7960d0cf50046005861d0c2e187c004860f025e38ac6418011229e160c3a5876f012a19ea013c0091056000c2f685e11fca53c4715402188ea04944fb80ff13b90056a488e47001300344158003252a20ac001800d008e5e5c013805d022a05a4035827104f6099c005861d0c2e187c10c80210c1e131405580ed01de01ec951914f0106002401d84b710222024406880f0ca243048058d6b2f16456ca5e84fd009602643a19057232603cc4288015025619e2025c4c5096e194400681bd10560494001806b008e09c401380370bc24ab40a584ab0ede04aa023c00b004e187430b8037001a20ac0018021098a011c02e804b0bc25f442a582150ca2442494a8fa519f601fc09b942726524024255404b801a05a441580030042020c013804700ba002c30e800d1056000c010880d101e42bc8ad824500fe3e7409b93f300da4f547d48f730cda39f2023c00b004e1874006882b0006008404081bd293e) (ReplayFast.packedGroup 5 0x3c0178009004217c42b7857b019a420425b80650142029c108801d0032080462f8b448043005c01c8007002600240088509006e437400391c3001e000410882fb003a006401080e506d204141018205014212dc8d180570aea185c93d847f01a6300c08787e921d6030a010c1a52a1e0284101401984224f4c46480e5072e0e84b1b828f1f35005e01c8007002600240088037001e014402680a50136028c00280170a12027446484b70a9e15bc2bb91d30406412c85c400980123ff40d58011099201448e18007001e0004069813b00ae1aa41a24009a3c200340078007007200040118119004a006401f925700b600242814019800e0eda009c00f0025005e2e992570b9d0046008800723c200e40068017047a003c134806d03ce184401584c900a20ab408c8027230e010c40282e90fee076c05680b12896193c0f0804b0031005e08c90c3101a42bcbbd9186802300040038614800702b468982912fa100060038039027a000c0068001009e046403095250b9a05a44838011054e0abc15585df030e005c264802c802f0154929821a802702cc92b855a800300ec01c813d00060004003855d01d21dac2f89551002e046492b80d1070a13240098010802f000400380e90072007c01e8021002d00f6003877c8043001c09e80208077003c00384a68073001c03b402582b20d52009c2a70025005e9b5803911f2564c2648051001e17c40d480f7002e047c7d1922900d607640158086802f00040468017052d008600080e90ed6564c046869b00c217c401082e900860a9c65181470b0500862f8800f099201440ed8ffd1f4649c402581a927d6006cb95801788ee14da001c0070bb1000691e86630abe00ec00181bd000e04f400080612a4a00843cd80170236013c491891f004a1f943e98921124a1bac395875511d6239c46f88ef071e108c4848031921a0e6c0244025837a0004027811b001a04f403085df02a2246c27e85c5097a05a4bc680ca802f000c0de8007001a177c21e813d0002018400b4021800606f4003800d0bbe10f409e800100c2031400b4003800e000c006813d0bbe00840078024804301f4001c0070bbe04f401e858d00760104929956f24ce1864309800307860f3c0f38f370be205d41a683cb207629c42be8020800700ec02092532ade184c30c92670bbe00f42c68047000617342f8903b2d1e008436c862b099201d2001d253007655bc02386130056011401890dd08fa1424994805f0742000c02e85cc80bf01e4099837904a2093c06e80e4808f0dac1bd807916f9010601d956f007a011c2ef858d0076187423a86190c26499c2e6855d0043))) (q (ReplayFast.packedGroup 4 0x27640628329052a1e6cbe880648007002c00480350006003a005c009000200d4a598005001600e408c804f001a00acbbd89d48007132402881850116000c47c936b051a0422007c18502a60024000803529660014005835f0bbe00e4027800d0022046400b843d002a047484e800e802300140048039009e0044be8818502a6000401a94b300160d7c2ef800d0072046400b843d002a00bc00980cd0fc61f9c06f808b0471005e08c8e57130e050414580d9007e059200ac9f5140e022c033834d0515004e2ef800d00ca1e6c21f80c51431004600480050072013c00681190022022c01580e28023002401c80010232198401a94b3000a002c1af85df009e024c00a800f80aa555a002c009006a52cc01c804f238643f41648bb1030a024c33997ef0cc2003c002805500a615f45fc400f806a52cc87e81850592024cbf784b30422014401980691ffa052414e4009802200e400380370026005c86e8019013a004401b8017000e00240078005090640f400d90bd220500660088037002e437401c80070026470c00c80050906132430b972c8033005c01c80070026002400880210aee12dc05080a7030206342be8509006e4374003800f0002084417d801d00320394104836901861e6c09d40218a12004401b801721ba00e400380130002) (q (ReplayFast.packedGroup 3 0x3401c8001123e0c1c1848303121200c448940018002034a002c0090002003401c804f0232000c030800500160b1c0c88063005e034c48f400b8072000405a83bb08120ff41f884031246244c488890f0de20e0c1d5886110aa0d3c134802b1211001600480390006018408c804f054e001448382651112000400691870ffe201489a90d5001605a42ea81210275002e0068039000216ec86184fe800b002401c801f079e00e40048003009e04640308907003e05a40f340038072002408c804f006a52cc2ef800506be002c0018011001e00a40a04011800a00ac01c400f8bbe00044eb89bb07a60f841e389db13da) (ReplayFast.packedGroup 0 0x38059000e00e4001800900c2046402780051216)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35970 : (runProg 6 (evenMask 217) (s35970,get4 s35970 0) p35970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h55 h71 h74 h85 h98 h102 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z824,Z4963,Z824,Z824⟩,⟨Z1542,(R Z5770 u36 36),Z1542,Z1542⟩,⟨(R u121 Z2516 121),Z6953,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨Z1036,Z5145,Z1036,Z1036⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6060,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2783,(R (R Z7368 u55 55) u119 119),Z2783,Z2783⟩⟩,⟨⟨(R u91 Z546 91),Z4659,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1203,Z5370,Z1203,Z1203⟩,⟨(R u10 Z2124 10),(R (R Z6594 u55 55) u119 119),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2980 121),(R (R Z7488 u55 55) u119 119),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z701,(R (R Z4861 u8 8) u36 36),Z701,Z701⟩,⟨Z1394,Z5496,Z1394,Z1394⟩,⟨Z2374,Z6801,Z2374,Z2374⟩,⟨Z3209,(R (R (R Z7728 u55 55) u116 116) u119 119),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,(R Z5017 u36 36),Z904,Z904⟩,⟨(R u27 Z1566 27),Z5811,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2589 u116 116),Z7003,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u71 Z336 71),Z3742,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5191,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1851,Z6260,Z1851,Z1851⟩,⟨Z2872,(R (R Z7395 u55 55) u119 119),Z2872,Z2872⟩⟩,⟨⟨Z608,(R Z4748 u8 8),Z608,Z608⟩,⟨Z1237,Z5392,Z1237,Z1237⟩,⟨(R Z2221 u108 108),Z6627,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3100 u116 116),(R (R Z7537 u55 55) u119 119),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z734,(R Z4887 u8 8),Z734,Z734⟩,⟨(R u91 Z1428 91),Z5621,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2413,Z6848,Z2413,Z2413⟩,⟨Z3267,(R (R Z7789 u55 55) u119 119),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,Z5040,Z933,Z933⟩,⟨Z1622,Z5851,Z1622,Z1622⟩,⟨Z2658,Z7028,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z387 71),Z3799,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u85 Z1123 85),Z5314,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1985 101),Z6338,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R Z2910 u116 116) u119 119),Z7431,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z656,(R Z4791 u8 8),Z656,Z656⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5413,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,Z6717,Z2276,Z2276⟩,⟨(R u121 Z3143 121),Z7652,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z780,Z4908,Z780,Z780⟩,⟨Z1503,Z5689,Z1503,Z1503⟩,⟨(R u44 Z2440 44),(R (R Z6872 u55 55) u119 119),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3283,(R Z7812 u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3593,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z985,Z5087,Z985,Z985⟩,⟨Z1651,Z5996,Z1651,Z1651⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7318 u55 55) u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1139,Z5348,Z1139,Z1139⟩,⟨Z2057,Z6476,Z2057,Z2057⟩,⟨(R u121 Z2942 121),Z7465,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4826 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1377 27),Z5460,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6773,Z2341,Z2341⟩,⟨Z3192,Z7679,Z3192,Z3192⟩⟩,⟨⟨Z808,Z4944,Z808,Z808⟩,⟨Z1519,Z5735,Z1519,Z1519⟩,⟨Z2463,(R (R Z6930 u55 55) u119 119),Z2463,Z2463⟩,⟨Z3307,(R Z7845 u116 116),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z828,Z4983,Z828,Z828⟩,⟨Z1546,(R Z5776 u36 36),Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z6973,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3665,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1040 u116 116),(R Z5154 u36 36),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1786 u36 36),Z6071,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2790,(R Z7373 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z555 91),(R Z4735 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1216,(R Z5376 u36 36),Z1216,Z1216⟩,⟨(R u98 Z2148 98),Z6607,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7506,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z711,(R (R Z4867 u8 8) u36 36),Z711,Z711⟩,⟨(R u27 Z1399 27),Z5507,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2380 u102 102),Z6820,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3234,Z7771,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,Z5023,Z908,Z908⟩,⟨(R u91 Z1584 91),Z5824,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2616 u55 55),(R (R Z7007 u55 55) u119 119),(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3747,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1106,Z5214,Z1106,Z1106⟩,⟨(R u37 Z1880 37),(R (R Z6286 u55 55) u119 119),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2876,Z7400,Z2876,Z2876⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4760 u8 8),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1242,Z5397,Z1242,Z1242⟩,⟨(R u44 Z2229 44),(R (R Z6684 u55 55) u119 119),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3105,Z7543,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z755 71),(R Z4894 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1447,Z5632,Z1447,Z1447⟩,⟨Z2421,Z6853,Z2421,Z2421⟩,⟨Z3271,(R Z7793 u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z941 27),Z5047,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1629,Z5857,Z1629,Z1629⟩,⟨(R Z2668 u36 36),(R Z7033 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z391,Z3811,Z391,Z391⟩,⟨(R u85 Z1127 85),Z5320,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6354,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u121 Z2930 121),(R Z7440 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4795 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z6723,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,Z7657,Z3155,Z3155⟩⟩,⟨⟨Z787,Z4914,Z787,Z787⟩,⟨Z1507,(R Z5710 u36 36),Z1507,Z1507⟩,⟨Z2444,(R Z6878 u116 116),Z2444,Z2444⟩,⟨Z3292,Z7816,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z184,Z3602,Z184,Z184⟩,⟨Z1001,Z5098,Z1001,Z1001⟩,⟨Z1655,(R Z6014 u116 116),Z1655,Z1655⟩,⟨Z2760,Z7337,Z2760,Z2760⟩⟩,⟨⟨(R u10 Z472 10),Z3875,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1148,Z5355,Z1148,Z1148⟩,⟨(R Z2061 u102 102),(R (R Z6486 u55 55) u119 119),(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z2946,(R Z7475 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u10 Z682 10),(R Z4838 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1381 91),Z5473,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),Z6781,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3196,(R (R Z7685 u55 55) u119 119),Z3196,Z3196⟩⟩,⟨⟨Z812,Z4948,Z812,Z812⟩,⟨Z1529,Z5743,Z1529,Z1529⟩,⟨Z2470,Z6937,Z2470,Z2470⟩,⟨Z3311,(R Z7850 u116 116),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4998,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1550,(R Z5784 u36 36),Z1550,Z1550⟩,⟨Z2554,(R Z6978 u116 116),Z2554,Z2554⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3691,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 Z1072 85),Z5172,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1811,(R Z6088 u116 116),Z1811,Z1811⟩,⟨(R Z2800 u102 102),(R Z7384 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z565,(R Z4739 u8 8),Z565,Z565⟩,⟨(R Z1224 u8 8),(R Z5380 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2172 44),(R Z6616 u116 116),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7513,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4873 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1404 27),Z5594,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R Z6825 u116 116),Z2388,Z2388⟩,⟨(R Z3258 u119 119),Z7775,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3470,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z920,Z5031,Z920,Z920⟩,⟨(R u91 Z1591 91),Z5833,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2645 u116 116) u119 119),(R Z7012 u116 116),(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3753,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1110,Z5264,Z1110,Z1110⟩,⟨(R u101 Z1895 101),Z6308,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2899,Z7406,Z2899,Z2899⟩⟩,⟨⟨Z639,(R Z4766 u8 8),Z639,Z639⟩,⟨Z1250,Z5402,Z1250,Z1250⟩,⟨(R u44 Z2236 44),(R Z6697 u116 116),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3116 57),Z7554,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u71 Z761 71),(R Z4900 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u85 Z1481 85),Z5636,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2432,Z6858,Z2432,Z2432⟩,⟨Z3275,(R Z7804 u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z967 91),Z5057,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1642,Z5871,Z1642,Z1642⟩,⟨Z2700,Z7298,Z2700,Z2700⟩⟩,⟨⟨Z397,Z3823,Z397,Z397⟩,⟨(R u85 Z1131 85),Z5326,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6386 u116 116),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2934 121),Z7456,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4800 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1344,Z5436,Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z6728,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3174,(R Z7663 u116 116),Z3174,Z3174⟩⟩,⟨⟨(R Z799 u8 8),Z4930,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1511,Z5721,Z1511,Z1511⟩,⟨(R u44 Z2448 44),Z6882,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3299,Z7836,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z188,Z3614,Z188,Z188⟩,⟨Z1008,Z5124,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6022 u55 55) u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2771,Z7344,Z2771,Z2771⟩⟩,⟨⟨(R u10 Z481 10),Z3881,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1176 85),Z5360,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2096 121),(R (R Z6526 u55 55) u119 119),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2953 57),(R Z7479 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z686,(R Z4850 u8 8),Z686,Z686⟩,⟨(R u91 Z1385 91),Z5481,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2358,Z6788,Z2358,Z2358⟩,⟨Z3201,Z7700,Z3201,Z3201⟩⟩,⟨⟨Z816,Z4953,Z816,Z816⟩,⟨Z1534,Z5750,Z1534,Z1534⟩,⟨Z2477,(R Z6942 u116 116),Z2477,Z2477⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z5008,Z883,Z883⟩,⟨(R u27 Z1559 27),Z5793,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),Z6986,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u71 Z331 71),Z3701,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1081 85),Z5177,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z1815 u97 97),(R (R Z6095 u55 55) u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2805 u102 102),Z7389,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4743 u8 8),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1230,Z5386,Z1230,Z1230⟩,⟨Z2211,Z6620,Z2211,Z2211⟩,⟨(R u44 Z3072 44),Z7531,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4880 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1424 91),Z5604,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2403,Z6833,Z2403,Z2403⟩,⟨(R Z3263 u119 119),(R (R Z7785 u55 55) u119 119),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z3486,Z88,Z88⟩,⟨Z927,Z5036,Z927,Z927⟩,⟨(R u91 Z1598 91),Z5847,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2651,(R Z7023 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z383 71),Z3763,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1114,Z5285,Z1114,Z1114⟩,⟨Z1958,Z6319,Z1958,Z1958⟩,⟨(R (R Z2906 u116 116) u119 119),Z7426,(R (R Z2906 u116 116) u119 119),(R (R Z2906 u116 116) u119 119)⟩⟩,⟨⟨Z645,(R Z4787 u8 8),Z645,Z645⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5406,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6710 u55 55) u119 119),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3136 121),(R (R Z7564 u55 55) u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u71 Z770 71),Z4904,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1496,Z5655,Z1496,Z1496⟩,⟨(R u44 Z2436 44),Z6862,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3279,(R Z7808 u116 116),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3572,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),(R Z5078 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,Z5976,Z1647,Z1647⟩,⟨(R u101 Z2732 101),Z7308,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3841,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1135,(R Z5342 u36 36),Z1135,Z1135⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6458,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2938 121),Z7460,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,(R Z4804 u8 8),Z674,Z674⟩,⟨Z1355,Z5450,Z1355,Z1355⟩,⟨(R u101 Z2320 101),Z6767,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,(R Z7674 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z804,Z4940,Z804,Z804⟩,⟨Z1515,Z5729,Z1515,Z1515⟩,⟨(R u44 Z2452 44),Z6921,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3303,(R (R Z7840 u55 55) u119 119),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z192,Z3620,Z192,Z192⟩,⟨Z1026,(R Z5138 u36 36),Z1026,Z1026⟩,⟨(R u98 Z1754 98),Z6044,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2778 u38 38),Z7362,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z512,Z3890,Z512,Z512⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5366,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u121 Z2109 121),Z6580,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),(R Z7483 u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4856 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1390 91),Z5490,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,Z6795,Z2365,Z2365⟩,⟨Z3205,(R (R Z7710 u55 55) u119 119),Z3205,Z3205⟩⟩,⟨⟨Z820,Z4957,Z820,Z820⟩,⟨Z1538,(R Z5761 u36 36),Z1538,Z1538⟩,⟨(R Z2484 u108 108),Z6947,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z825,Z4964,Z825,Z825⟩,⟨Z1543,(R Z5771 u36 36),Z1543,Z1543⟩,⟨(R u121 Z2519 121),Z6956,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3651,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1037 u116 116),(R Z5150 u36 36),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6066,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2784,Z7369,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z548 91),Z4665,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1205,Z5371,Z1205,Z1205⟩,⟨(R u44 Z2129 44),(R (R Z6596 u55 55) u119 119),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2981 121),Z7501,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z705,(R (R Z4864 u8 8) u36 36),Z705,Z705⟩,⟨(R u27 Z1395 27),Z5503,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2376 u102 102),Z6803,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3210,(R (R Z7730 u55 55) u119 119),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3443,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z905,(R Z5018 u36 36),Z905,Z905⟩,⟨(R u27 Z1571 27),Z5819,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z7004,Z2594,Z2594⟩⟩,⟨⟨(R u71 Z343 71),Z3743,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5192,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u98 Z1857 98),Z6262,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2873,Z7396,Z2873,Z2873⟩⟩,⟨⟨(R Z612 u74 74),(R Z4749 u8 8),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1238,Z5393,Z1238,Z1238⟩,⟨(R u44 Z2224 44),Z6628,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3101 u108 108),Z7538,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4888 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1429 91),Z5626,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2414,Z6850,Z2414,Z2414⟩,⟨Z3268,Z7790,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,Z5041,Z934,Z934⟩,⟨Z1624,Z5852,Z1624,Z1624⟩,⟨Z2660,(R (R Z7029 u55 55) u119 119),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z388 71),Z3803,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨(R u85 Z1124 85),Z5316,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1986 101),(R (R Z6342 u55 55) u119 119),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2911 u116 116),(R (R Z7432 u55 55) u119 119),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨Z657,(R Z4792 u8 8),Z657,Z657⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5414,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z6719,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z7654,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z781,Z4910,Z781,Z781⟩,⟨Z1504,Z5691,Z1504,Z1504⟩,⟨(R u44 Z2441 44),(R Z6874 u116 116),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3284,(R (R (R Z7813 u55 55) u116 116) u119 119),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z175,Z3595,Z175,Z175⟩,⟨Z989,Z5089,Z989,Z989⟩,⟨Z1652,Z5998,Z1652,Z1652⟩,⟨Z2753,Z7332,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1140,Z5349,Z1140,Z1140⟩,⟨(R Z2058 u102 102),(R Z6478 u116 116),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2943 121),(R (R Z7466 u55 55) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z679,(R Z4827 u8 8),Z679,Z679⟩,⟨(R u91 Z1378 91),Z5461,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2348,Z6776,Z2348,Z2348⟩,⟨Z3193,(R (R Z7680 u55 55) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z809,Z4945,Z809,Z809⟩,⟨Z1524,Z5736,Z1524,Z1524⟩,⟨Z2464,Z6932,Z2464,Z2464⟩,⟨Z3308,(R (R Z7846 u55 55) u119 119),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3373,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z829,Z4984,Z829,Z829⟩,⟨Z1547,(R Z5779 u36 36),Z1547,Z1547⟩,⟨(R u121 Z2532 121),Z6974,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z287,Z3666,Z287,Z287⟩,⟨(R Z1041 u116 116),Z5165,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1787 u36 36),Z6072,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2792,Z7374,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z557 91),(R Z4736 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1219,(R Z5377 u36 36),Z1219,Z1219⟩,⟨(R u98 Z2160 98),Z6610,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7507,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z712,(R Z4868 u8 8),Z712,Z712⟩,⟨(R u27 Z1400 27),Z5535,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2381 u102 102),Z6821,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3240,(R Z7772 u116 116),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3449,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z909,Z5025,Z909,Z909⟩,⟨(R u91 Z1585 91),Z5828,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2641 u116 116) u119 119),Z7008,(R (R Z2641 u116 116) u119 119),(R (R Z2641 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3749,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1107,Z5215,Z1107,Z1107⟩,⟨(R u37 Z1881 37),(R (R Z6288 u55 55) u119 119),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2877,Z7402,Z2877,Z2877⟩⟩,⟨⟨(R Z616 u108 108),(R Z4761 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1243,Z5399,Z1243,Z1243⟩,⟨(R u44 Z2230 44),Z6686,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3106 57),(R (R Z7544 u55 55) u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4895 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R Z1469 u21 21),Z5633,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2429,(R (R Z6854 u55 55) u119 119),Z2429,Z2429⟩,⟨Z3272,(R (R Z7794 u55 55) u119 119),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z951 27),Z5048,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1636,Z5863,Z1636,Z1636⟩,⟨(R Z2670 u36 36),(R (R Z7034 u55 55) u119 119),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z393,Z3813,Z393,Z393⟩,⟨(R u85 Z1128 85),Z5321,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z6358,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u121 Z2931 121),(R (R Z7442 u55 55) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4796 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u10 Z1319 10),Z5431,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2304 101),Z6725,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,(R (R Z7658 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z789,Z4917,Z789,Z789⟩,⟨Z1508,(R Z5713 u36 36),Z1508,Z1508⟩,⟨Z2445,(R (R (R Z6879 u55 55) u116 116) u119 119),Z2445,Z2445⟩,⟨Z3293,(R (R Z7817 u55 55) u119 119),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z185,Z3603,Z185,Z185⟩,⟨Z1002,Z5115,Z1002,Z1002⟩,⟨Z1656,(R Z6016 u116 116),Z1656,Z1656⟩,⟨Z2762,Z7338,Z2762,Z2762⟩⟩,⟨⟨(R u10 Z475 10),Z3876,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5356,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z2063 u102 102),(R (R Z6488 u55 55) u119 119),(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R u57 Z2947 57),Z7476,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4845 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1382 91),Z5474,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2354 u38 38),Z6784,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3198,(R (R Z7687 u55 55) u119 119),Z3198,Z3198⟩⟩,⟨⟨Z813,Z4949,Z813,Z813⟩,⟨Z1530,Z5747,Z1530,Z1530⟩,⟨Z2471,Z6938,Z2471,Z2471⟩,⟨Z3312,(R (R (R Z7851 u55 55) u116 116) u119 119),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),(R Z5002 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1552,(R Z5785 u36 36),Z1552,Z1552⟩,⟨(R u98 Z2573 98),Z6979,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3692,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1073 85),Z5174,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1812 u97 97),Z6090,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2802 u102 102),Z7385,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),(R Z4740 u8 8),(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R Z1225 u8 8),(R Z5381 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2175 44),Z6617,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7516,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4876 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1421 91),Z5596,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,Z6826,Z2389,Z2389⟩,⟨(R Z3259 u119 119),Z7782,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,Z5032,Z922,Z922⟩,⟨(R u91 Z1592 91),Z5836,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2646 u119 119),Z7013,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u71 Z380 71),Z3754,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1111,(R Z5273 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1896 101),Z6314,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2900,Z7408,Z2900,Z2900⟩⟩,⟨⟨Z640,(R Z4780 u8 8),Z640,Z640⟩,⟨Z1251,Z5403,Z1251,Z1251⟩,⟨(R u44 Z2239 44),(R Z6699 u116 116),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3118 57),(R (R Z7555 u55 55) u119 119),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z764 71),(R Z4901 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u85 Z1482 85),Z5647,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2433,(R Z6859 u116 116),Z2433,Z2433⟩,⟨Z3276,Z7805,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z970 91),Z5062,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,Z5872,Z1643,Z1643⟩,⟨(R u37 Z2706 37),Z7299,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z399,Z3830,Z399,Z399⟩,⟨Z1132,Z5333,Z1132,Z1132⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6390,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2935 121),(R Z7457 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,(R Z4801 u8 8),Z671,Z671⟩,⟨Z1348,Z5439,Z1348,Z1348⟩,⟨(R u101 Z2313 101),(R (R Z6729 u55 55) u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,Z7664,Z3178,Z3178⟩⟩,⟨⟨Z800,Z4933,Z800,Z800⟩,⟨Z1512,Z5725,Z1512,Z1512⟩,⟨Z2449,(R (R Z6883 u55 55) u119 119),Z2449,Z2449⟩,⟨Z3300,(R Z7837 u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z189,Z3615,Z189,Z189⟩,⟨Z1016,Z5125,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6023 u55 55) u119 119),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2774 u38 38),Z7347,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u10 Z482 10),Z3882,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5361,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u121 Z2100 121),(R (R Z6528 u55 55) u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2973 121),Z7480,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z687,(R Z4851 u8 8),Z687,Z687⟩,⟨(R u91 Z1387 91),Z5484,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2359,Z6790,Z2359,Z2359⟩,⟨Z3202,(R Z7701 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z817,Z4954,Z817,Z817⟩,⟨Z1535,Z5751,Z1535,Z1535⟩,⟨Z2481,Z6943,Z2481,Z2481⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R Z5013 u36 36),Z894,Z894⟩,⟨(R u27 Z1560 27),Z5798,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z6988 u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z332 71),Z3703,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1083 85),Z5187,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1817 u97 97),(R (R Z6096 u55 55) u119 119),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2859,(R (R Z7390 u55 55) u119 119),Z2859,Z2859⟩⟩,⟨⟨(R u44 Z583 44),(R Z4744 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1233,Z5387,Z1233,Z1233⟩,⟨(R Z2217 u108 108),(R (R Z6622 u55 55) u119 119),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3074,Z7533,Z3074,Z3074⟩⟩,⟨⟨(R Z723 u74 74),(R Z4881 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1425 91),Z5606,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2404,(R Z6835 u116 116),Z2404,Z2404⟩,⟨Z3264,Z7786,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,Z5037,Z930,Z930⟩,⟨Z1606,Z5848,Z1606,Z1606⟩,⟨Z2652,Z7024,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z384 71),Z3792,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1115,Z5289,Z1115,Z1115⟩,⟨(R u37 Z1959 37),Z6320,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2907 u116 116) u119 119),Z7428,(R (R Z2907 u116 116) u119 119),(R (R Z2907 u116 116) u119 119)⟩⟩,⟨⟨Z647,(R Z4788 u8 8),Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5408,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2246 44),(R (R Z6712 u55 55) u119 119),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z3137 121),Z7565,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z773,Z4905,Z773,Z773⟩,⟨Z1500,Z5656,Z1500,Z1500⟩,⟨Z2437,Z6869,Z2437,Z2437⟩,⟨Z3280,Z7809,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3574,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z979 91),Z5081,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1648,Z5986,Z1648,Z1648⟩,⟨(R u101 Z2734 101),Z7309,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3854,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1136,Z5344,Z1136,Z1136⟩,⟨Z2054,Z6459,Z2054,Z2054⟩,⟨(R u121 Z2939 121),Z7462,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z675,(R Z4805 u8 8),Z675,Z675⟩,⟨(R Z1356 u74 74),Z5452,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2322 101),Z6768,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3182,Z7675,Z3182,Z3182⟩⟩,⟨⟨Z805,Z4941,Z805,Z805⟩,⟨Z1516,Z5730,Z1516,Z1516⟩,⟨(R u44 Z2453 44),Z6923,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3304,(R (R Z7842 u55 55) u119 119),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z193,Z3642,Z193,Z193⟩,⟨Z1027,Z5140,Z1027,Z1027⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6046,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2779 u38 38),Z7365,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3891,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5367,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R Z2112 u97 97),(R Z6586 u116 116),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2977 121),(R (R (R Z7484 u55 55) u116 116) u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z691,(R Z4857 u8 8),Z691,Z691⟩,⟨(R u91 Z1391 91),Z5491,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z6797,Z2367,Z2367⟩,⟨Z3206,(R Z7719 u116 116),Z3206,Z3206⟩⟩,⟨⟨Z821,Z4958,Z821,Z821⟩,⟨Z1539,(R Z5763 u36 36),Z1539,Z1539⟩,⟨Z2485,Z6948,Z2485,Z2485⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z826,Z4972,Z826,Z826⟩,⟨Z1544,(R Z5774 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2523 121),(R (R Z6957 u55 55) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3661,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1038 u116 116),(R Z5152 u36 36),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨Z2786,Z7371,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z550 91),Z4667,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1212,Z5372,Z1212,Z1212⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6600,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2982 121),Z7503,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z706,(R (R Z4865 u8 8) u36 36),Z706,Z706⟩,⟨(R u27 Z1396 27),Z5504,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2377 u102 102),(R (R Z6804 u55 55) u119 119),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3211,(R (R Z7732 u55 55) u119 119),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,Z5021,Z906,Z906⟩,⟨(R u27 Z1572 27),Z5820,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2597,(R Z7005 u116 116),Z2597,Z2597⟩⟩,⟨⟨(R u71 Z345 71),Z3745,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5201,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6264,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2874,(R (R Z7397 u55 55) u119 119),Z2874,Z2874⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4750 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1240,Z5394,Z1240,Z1240⟩,⟨(R u44 Z2226 44),(R (R Z6666 u55 55) u119 119),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7540,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z752 71),(R Z4890 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1430 91),Z5628,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2415,Z6851,Z2415,Z2415⟩,⟨Z3269,(R Z7791 u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3539,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z5042,Z935,Z935⟩,⟨Z1626,Z5853,Z1626,Z1626⟩,⟨Z2662,(R Z7031 u116 116),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z389 71),Z3805,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u85 Z1125 85),(R Z5317 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R u71 Z1988 71) 101),(R (R Z6344 u55 55) u119 119),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨(R u57 Z2915 57),Z7435,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z660,(R Z4793 u8 8),Z660,Z660⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5415,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),Z6720,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3149 121),Z7655,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z783,(R Z4911 u36 36),Z783,Z783⟩,⟨Z1505,Z5702,Z1505,Z1505⟩,⟨(R u44 Z2442 44),Z6875,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3290,(R Z7814 u116 116),Z3290,Z3290⟩⟩⟩,⟨⟨⟨Z177,Z3596,Z177,Z177⟩,⟨Z996,Z5090,Z996,Z996⟩,⟨Z1653,Z6000,Z1653,Z1653⟩,⟨Z2755,Z7334,Z2755,Z2755⟩⟩,⟨⟨(R Z455 u74 74),Z3868,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1141,Z5350,Z1141,Z1141⟩,⟨(R Z2059 u102 102),(R Z6480 u116 116),(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨(R u121 Z2944 121),Z7467,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z680,(R Z4834 u8 8),Z680,Z680⟩,⟨(R u91 Z1379 91),Z5462,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),(R (R Z6777 u55 55) u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3194,(R Z7682 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z810,Z4946,Z810,Z810⟩,⟨Z1525,Z5737,Z1525,Z1525⟩,⟨Z2465,Z6934,Z2465,Z2465⟩,⟨Z3309,(R (R Z7848 u55 55) u119 119),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z830,Z4987,Z830,Z830⟩,⟨Z1548,(R Z5780 u36 36),Z1548,Z1548⟩,⟨(R Z2537 u97 97),Z6976,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨Z290,Z3689,Z290,Z290⟩,⟨(R u85 Z1069 85),Z5168,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1788 u36 36),Z6080,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2794,(R (R Z7375 u55 55) u119 119),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z558 91),(R Z4737 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1222 u8 8),(R Z5378 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6612,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7509,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z713,(R Z4869 u8 8),Z713,Z713⟩,⟨(R u27 Z1402 27),Z5587,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,Z6823,Z2382,Z2382⟩,⟨Z3241,Z7773,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z913,Z5026,Z913,Z913⟩,⟨(R u91 Z1586 91),Z5829,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2642 u116 116) u119 119),Z7010,(R (R Z2642 u116 116) u119 119),(R (R Z2642 u116 116) u119 119)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3750,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1108,Z5221,Z1108,Z1108⟩,⟨(R u37 Z1885 37),Z6296,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2878,Z7403,Z2878,Z2878⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4764 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1244,Z5400,Z1244,Z1244⟩,⟨(R u44 Z2233 44),(R (R (R Z6694 u55 55) u116 116) u119 119),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3110 57),Z7545,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4898 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u85 Z1475 85),Z5634,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2430,Z6855,Z2430,Z2430⟩,⟨Z3273,(R (R Z7796 u55 55) u119 119),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z954 27),Z5051,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z5869,Z1640,Z1640⟩,⟨(R Z2672 u36 36),(R (R Z7036 u55 55) u119 119),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z395,Z3814,Z395,Z395⟩,⟨(R u85 Z1129 85),Z5323,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2011,Z6366,Z2011,Z2011⟩,⟨(R u121 Z2932 121),Z7453,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4797 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u10 Z1324 10),Z5432,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2307 101),Z6726,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3172,Z7661,Z3172,Z3172⟩⟩,⟨⟨Z796,Z4919,Z796,Z796⟩,⟨Z1509,Z5717,Z1509,Z1509⟩,⟨(R u44 Z2446 44),(R Z6880 u116 116),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3294,Z7834,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z186,Z3604,Z186,Z186⟩,⟨Z1004,Z5116,Z1004,Z1004⟩,⟨Z1657,Z6018,Z1657,Z1657⟩,⟨Z2766,(R Z7339 u116 116),Z2766,Z2766⟩⟩,⟨⟨(R u10 Z478 10),Z3879,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R (R (R Z1174 u7 7) u21 21) u55 55),Z5357,(R (R (R Z1174 u7 7) u21 21) u55 55),(R (R (R Z1174 u7 7) u21 21) u55 55)⟩,⟨Z2086,Z6512,Z2086,Z2086⟩,⟨(R u57 Z2948 57),(R (R Z7477 u55 55) u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4847 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1383 91),Z5477,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2355 u38 38),Z6785,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3199,Z7697,Z3199,Z3199⟩⟩,⟨⟨Z814,Z4950,Z814,Z814⟩,⟨Z1532,Z5748,Z1532,Z1532⟩,⟨Z2475,Z6940,Z2475,Z2475⟩,⟨Z3313,(R (R Z7852 u55 55) u119 119),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5004,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1554 27),Z5789,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2574,(R (R Z6980 u55 55) u119 119),Z2574,Z2574⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3694,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1077 85),Z5175,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1813 u97 97),(R (R Z6093 u55 55) u119 119),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2803 u102 102),(R (R Z7386 u55 55) u119 119),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4741 u8 8) u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R Z1226 u8 8),Z5382,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2207,Z6618,Z2207,Z2207⟩,⟨Z3052,Z7519,Z3052,Z3052⟩⟩,⟨⟨(R Z720 u74 74),(R Z4878 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1422 91),Z5600,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,(R (R Z6827 u55 55) u119 119),Z2392,Z2392⟩,⟨Z3260,(R Z7783 u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3472,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z924,Z5033,Z924,Z924⟩,⟨(R u91 Z1596 91),Z5839,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2648,(R (R Z7014 u55 55) u119 119),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z381 71),Z3756,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1112,Z5277,Z1112,Z1112⟩,⟨(R u101 Z1901 101),Z6317,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2901,(R (R Z7409 u55 55) u119 119),Z2901,Z2901⟩⟩,⟨⟨Z642,(R Z4784 u8 8),Z642,Z642⟩,⟨Z1252,Z5404,Z1252,Z1252⟩,⟨(R u44 Z2242 44),(R (R Z6702 u55 55) u119 119),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3123 57),(R (R Z7559 u55 55) u119 119),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u71 Z765 71),(R Z4902 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u85 Z1487 85),Z5648,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2434,Z6860,Z2434,Z2434⟩,⟨Z3277,(R (R Z7806 u55 55) u119 119),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z141,Z141⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1644,Z5954,Z1644,Z1644⟩,⟨(R u37 Z2708 37),Z7301,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z405,Z3833,Z405,Z405⟩,⟨Z1133,Z5340,Z1133,Z1133⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6394 u55 55) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),Z7458,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4802 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1351,Z5441,Z1351,Z1351⟩,⟨(R u101 Z2316 101),Z6730,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3179,(R (R Z7665 u55 55) u119 119),Z3179,Z3179⟩⟩,⟨⟨(R Z801 u8 8),Z4937,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1513,Z5727,Z1513,Z1513⟩,⟨Z2450,Z6917,Z2450,Z2450⟩,⟨Z3301,(R (R (R Z7838 u55 55) u116 116) u119 119),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z190,Z3616,Z190,Z190⟩,⟨Z1018,Z5127,Z1018,Z1018⟩,⟨(R u98 Z1752 98),(R (R Z6024 u55 55) u119 119),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2776 u38 38),(R Z7349 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u10 Z484 10),Z3883,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u71 Z1180 71),Z5364,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2102 121),Z6570,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),(R (R Z7481 u55 55) u119 119),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4852 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1388 91),Z5485,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2361,(R (R Z6791 u55 55) u119 119),Z2361,Z2361⟩,⟨Z3203,Z7702,Z3203,Z3203⟩⟩,⟨⟨Z818,Z4955,Z818,Z818⟩,⟨Z1536,Z5752,Z1536,Z1536⟩,⟨(R Z2482 u108 108),(R (R Z6944 u55 55) u119 119),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3418,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z898,(R Z5014 u36 36),Z898,Z898⟩,⟨(R u27 Z1564 27),Z5799,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2586 98),(R (R Z6990 u55 55) u119 119),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u71 Z334 71),Z3727,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5188,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u98 Z1845 98),Z6240,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2870,(R Z7392 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u44 Z585 44),(R Z4746 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1234,Z5390,Z1234,Z1234⟩,⟨(R Z2219 u108 108),(R (R Z6624 u55 55) u119 119),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3091,Z7534,Z3091,Z3091⟩⟩,⟨⟨Z724,(R Z4885 u8 8),Z724,Z724⟩,⟨(R u91 Z1426 91),(R Z5609 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2409,Z6836,Z2409,Z2409⟩,⟨Z3265,(R Z7787 u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,Z5038,Z931,Z931⟩,⟨Z1620,Z5849,Z1620,Z1620⟩,⟨Z2654,(R (R Z7025 u55 55) u119 119),Z2654,Z2654⟩⟩,⟨⟨(R u71 Z385 71),Z3794,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R Z1117 u21 21),Z5294,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z1960 37),Z6328,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2908 u116 116) u119 119),Z7429,(R (R Z2908 u116 116) u119 119),(R (R Z2908 u116 116) u119 119)⟩⟩,⟨⟨Z650,(R (R Z4789 u8 8) u36 36),Z650,Z650⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5409,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6715,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3138 121),Z7640,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z777,Z4906,Z777,Z777⟩,⟨Z1501,Z5659,Z1501,Z1501⟩,⟨Z2438,(R Z6870 u116 116),Z2438,Z2438⟩,⟨Z3281,(R (R Z7810 u55 55) u119 119),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3575,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z980 91),Z5084,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1649,Z5988,Z1649,Z1649⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7312,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3859,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1137,Z5345,Z1137,Z1137⟩,⟨Z2055,Z6460,Z2055,Z2055⟩,⟨(R u121 Z2940 121),Z7463,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4809 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1357 u74 74),Z5455,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2325,Z6770,Z2325,Z2325⟩,⟨Z3184,(R (R Z7676 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z806,(R Z4942 u36 36),Z806,Z806⟩,⟨Z1517,Z5732,Z1517,Z1517⟩,⟨(R u44 Z2454 44),Z6924,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3305,(R Z7843 u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3644,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1029,Z5141,Z1029,Z1029⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6054,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2780,(R Z7366 u116 116),Z2780,Z2780⟩⟩,⟨⟨(R u91 Z541 91),(R Z3991 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,Z5368,Z1201,Z1201⟩,⟨Z2117,Z6590,Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R (R Z7486 u55 55) u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z699,(R Z4858 u8 8),Z699,Z699⟩,⟨(R u91 Z1392 91),Z5493,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,Z6798,Z2368,Z2368⟩,⟨Z3207,(R (R Z7721 u55 55) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z822,Z4959,Z822,Z822⟩,⟨Z1540,(R Z5764 u36 36),Z1540,Z1540⟩,⟨(R Z2486 u108 108),Z6950,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z827,Z4980,Z827,Z827⟩,⟨Z1545,(R Z5775 u36 36),Z1545,Z1545⟩,⟨(R u121 Z2525 121),Z6971,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3663,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1039 u116 116),(R Z5153 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1785,Z6070,Z1785,Z1785⟩,⟨Z2788,Z7372,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z554 91),(R Z4733 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1214,(R Z5374 u36 36),Z1214,Z1214⟩,⟨(R u10 Z2136 10),Z6605,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7504,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z707,(R (R Z4866 u8 8) u36 36),Z707,Z707⟩,⟨(R u27 Z1398 27),Z5505,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u102 102),Z6805,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3233 u55 55),Z7770,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3446,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z907,Z5022,Z907,Z907⟩,⟨(R u91 Z1580 91),Z5822,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2604,Z7006,Z2604,Z2604⟩⟩,⟨⟨(R u71 Z346 71),Z3746,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1095,Z5204,Z1095,Z1095⟩,⟨(R u37 Z1879 37),Z6276,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2875,Z7399,Z2875,Z2875⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4757 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1241,Z5396,Z1241,Z1241⟩,⟨(R u44 Z2227 44),(R (R Z6682 u55 55) u119 119),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7541,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z754,(R Z4891 u8 8),Z754,Z754⟩,⟨Z1446,Z5629,Z1446,Z1446⟩,⟨Z2418,(R Z6852 u116 116),Z2418,Z2418⟩,⟨Z3270,(R (R (R Z7792 u55 55) u116 116) u119 119),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,Z5043,Z936,Z936⟩,⟨Z1627,Z5854,Z1627,Z1627⟩,⟨Z2665,(R (R (R Z7032 u55 55) u116 116) u119 119),Z2665,Z2665⟩⟩,⟨⟨Z390,Z3810,Z390,Z390⟩,⟨(R u85 Z1126 85),Z5319,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1995 101),Z6346,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),Z7438,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z663,(R Z4794 u8 8),Z663,Z663⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5416,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z6722,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),(R Z7656 u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z784,Z4913,Z784,Z784⟩,⟨Z1506,Z5703,Z1506,Z1506⟩,⟨Z2443,(R (R Z6876 u55 55) u119 119),Z2443,Z2443⟩,⟨Z3291,(R (R Z7815 u55 55) u119 119),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z181,Z3599,Z181,Z181⟩,⟨Z999,Z5091,Z999,Z999⟩,⟨Z1654,Z6010,Z1654,Z1654⟩,⟨Z2758,Z7335,Z2758,Z2758⟩⟩,⟨⟨(R u10 Z471 10),Z3873,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1147,Z5352,Z1147,Z1147⟩,⟨(R Z2060 u102 102),Z6482,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R u121 Z2945 121),Z7474,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z681,(R Z4836 u8 8),Z681,Z681⟩,⟨(R u91 Z1380 91),(R Z5469 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),Z6778,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3195,(R (R (R Z7683 u55 55) u116 116) u119 119),Z3195,Z3195⟩⟩,⟨⟨Z811,Z4947,Z811,Z811⟩,⟨Z1526,Z5739,Z1526,Z1526⟩,⟨Z2469,Z6935,Z2469,Z2469⟩,⟨Z3310,(R (R (R Z7849 u55 55) u116 116) u119 119),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z852 u21 21),Z4995,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1549,(R Z5783 u36 36),Z1549,Z1549⟩,⟨Z2541,Z6977,Z2541,Z2541⟩⟩,⟨⟨(R Z294 u69 69),Z3690,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1070 85),Z5170,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1799,(R Z6086 u116 116),Z1799,Z1799⟩,⟨Z2797,Z7376,Z2797,Z2797⟩⟩,⟨⟨Z560,(R Z4738 u8 8),Z560,Z560⟩,⟨Z1223,(R Z5379 u36 36),Z1223,Z1223⟩,⟨Z2170,(R Z6614 u116 116),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7510 u55 55) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z717,(R Z4872 u8 8),Z717,Z717⟩,⟨(R u27 Z1403 27),Z5591,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2387,Z6824,Z2387,Z2387⟩,⟨Z3247,(R (R Z7774 u55 55) u119 119),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z916,Z5029,Z916,Z916⟩,⟨(R u91 Z1590 91),Z5832,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2644 u116 116),Z7011,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3752,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1109,Z5261,Z1109,Z1109⟩,⟨(R (R u37 Z1888 37) u38 38),Z6304,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2879,Z7405,Z2879,Z2879⟩⟩,⟨⟨Z621,(R Z4765 u8 8),Z621,Z621⟩,⟨Z1248,Z5401,Z1248,Z1248⟩,⟨(R u44 Z2235 44),(R (R (R Z6696 u55 55) u116 116) u119 119),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3112 57),Z7552,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z760,(R Z4899 u8 8),Z760,Z760⟩,⟨Z1476,Z5635,Z1476,Z1476⟩,⟨Z2431,Z6857,Z2431,Z2431⟩,⟨Z3274,Z7803,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z964 91),Z5052,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1641,Z5870,Z1641,Z1641⟩,⟨(R Z2673 u36 36),Z7296,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z396,Z3816,Z396,Z396⟩,⟨(R u85 Z1130 85),Z5324,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6370,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2933 121),Z7455,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4798 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1329,Z5435,Z1329,Z1329⟩,⟨(R u101 Z2310 101),(R Z6727 u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3173,Z7662,Z3173,Z3173⟩⟩,⟨⟨(R Z798 u8 8),(R Z4927 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1510,Z5718,Z1510,Z1510⟩,⟨(R u44 Z2447 44),(R (R Z6881 u55 55) u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3295,(R (R Z7835 u55 55) u119 119),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,⟨Z1005,Z5123,Z1005,Z1005⟩,⟨Z1658,(R (R Z6021 u55 55) u119 119),Z1658,Z1658⟩,⟨Z2768,(R (R Z7341 u55 55) u119 119),Z2768,Z2768⟩⟩,⟨⟨(R u10 Z480 10),Z3880,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1175 85),Z5359,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2093 121),Z6522,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2950 57),Z7478,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z685,(R (R Z4849 u8 8) u36 36),Z685,Z685⟩,⟨(R u91 Z1384 91),Z5478,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2356,Z6787,Z2356,Z2356⟩,⟨Z3200,Z7699,Z3200,Z3200⟩⟩,⟨⟨Z815,Z4951,Z815,Z815⟩,⟨Z1533,Z5749,Z1533,Z1533⟩,⟨Z2476,Z6941,Z2476,Z2476⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5005,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1558 27),Z5792,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2577 98),Z6983,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3696,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1079 85),Z5176,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1814 u97 97),(R (R Z6094 u55 55) u119 119),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R Z2804 u102 102),(R Z7388 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4742 u8 8),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1227 u8 8),Z5383,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2209,Z6619,Z2209,Z2209⟩,⟨(R u44 Z3069 44),(R (R Z7520 u55 55) u119 119),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z721,(R Z4879 u8 8),Z721,Z721⟩,⟨(R u91 Z1423 91),Z5601,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2401,Z6830,Z2401,Z2401⟩,⟨(R Z3262 u119 119),Z7784,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3475,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z925,Z5034,Z925,Z925⟩,⟨(R u91 Z1597 91),Z5841,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z7015,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z382 71),Z3757,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1113,Z5282,Z1113,Z1113⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z6318,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2905,Z7410,Z2905,Z2905⟩⟩,⟨⟨Z643,(R Z4786 u8 8),Z643,Z643⟩,⟨Z1253,Z5405,Z1253,Z1253⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z6704 u55 55) u119 119),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z3132 121),(R (R (R Z7562 u55 55) u116 116) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u71 Z768 71),(R Z4903 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u85 Z1493 85),Z5649,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,(R (R Z6861 u55 55) u119 119),Z2435,Z2435⟩,⟨Z3278,Z7807,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z149,Z3570,Z149,Z149⟩,⟨(R u91 Z973 91),Z5077,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1646,Z5970,Z1646,Z1646⟩,⟨(R (R Z2722 u21 21) u55 55),(R (R Z7305 u55 55) u119 119),(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨Z406,Z3837,Z406,Z406⟩,⟨Z1134,Z5341,Z1134,Z1134⟩,⟨(R (R Z2036 u8 8) u36 36),(R (R Z6396 u55 55) u119 119),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2937 121),(R (R Z7459 u55 55) u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R (R Z4803 u8 8) u36 36),Z673,Z673⟩,⟨(R Z1354 u74 74),Z5443,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2317 101),Z6765,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,Z7673,Z3180,Z3180⟩⟩,⟨⟨(R Z803 u8 8),Z4939,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1514,Z5728,Z1514,Z1514⟩,⟨Z2451,Z6920,Z2451,Z2451⟩,⟨Z3302,(R Z7839 u116 116),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z191,Z3617,Z191,Z191⟩,⟨Z1021,Z5134,Z1021,Z1021⟩,⟨(R u98 Z1753 98),Z6026,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2777 u38 38),(R (R Z7351 u55 55) u119 119),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u10 Z485 10),Z3886,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u71 Z1182 71),Z5365,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2106 121),Z6572,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),Z7482,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4855 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1389 91),Z5487,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2362,Z6794,Z2362,Z2362⟩,⟨Z3204,(R (R Z7703 u55 55) u119 119),Z3204,Z3204⟩⟩,⟨⟨Z819,(R Z4956 u36 36),Z819,Z819⟩,⟨Z1537,(R Z5757 u36 36),Z1537,Z1537⟩,⟨(R Z2483 u108 108),Z6945,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨Z35,Z3420,Z35,Z35⟩,⟨Z901,(R Z5016 u36 36),Z901,Z901⟩,⟨(R u27 Z1565 27),Z5807,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2587 98),Z7001,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u71 Z335 71),Z3729,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5190,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u98 Z1848 98),Z6248,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2871,(R (R (R Z7393 u55 55) u116 116) u119 119),Z2871,Z2871⟩⟩,⟨⟨Z596,(R Z4747 u8 8),Z596,Z596⟩,⟨Z1235,Z5391,Z1235,Z1235⟩,⟨(R Z2220 u108 108),Z6625,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7536,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z728,(R Z4886 u8 8),Z728,Z728⟩,⟨(R u91 Z1427 91),(R Z5613 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2412,(R (R Z6837 u55 55) u119 119),Z2412,Z2412⟩,⟨Z3266,Z7788,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,Z5039,Z932,Z932⟩,⟨Z1621,Z5850,Z1621,Z1621⟩,⟨Z2656,(R Z7027 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z386 71),Z3795,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R u85 Z1122 85),Z5307,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1969 37),Z6330,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2909 u119 119),(R Z7430 u116 116),(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z654,(R Z4790 u8 8),Z654,Z654⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5412,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6716,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3142 121),(R (R Z7641 u55 55) u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z778,Z4907,Z778,Z778⟩,⟨Z1502,Z5661,Z1502,Z1502⟩,⟨Z2439,Z6871,Z2439,Z2439⟩,⟨Z3282,Z7811,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3591,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z982 91),Z5085,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,Z5994,Z1650,Z1650⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7317,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1138,Z5347,Z1138,Z1138⟩,⟨Z2056,Z6464,Z2056,Z2056⟩,⟨(R u121 Z2941 121),(R Z7464 u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4810 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R Z1358 u74 74),Z5457,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2329,Z6771,Z2329,Z2329⟩,⟨Z3186,(R Z7678 u116 116),Z3186,Z3186⟩⟩,⟨⟨Z807,Z4943,Z807,Z807⟩,⟨Z1518,Z5734,Z1518,Z1518⟩,⟨Z2455,Z6926,Z2455,Z2455⟩,⟨Z3306,(R (R (R Z7844 u55 55) u116 116) u119 119),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1032,Z5144,Z1032,Z1032⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6058,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2781,Z7367,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z544 91),Z4657,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1202,Z5369,Z1202,Z1202⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6592,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2979 121),Z7487,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z700,(R (R Z4860 u8 8) u36 36),Z700,Z700⟩,⟨(R u91 Z1393 91),Z5494,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2371,Z6800,Z2371,Z2371⟩,⟨Z3208,(R (R Z7725 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z823,Z4962,Z823,Z823⟩,⟨Z1541,(R Z5765 u36 36),Z1541,Z1541⟩,⟨(R u57 Z2503 57),Z6951,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35970 ok35970)
