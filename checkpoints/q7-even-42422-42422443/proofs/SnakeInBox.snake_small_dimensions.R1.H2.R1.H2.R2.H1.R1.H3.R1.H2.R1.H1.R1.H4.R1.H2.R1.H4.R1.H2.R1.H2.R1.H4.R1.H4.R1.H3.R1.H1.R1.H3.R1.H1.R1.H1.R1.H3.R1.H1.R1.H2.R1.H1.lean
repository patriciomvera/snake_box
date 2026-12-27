import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870334929666092) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 105564793733166) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 130852622024736) (lf 14430150867) (lf 14430150867)) (lf 9298276040562678857908)) (node (node (lf 3288457229) (lf 1144037459983581280) (lf 3288457229) (lf 3288457229)) (node (lf 1515687) (lf 9298194964217533874272) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 127558113624156) (lf 14698569883) (lf 14698569883)) (lf 140204578824383)) (node (node (lf 18143888236565) (lf 1026916379263352860) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787683500) (lf 9445525676248111906828) (lf 864795044787683500) (lf 864795044787683500)) (lf 15504023779) (lf 3473717)) (node (node (lf 105563922088088) (lf 8412724190796216795166) (lf 105563922088088) (lf 105563922088088)) (node (lf 12027664488512367419398) (lf 90169885884436) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16040960235) (lf 3375485))) (node (node (node (lf 1597603) (lf 1026927929504596020) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 8412670162993851039802) (lf 131403519221903) (lf 131403519221903)) (node (lf 134154714497172) (lf 120957285662756) (lf 134154714497172) (lf 134154714497172)) (lf 17114833147)) (node (node (lf 46732801155093) (lf 1144050657881211000) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 8117206980551277395980) (lf 16711622837) (lf 16711622837)) (lf 139103322218701) (lf 70926889394241)) (node (node (lf 33537050976269) (lf 1135009369000722460) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575599) (lf 9445723834631716569100) (lf 12953575599) (lf 12953575599)) (lf 130307766132901) (lf 3293509)) (node (node (lf 29140078370853) (lf 954865381221548072) (lf 29140078370853) (lf 29140078370853)) (node (lf 647245) (lf 8560280123490093989908) (lf 647245) (lf 647245)) (lf 130307497500845) (lf 878307490654584856))) (node (node (node (lf 11208351879) (lf 1008913531800387648) (lf 11208351879) (lf 11208351879)) (node (lf 3288703017) (lf 8265105225299742343240) (lf 3288703017) (lf 3288703017)) (node (lf 6510272585) (lf 127555966140476) (lf 6510272585) (lf 6510272585)) (lf 114852675792889672658419772)) (node (node (lf 2080579607) (lf 900806791724777500) (lf 2080579607) (lf 2080579607)) (node (lf 137451571470490) (lf 8117261023746805940236) (lf 137451571470490) (lf 137451571470490)) (lf 140202833862871) (lf 1157564759124213952)) (node (node (lf 105014166282383) (lf 1008923970718318620) (lf 105014166282383) (lf 105014166282383)) (node (lf 96718788228421268019740704) (lf 90169483231246) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 131407143526599) (lf 3277149)) (node (node (lf 125356406571173) (lf 16643981352) (lf 125356406571173) (lf 125356406571173)) (node (lf 1794243) (lf 108861986488346) (lf 1794243) (lf 1794243)) (lf 1144045712696787118) (lf 116557561364508))) (node (node (node (lf 1155085) (lf 1117009265149542484) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 9298167936022699835476) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792315561036808216) (lf 129754184122416) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 139104664395965)) (node (node (lf 10805780629) (lf 783720896249823260) (lf 10805780629) (lf 10805780629)) (node (lf 35738221912093) (lf 8707601870102859120652) (lf 35738221912093) (lf 35738221912093)) (lf 8657838175) (lf 3227925)) (node (node (lf 35736342749209) (lf 1135043453861691420) (lf 35736342749209) (lf 35736342749209)) (node (lf 7121298999747529801888) (lf 140747018862606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 57731139051561) (lf 3244397)) (node (node (lf 33538393350181) (lf 9150485875051465343020) (lf 33538393350181) (lf 33538393350181)) (node (lf 129757137707148) (lf 1310752) (lf 129757137707148) (lf 129757137707148)) (lf 8389566565) (lf 1008913529518686238)))) (node (node (node (node (lf 286727) (lf 1026927928967725100) (lf 286727) (lf 286727)) (node (lf 846773498580074636) (lf 136351119769646) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134419) (lf 8707854082677108604960) (lf 14430134419) (lf 14430134419)) (lf 141303956283625)) (node (node (lf 1204243) (lf 1135032463510175844) (lf 1204243) (lf 1204243)) (node (lf 1368215) (lf 9298276029010826690656) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 127558247841886) (lf 68725987057749) (lf 68725987057749)) (lf 1153061709118423230)) (node (node (lf 15944730714125) (lf 837768490630152220) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135011022429913260) (lf 8560181039900245147660) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1876069) (lf 3440955)) (node (node (lf 1008911880453079192) (lf 139648580960286) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127007083520135) (lf 1212436) (lf 127007083520135) (lf 127007083520135)) (lf 16846282987) (lf 3473789))) (node (node (node (lf 106501) (lf 1135014320561684532) (lf 106501) (lf 106501)) (node (lf 1071961176731410598) (lf 136351925076026) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054855) (lf 130852890460196) (lf 6376054855) (lf 6376054855)) (lf 17114816747)) (node (node (lf 83418980840616371656237074) (lf 102264782405656) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1116998273120764056) (lf 81373255860236) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1135030266232520908) (lf 141304359002361)) (node (node (lf 1302559) (lf 954873077803057180) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 5682263785514463297550) (lf 12819325087) (lf 12819325087)) (lf 1062977070778040484) (lf 3227975)) (node (node (lf 88255274414894044227608610) (lf 963886874261880872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 647179) (lf 6936696432321592819738) (lf 647179) (lf 647179)) (lf 1067481769849749676) (lf 13087473688))) (node (node (node (lf 13490135175) (lf 1116999922857476160) (lf 13490135175) (lf 13490135175)) (node (lf 105564995961004) (lf 123158724870216) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839069209) (lf 1802332) (lf 5839069209) (lf 5839069209)) (lf 141304224768189)) (node (node (lf 10268893319) (lf 1026907583170199580) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026797) (lf 87970325725196) (lf 35738222026797) (lf 35738222026797)) (lf 122610245099679) (lf 3318163)) (node (node (lf 105014032031887) (lf 15033171996) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691323553) (lf 96766553096206) (lf 106115691323553) (lf 106115691323553)) (lf 1071984270166999206) (lf 3211615)) (node (node (lf 11745419427) (lf 95669054717996) (lf 11745419427) (lf 11745419427)) (node (lf 1925259) (lf 129752707727386) (lf 1925259) (lf 1925259)) (lf 2056437) (lf 123154631229468))) (node (node (node (lf 13691363466) (lf 1144030866671910996) (lf 13691363466) (lf 13691363466)) (node (lf 134702859460773) (lf 136353669906516) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 8781641067768174051376) (lf 6376104027) (lf 6376104027)) (lf 9445872513899808129212)) (node (node (lf 828750302635278484) (lf 900814488306286620) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570810909) (lf 1146892) (lf 68723570810909) (lf 68723570810909)) (lf 6510321697) (lf 3195163)) (node (node (lf 2214830105) (lf 954849988058611742) (lf 2214830105) (lf 2214830105)) (node (lf 9445602264933327044768) (lf 5903651739295679725588) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136904835916005) (lf 3309935)) (node (node (lf 59927477755949) (lf 9298113870836938735660) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302181903) (lf 130852622024736) (lf 5302181903) (lf 5302181903)) (lf 7852564533) (lf 107214463729704)))) (node (node (node (node (lf 1204359) (lf 1135001673426501676) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 102266661453876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 761941) (lf 1343524) (lf 761941) (lf 761941)) (lf 140754200461496)) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 136354877866086) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726983244) (lf 129757942218856) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 70927023841401)) (node (node (lf 51129237069837) (lf 1144013269854748700) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592303) (lf 127552744914956) (lf 4362592303) (lf 4362592303)) (lf 7047258149) (lf 3375425)) (node (node (lf 6644080675) (lf 837765192095219752) (lf 6644080675) (lf 6644080675)) (node (lf 8486466154191170060422) (lf 8560136008302017871892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13429720636300764741676) (lf 3441023))) (node (node (node (lf 1105927) (lf 963877535123947578) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 123158187999296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122060220809414) (lf 108863462883376) (lf 122060220809414) (lf 122060220809414)) (lf 16846119099)) (node (node (lf 99516071190675) (lf 7896161310237346398232) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414197357364863002) (lf 8117234002149041668108) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 69825498701911) (lf 141304358969537)) (node (node (lf 52228882915351) (lf 1117002666804314140) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 84671925010446) (lf 17114325151) (lf 17114325151)) (lf 1892455) (lf 3260747)) (node (node (lf 99517413499043) (lf 1135023662652096552) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679555) (lf 8560009910810986151962) (lf 1679555) (lf 1679555)) (lf 1957999) (lf 9328459804))) (node (node (node (lf 13423018118) (lf 13422911560) (lf 13423018118) (lf 13423018118)) (node (lf 12886352046) (lf 136352864600136) (lf 12886352046) (lf 12886352046)) (node (lf 6510256153) (lf 1949806) (lf 6510256153) (lf 6510256153)) (lf 141304224719085)) (node (node (lf 10671546503) (lf 94560953106460) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504349) (lf 8117288045344570212364) (lf 33539064504349) (lf 33539064504349)) (lf 9371954918371161194654) (lf 3178765)) (node (node (lf 7010483411371519295630) (lf 15301640220) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557171361) (lf 8117414147233648443406) (lf 106115557171361) (lf 106115557171361)) (lf 1908841) (lf 3375461)) (node (node (lf 15503515783) (lf 7084360466799689891884) (lf 15503515783) (lf 15503515783)) (node (lf 893005) (lf 8707854079378573721626) (lf 893005) (lf 893005)) (lf 2056403) (lf 136348770959388))) (node (node (node (lf 3154370575) (lf 1135024766928781398) (lf 3154370575) (lf 3154370575)) (node (lf 1098981675520925860) (lf 9150593984532266614870) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087579) (lf 120959567364166) (lf 6376087579) (lf 6376087579)) (lf 70927023726687)) (node (node (lf 85232590957988797898440714) (lf 11543085084) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187757) (lf 140746884644876) (lf 106115557187757) (lf 106115557187757)) (lf 141302345490593) (lf 3195173)) (node (node (lf 6509830169) (lf 8264916051025648255006) (lf 6509830169) (lf 6509830169)) (node (lf 1859779) (lf 84672327663636) (lf 1859779) (lf 1859779)) (lf 136355080093924) (lf 3375481)) (node (node (lf 59926403915789) (lf 9298167914032467279916) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 8117414157129253093408) (lf 14966972615) (lf 14966972615)) (lf 16712114389) (lf 125357412614184)))) (node (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 138550545711156) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785941) (lf 96768029491236) (lf 121510330785941) (lf 121510330785941)) (lf 8523849851)) (node (node (lf 945840594210685075) (lf 17047249022) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3825541145) (lf 139654889193596) (lf 3825541145) (lf 3825541145)) (node (lf 105181121531399715324264476) (lf 9445732885811436437596) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 70927023808577)) (node (node (lf 51129505521685) (lf 1008908577555300380) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341791) (lf 8191345237617185357836) (lf 4228341791) (lf 4228341791)) (lf 130307766132963) (lf 3178821)) (node (node (lf 124255955353763) (lf 11677319208) (lf 124255955353763) (lf 124255955353763)) (node (lf 7047028807) (lf 127553281785876) (lf 7047028807) (lf 7047028807)) (lf 139104127639781) (lf 107212584484888))) (node (node (node (lf 1237127) (lf 1135009370007896122) (lf 1237127) (lf 1237127)) (node (lf 35737416622121) (lf 139650862661696) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917328870719638) (lf 140749300564016) (lf 999917328870719638) (lf 999917328870719638)) (lf 70926889492573)) (node (node (lf 116558434312338) (lf 9150548914451132366872) (lf 116558434312338) (lf 116558434312338)) (node (lf 138001528610971) (lf 84671790792716) (lf 138001528610971) (lf 138001528610971)) (lf 69825364418591) (lf 141304224555201)) (node (node (lf 105014166282395) (lf 14227767324) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567457) (lf 8117288046444081840142) (lf 70922862567457) (lf 70922862567457)) (lf 128108608643239) (lf 3277145)) (node (node (lf 98967590576290) (lf 1117015860944044072) (lf 98967590576290) (lf 98967590576290)) (node (lf 1695939) (lf 1261594) (lf 1695939) (lf 1695939)) (lf 140203773452463) (lf 102263909990428))) (node (node (node (lf 221195) (lf 963886881576763476) (lf 221195) (lf 221195)) (node (lf 33538661720085) (lf 9150548947436481200212) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510157849) (lf 108863462883376) (lf 6510157849) (lf 6510157849)) (lf 141304224653501)) (node (node (lf 1253401) (lf 123151745089564) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 9445453618654073847820) (lf 68723570860061) (lf 68723570860061)) (lf 1843297) (lf 3326221)) (node (node (lf 8191210140627843072142) (lf 15435874332) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115288670369) (lf 122055320911886) (lf 106115288670369) (lf 106115288670369)) (lf 66527500754985) (lf 3211625)) (node (node (lf 10920940896786378440740) (lf 7822320301741961707564) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7315496973) (lf 8560027928508030550048) (lf 7315496973) (lf 7315496973)) (lf 8389599349) (lf 139651063988252))) (node (node (node (lf 927837190347636870) (lf 1117015862219309152) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 466983) (lf 125359358771296) (lf 466983) (lf 466983)) (node (lf 14832853147) (lf 130855172161606) (lf 14832853147) (lf 14832853147)) (lf 141304358887647)) (node (node (lf 981871590588432522) (lf 837765192095219740) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139100906021037) (lf 8191147079233580695564) (lf 139100906021037) (lf 139100906021037)) (lf 1153045214564941984) (lf 3457321)) (node (node (lf 106113677910169) (lf 8265096195010743402526) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221259950292996) (lf 7305631310497920057364) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 1925227) (lf 3473785)) (node (node (lf 130304007577765) (lf 136350985551916) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972559) (lf 120957017227296) (lf 14966972559) (lf 14966972559)) (lf 16980549813) (lf 878300894926897196))))) (node (node (node (node (node (lf 155653) (lf 963877534184423468) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 116559910174766) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 140748226822176) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 3288604687) (lf 1144037463741677664) (lf 3288604687) (lf 3288604687)) (node (lf 1515671) (lf 136354475212896) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 129757136912476) (lf 16846119067) (lf 16846119067)) (lf 140203773386943)) (node (node (lf 18143888236557) (lf 11677319196) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401697964) (lf 8117414146134136815628) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15369789603) (lf 3359031)) (node (node (lf 123156108132504) (lf 9298167906335885885470) (lf 123156108132504) (lf 123156108132504)) (node (lf 12027736546106405347334) (lf 90169885884436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15906726115) (lf 3391869))) (node (node (node (lf 873787397950750854) (lf 12080734260) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 131403384938639) (lf 116560715481146) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 122056797306916) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599019)) (node (node (lf 46732801187861) (lf 1144052853146370172) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 8559928838321111941132) (lf 12953526425) (lf 12953526425)) (lf 9298167940976811344076) (lf 70926620958785)) (node (node (lf 51129237020685) (lf 1008911876090232860) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953575583) (lf 9445732841830971326476) (lf 12953575583) (lf 12953575583)) (lf 134706081079461) (lf 3342661)) (node (node (lf 55528357437477) (lf 12885426216) (lf 55528357437477) (lf 55528357437477)) (node (lf 876621) (lf 9445723839029763080212) (lf 876621) (lf 876621)) (lf 139104127393965) (lf 954870333587488792))) (node (node (node (lf 13355835527) (lf 12886040640) (lf 13355835527) (lf 13355835527)) (node (lf 4362477613) (lf 117661166649416) (lf 4362477613) (lf 4362477613)) (node (lf 8120967255) (lf 129754989428796) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658288700)) (node (node (lf 5838725143) (lf 954849988058529820) (lf 5838725143) (lf 5838725143)) (node (lf 137451705688218) (lf 8559982881516640485388) (lf 137451705688218) (lf 137451705688218)) (lf 123710025162911) (lf 1157564758855778496)) (node (node (lf 122606352326799) (lf 1117010363385823260) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691421873) (lf 8117306060842591354894) (lf 106115691421873) (lf 106115691421873)) (lf 131407143526567) (lf 3293533)) (node (node (lf 1368103) (lf 16912449576) (lf 1368103) (lf 1368103)) (node (lf 1925315) (lf 120956614574106) (lf 1925315) (lf 1925315)) (lf 1144045712428351662) (lf 116561319460892))) (node (node (node (lf 3020136461) (lf 1117009268907638868) (lf 3020136461) (lf 3020136461)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900401952093700120) (lf 130853695766576) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 139104127525053)) (node (node (lf 101715631349909) (lf 810742494416699420) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311901) (lf 96766418878476) (lf 68723839311901) (lf 68723839311901)) (lf 6510338081) (lf 3277077)) (node (node (lf 53328528793625) (lf 1144050653250650140) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595545776) (lf 8191345238716696985614) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66527500509225) (lf 3260781)) (node (node (lf 26941055082509) (lf 8265096202707324796972) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 120957017227296) (lf 1695823) (lf 1695823)) (lf 8389566549) (lf 13087522846)))) (node (node (node (node (lf 286739) (lf 11543863340) (lf 286739) (lf 286739)) (node (lf 1062952877965025444) (lf 138550143057966) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698569875) (lf 8707908125872637149216) (lf 14698569875) (lf 14698569875)) (lf 141303956185273)) (node (node (lf 1812111379) (lf 15436177510) (lf 1812111379) (lf 1812111379)) (node (lf 104465954029718) (lf 126459138850916) (lf 104465954029718) (lf 104465954029718)) (node (lf 53332555767837) (lf 129757271130206) (lf 53332555767837) (lf 53332555767837)) (lf 1153061708313116862)) (node (node (lf 33537051025429) (lf 864790088797028380) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135012671898681516) (lf 9445624755439914237964) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7315693667) (lf 3522875)) (node (node (lf 123158188531864) (lf 1008900880973791272) (lf 123158188531864) (lf 123158188531864)) (node (lf 127008023044231) (lf 96766955749396) (lf 127008023044231) (lf 127008023044231)) (lf 1941613) (lf 3539325))) (node (node (node (lf 2483200005) (lf 1144021519816441908) (lf 2483200005) (lf 2483200005)) (node (lf 1071953480082833550) (lf 138550948364346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976631495) (lf 140748495257636) (lf 122609976631495) (lf 122609976631495)) (lf 17114816731)) (node (node (lf 83418980840614172431630340) (lf 7896107267041817853976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 67624059232283) (lf 6493920523659648335884) (lf 67624059232283) (lf 67624059232283)) (lf 1135028616763703500) (lf 141304359002337)) (node (node (lf 18144022454287) (lf 1008916274136809500) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325179) (lf 6936642382528994508814) (lf 17114325179) (lf 17114325179)) (lf 1099005867797004452) (lf 3260743)) (node (node (lf 88255274378863047984037892) (lf 1008922871206674472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876635) (lf 7305631313796454940698) (lf 876635) (lf 876635)) (lf 1135037413930401964) (lf 1116999920173121560))) (node (node (node (lf 1245318) (lf 1135012668542779456) (lf 1245318) (lf 1245318)) (node (lf 105564995961004) (lf 9150593976835685220424) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120885273) (lf 1818718) (lf 8120885273) (lf 8120885273)) (lf 139105067180253)) (node (node (lf 14429659287) (lf 10603446300) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 6493974566855176880140) (lf 35738222026781) (lf 35738222026781)) (lf 140202699579551) (lf 3326211)) (node (node (lf 122606218076303) (lf 1117015860944044060) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744817) (lf 1163278) (lf 141300197744817) (lf 141300197744817)) (lf 1044962122311188646) (lf 3244383)) (node (node (lf 15503515811) (lf 9150368781461153497132) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226382986) (lf 130852219371546) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2007267) (lf 123158389325852))) (node (node (node (lf 112161729912970) (lf 1008923977362178134) (lf 112161729912970) (lf 112161729912970)) (node (lf 134702859460757) (lf 138552693194836) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 8560289146082511536176) (lf 6241869851) (lf 6241869851)) (lf 9335178535360133824700)) (node (node (lf 1269787) (lf 954857684640038940) (lf 1269787) (lf 1269787)) (node (lf 68723570745373) (lf 120955675049996) (lf 68723570745373) (lf 68723570745373)) (lf 70925010313249) (lf 3244315)) (node (node (lf 4362346525) (lf 1008893184392364062) (lf 4362346525) (lf 4362346525)) (node (lf 9445602263833815416992) (lf 84672327663636) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 128108608659657) (lf 3482023)) (node (node (lf 59926672416781) (lf 8265105209906579554348) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 96767761055776) (lf 7449862223) (lf 7449862223)) (lf 7852433461) (lf 116557561364520)))) (node (node (node (node (lf 1335431) (lf 1144021519279570988) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 105565196386356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241820693) (lf 120957285662756) (lf 6241820693) (lf 6241820693)) (lf 136905574121656)) (node (node (lf 10403111059) (lf 16912572540) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 138553901154406) (lf 8120639541) (lf 8120639541)) (node (lf 105180088500219139439820828) (lf 130857453863016) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 70927023841377)) (node (node (lf 51131384569883) (lf 864793387331960860) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592287) (lf 129751768203276) (lf 4362592287) (lf 4362592287)) (lf 7852630117) (lf 3440961)) (node (node (lf 11208532131) (lf 954858784151683112) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 108861583835156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13429788191944845393964) (lf 3539327))) (node (node (node (lf 2617368583) (lf 1008913531397734458) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (node (lf 122060220809366) (lf 1441840) (lf 122060220809366) (lf 122060220809366)) (lf 9372081034554964132026)) (node (node (lf 117110136283283) (lf 8265096191712208519192) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 8559955859918876213260) (lf 105016045559963) (lf 105016045559963)) (lf 53332690001951) (lf 141304358772929)) (node (node (lf 52228882915343) (lf 1135017065582231580) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 6051252710184853962766) (lf 1581121) (lf 1581121)) (lf 61029942616135) (lf 3342667)) (node (node (lf 125905692565667) (lf 1008923970718318632) (lf 125905692565667) (lf 125905692565667)) (node (lf 1794253) (lf 8707583863400931000346) (lf 1794253) (lf 1794253)) (lf 69826438291503) (lf 13086556188))) (node (node (node (lf 1638552) (lf 13423370312) (lf 1638552) (lf 1638552)) (node (lf 12886352044) (lf 138551887888456) (lf 12886352044) (lf 12886352044)) (node (lf 8120868937) (lf 2097280) (lf 8120868937) (lf 8120868937)) (lf 141304224719069)) (node (node (lf 14429708439) (lf 95660598951964) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 8191075021639542636556) (lf 68723570860085) (lf 68723570860085)) (lf 9371954918371161129118) (lf 3244301)) (node (node (lf 8191075032088930599054) (lf 1117018059967332380) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557105825) (lf 108861181181966) (lf 106115557105825) (lf 106115557105825)) (lf 66527500755045) (lf 3457381)) (node (node (lf 1035923583015338118) (lf 7084387488397454164012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 630797) (lf 8707908122574102265882) (lf 630797) (lf 630797)) (lf 1859795) (lf 136352529055772))) (node (node (node (lf 81605370723245044522893318) (lf 1144031966183538774) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1098981675520925844) (lf 9298167937122211463254) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14967087323) (lf 122059079008326) (lf 14967087323) (lf 14967087323)) (lf 14093889002893577404478)) (node (node (lf 102815008776339) (lf 1116987273641295900) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472891) (lf 7305703363693911605260) (lf 139101174472891) (lf 139101174472891)) (lf 141302345474209) (lf 3227941)) (node (node (lf 53330676293657) (lf 9371720695450234617886) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778691657) (lf 8117261028144852451348) (lf 6778691657) (lf 6778691657)) (lf 128108541542600) (lf 3408249)) (node (node (lf 59927477723149) (lf 9371954890327439704108) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040714439) (lf 8560136014899087638560) (lf 16040714439) (lf 16040714439)) (lf 16712114357) (lf 1138728)))) (node (node (node (node (lf 1597579) (lf 837768496066019380) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 139650057355316) (lf 131403519221927) (lf 131403519221927)) (node (lf 134705007206549) (lf 8117360116132747804708) (lf 134705007206549) (lf 134705007206549)) (lf 8389615707)) (node (node (lf 1220629) (lf 1135043454868357240) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 5682236762817187397644) (lf 8120639529) (lf 8120639529)) (node (lf 123709890978005) (lf 8707908158857985982556) (lf 123709890978005) (lf 123709890978005)) (lf 70927023611969)) (node (node (lf 33537319477261) (lf 1026922976333217820) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341883) (lf 8560280119092047478796) (lf 8523341883) (lf 8523341883)) (lf 128108474425509) (lf 3195205)) (node (node (lf 1351717) (lf 1116988373152940072) (lf 1351717) (lf 1351717)) (node (lf 860233) (lf 129752305074196) (lf 860233) (lf 860233)) (lf 139104127639725) (lf 711652313336627224))) (node (node (node (lf 1368199) (lf 1144021520219095098) (lf 1368199) (lf 1368199)) (node (lf 3288719401) (lf 8486457146985404858440) (lf 3288719401) (lf 3288719401)) (node (lf 6510272597) (lf 108864268189756) (lf 6510272597) (lf 6510272597)) (lf 70926889492541)) (node (node (lf 954862087250813074) (lf 9150593950447406153752) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104466222637210) (lf 6493947545257412608012) (lf 104466222637210) (lf 104466222637210)) (lf 105784551419033653416149022) (lf 141303956119745)) (node (node (lf 122606352326811) (lf 1117009263874179100) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862469153) (lf 8191075022739054264334) (lf 70922862469153) (lf 70922862469153)) (lf 131407277777095) (lf 3178845)) (node (node (lf 125355869642914) (lf 1135030259721961512) (lf 125355869642914) (lf 125355869642914)) (node (lf 1794255) (lf 96767358402586) (lf 1794255) (lf 1794255)) (lf 1144045712696983758) (lf 107214866432028))) (node (node (node (lf 1155211) (lf 1008922874092453972) (lf 1155211) (lf 1155211)) (node (lf 11363716799950966136868) (lf 8412724220483030745172) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8120967193) (lf 120958090969136) (lf 8120967193) (lf 8120967193)) (lf 141304224522429)) (node (node (lf 2214797333) (lf 125351036780572) (lf 2214797333) (lf 2214797333)) (node (lf 35738221977645) (lf 90169349013516) (lf 35738221977645) (lf 35738221977645)) (lf 6510338141) (lf 3162383)) (node (node (lf 8191210140077751713934) (lf 16643981340) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 127552879132686) (lf 141300197695665) (lf 141300197695665)) (lf 57731273269289) (lf 3309929)) (node (node (lf 10920940896786848227366) (lf 8265042159511796252716) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 15906611405) (lf 8707601881097975398432) (lf 15906611405) (lf 15906611405)) (lf 8121131109) (lf 864777999202385950))) (node (node (node (lf 927837191354310794) (lf 1117015865977405536) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 516135) (lf 9150612004428334268512) (lf 516135) (lf 516135)) (node (lf 14967070931) (lf 140750776959046) (lf 14967070931) (lf 14967070931)) (lf 141304358887615)) (node (node (lf 981886983952621706) (lf 900815587817930780) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115557138605) (lf 8560081960708442816524) (lf 106115557138605) (lf 106115557138605)) (lf 140752589668512) (lf 3522857)) (node (node (lf 123705863954585) (lf 8412670147600688250910) (lf 123705863954585) (lf 123705863954585)) (node (lf 1459221260487163908) (lf 87970862596116) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 7449976939) (lf 3539321)) (node (node (lf 103915728511117) (lf 139649520484396) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714383) (lf 122056528871456) (lf 16040714383) (lf 16040714383)) (lf 16443547861) (lf 837764098019508268))))) (node (node (node (node (node (lf 286725) (lf 1008900883859898412) (lf 286725) (lf 286725)) (node (lf 130303739076749) (lf 123156980039726) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8191345248612301635616) (lf 14295916691) (lf 14295916691)) (lf 8658034793)) (node (node (lf 3288604685) (lf 15301959780) (lf 3288604685) (lf 3288604685)) (node (lf 1564839) (lf 138553498501216) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 130856648556636) (lf 1810525) (lf 1810525)) (lf 1153061709118554334)) (node (node (lf 33537319477275) (lf 1116988373152940060) (lf 33537319477275) (lf 33537319477275)) (node (lf 1135012671898730676) (lf 8560136003903971360780) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 15504007331) (lf 3522871)) (node (node (lf 1008911880453079192) (lf 136350046027806) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127007486189767) (lf 8117306064141126238228) (lf 127007486189767) (lf 127007486189767)) (lf 16846266603) (lf 3416479))) (node (node (node (lf 1409392645) (lf 13087703092) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 9150539925943575281722) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283796) (lf 127554355527716) (lf 134155184283796) (lf 134155184283796)) (lf 16980599003)) (node (node (lf 83417800140907063963435012) (lf 1144052856904466556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711688377) (lf 5682263784414951669772) (lf 16711688377) (lf 16711688377)) (lf 1008927827197329612) (lf 14167680482238421270592)) (node (node (lf 51131384569877) (lf 12885426204) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114341567) (lf 8707908114877520871436) (lf 17114341567) (lf 17114341567)) (lf 1099008067021611234) (lf 3162439)) (node (node (lf 55528894308389) (lf 954873077803057192) (lf 55528894308389) (lf 55528894308389)) (node (lf 745551) (lf 9445732846229017837588) (lf 745551) (lf 745551)) (lf 1135037413930598604) (lf 1008889888743620632))) (node (node (node (lf 13355901063) (lf 13087801408) (lf 13355901063) (lf 13355901063)) (node (lf 4362477609) (lf 9150548940839411433544) (lf 4362477609) (lf 4362477609)) (node (lf 6510272537) (lf 140750105870396) (lf 6510272537) (lf 6510272537)) (lf 141304224768237)) (node (node (lf 10268893331) (lf 963857187447488540) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 9445426597056309575692) (lf 1548349) (lf 1548349)) (lf 123710025097375) (lf 1157563659344150720)) (node (node (lf 122608365609119) (lf 1144031961552699420) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691421857) (lf 8560027918612425900046) (lf 106115691421857) (lf 106115691421857)) (lf 131407143297191) (lf 3342685)) (node (node (lf 3154452519) (lf 17046683688) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 122056126218266) (lf 1925339) (lf 1925339)) (lf 9372022478413690945710) (lf 117657073008668))) (node (node (node (lf 81000834017453136196747268) (lf 1135023663659057236) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101716973625493) (lf 9298185950421209350228) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900407449651839000) (lf 8191345257408394657840) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 9445872513900345131196)) (node (node (lf 12416393365) (lf 837764092583575580) (lf 12416393365) (lf 12416393365)) (node (lf 33538661785629) (lf 103363488743436) (lf 33538661785629) (lf 33538661785629)) (lf 70925010329633) (lf 3326229)) (node (node (lf 6509830175) (lf 1144052852273938460) (lf 6509830175) (lf 6509830175)) (node (lf 9445602264933595545760) (lf 9445723835731228196878) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13282196222757368004680) (lf 3309933)) (node (node (lf 59926672416805) (lf 8412670155297269645356) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 122056528871456) (lf 6375989319) (lf 6375989319)) (lf 8389566517) (lf 1144021518340046878)))) (node (node (node (node (lf 9518673074317735018500) (lf 13087637548) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1062946280693858444) (lf 139649654702126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8043744303020015894674) (lf 96768029491236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140754200461544)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 136354743648356) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 130856782774366) (lf 68725987057693) (lf 68725987057693)) (lf 1148555359906676926)) (node (node (lf 51129237069845) (lf 1008905279020367900) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564735) (lf 120955675049996) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 3309885)) (node (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 8117360107336654782484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 172037) (lf 864793392365174842) (lf 172037) (lf 172037)) (node (lf 1071961176731410574) (lf 109964048269376) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 118211661586583) (lf 8707854084876131860516) (lf 118211661586583) (lf 118211661586583)) (lf 17114816699)) (node (node (lf 83418980840616371454885892) (lf 8265042148516679974936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1414197357364871227) (lf 6936642381429482881036) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1135030266232471756) (lf 141304359002305)) (node (node (lf 52229017165851) (lf 1026930672914726940) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819226783) (lf 81373390077966) (lf 12819226783) (lf 12819226783)) (lf 1099008066820260004) (lf 3162443)) (node (node (lf 88255274414894044026257412) (lf 14227767336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328519692063703050) (lf 87971265249306) (lf 12175328519692063703050) (lf 12175328519692063703050)) (lf 9298226494919463764140) (lf 1135014318682636312))) (node (node (node (lf 13423018118) (lf 1144019867797536832) (lf 13423018118) (lf 13423018118)) (node (lf 11879694508) (lf 125357748158536) (lf 11879694508) (lf 11879694508)) (node (lf 6510256201) (lf 1900648) (lf 6510256201) (lf 6510256201)) (lf 139105067180221)) (node (node (lf 10671546515) (lf 1116979577059786780) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311931) (lf 6936696424625011425292) (lf 68723839311931) (lf 68723839311931)) (lf 9371954918371161194702) (lf 3547567)) (node (node (lf 122606218043535) (lf 1135030259721961500) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197744801) (lf 96766553096206) (lf 141300197744801) (lf 141300197744801)) (lf 1071984270166769830) (lf 3277151)) (node (node (lf 11745419399) (lf 9297942734051098345516) (lf 11745419399) (lf 11745419399)) (node (lf 1679437) (lf 140747824168986) (lf 1679437) (lf 1679437)) (lf 2007251) (lf 1138716))) (node (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 139652204838996) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087635) (lf 8781650074967428808752) (lf 6376087635) (lf 6376087635)) (lf 9445872510601273245884)) (node (node (lf 32437673631771) (lf 1008900880973791260) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899516968988) (lf 127552744914956) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 141302345490653) (lf 3326235)) (node (node (lf 6509830173) (lf 10603528222) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 6936669407425293664276) (lf 1630403) (lf 1630403)) (lf 136904835915977) (lf 3359091)) (node (node (lf 33538124849165) (lf 9371909854331165917228) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 8117360113933724549152) (lf 6375989263) (lf 6375989263)) (lf 16980582645) (lf 116561319460904)))) (node (node (node (node (lf 1597575) (lf 1008913530592428078) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 696341) (lf 127554355527716) (lf 696341) (lf 696341)) (lf 140754200363192)) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 138555109113976) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715726917660) (lf 140753058660456) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70927023841345)) (node (node (lf 18143888187405) (lf 900822184887795740) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523358271) (lf 130851279847436) (lf 8523358271) (lf 8523358271)) (lf 7315693605) (lf 3522881)) (node (node (lf 15235063971) (lf 1008901980485435432) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 120956211920916) (lf 1646665) (lf 1646665)) (lf 110016824868412175078228012) (lf 3211649))) (node (node (node (lf 4764852231) (lf 12483387450) (lf 4764852231) (lf 4764852231)) (node (lf 26941189365801) (lf 136352327729216) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211594469526) (lf 120958090969136) (lf 118211594469526) (lf 118211594469526)) (lf 2072701)) (node (node (lf 117110136316053) (lf 9150539907251877609496) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528627387) (lf 9445399575458545303564) (lf 138001528627387) (lf 138001528627387)) (lf 69825498701855) (lf 141304224751841)) (node (node (lf 88521357615255) (lf 1008922871206674460) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221944865) (lf 87970459942926) (lf 35738221944865) (lf 35738221944865)) (lf 13208337187768711561254) (lf 3211609)) (node (node (lf 125906229436579) (lf 1117010363385823272) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925325) (lf 90170288537626) (lf 1925325) (lf 1925325)) (lf 13503584176538449985582) (lf 94567328481308))) (node (node (node (lf 106507) (lf 1117002668079775816) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 139651399532616) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 129757136912476) (lf 8120868889) (lf 8120868889)) (lf 141304224719037)) (node (node (lf 14429642887) (lf 109955994943516) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 8560009903114404757516) (lf 33539064438813) (lf 33539064438813)) (lf 9371954918370892693662) (lf 3260685)) (node (node (lf 8191210140627843104918) (lf 1135032458745249820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197728433) (lf 9445624756539425865742) (lf 141300197728433) (lf 141300197728433)) (lf 57731273498665) (lf 3359079)) (node (node (lf 57727649128485) (lf 8265006130714777223212) (lf 57727649128485) (lf 57727649128485)) (node (lf 7315628109) (lf 90170691190816) (lf 7315628109) (lf 7315628109)) (lf 137455329886418) (lf 138547794247708))) (node (node (node (lf 783713206178758790) (lf 15033524320) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098979476296204436) (lf 125358687682646) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853203) (lf 127556637229126) (lf 14832853203) (lf 14832853203)) (lf 14093889002893577273406)) (node (node (lf 120409073901723) (lf 1135001672419213340) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399665325) (lf 96766418878476) (lf 103916399665325) (lf 103916399665325)) (lf 140752589668572) (lf 3309861)) (node (node (lf 6510092321) (lf 95668115193886) (lf 6510092321) (lf 6510092321)) (node (lf 1459221260487196744) (lf 9445426601454356086804) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 136355080093896) (lf 3424633)) (node (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893165199) (lf 108862389141536) (lf 13893165199) (lf 13893165199)) (lf 16980549861) (lf 1597480)))) (node (node (node (node (lf 1335443) (lf 954870335466537012) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 105565599039546) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184283858) (lf 8707655926492527198244) (lf 134155184283858) (lf 134155184283858)) (lf 8389615675)) (node (node (lf 29139004497941) (lf 1135043458626453624) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 78074720927756) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218715) (lf 9445777921807710224476) (lf 139103322218715) (lf 139103322218715)) (lf 70926889590881)) (node (node (lf 51129505521677) (lf 12482723868) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341855) (lf 8707854071681992327180) (lf 8523341855) (lf 8523341855)) (lf 130307497681061) (lf 3227973)) (node (node (lf 29140078338083) (lf 1135002771930857512) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012103) (lf 130851816718356) (lf 15638012103) (lf 15638012103)) (lf 139104127590605) (lf 878300893584719896))) (node (node (node (lf 1630343) (lf 954870336271843392) (lf 1630343) (lf 1630343)) (node (lf 4362477615) (lf 116561655005256) (lf 4362477615) (lf 4362477615)) (node (lf 8120885333) (lf 1540156) (lf 8120885333) (lf 8120885333)) (lf 70926889361469)) (node (node (lf 116560313360530) (lf 139648178307096) (lf 116560313360530) (lf 116560313360530)) (node (lf 137451705696443) (lf 6936669403027247153164) (lf 137451705696443) (lf 137451705696443)) (lf 105785658228184424664121374) (lf 1157564759124410592)) (node (node (lf 88521357582479) (lf 1135023662652096540) (lf 88521357582479) (lf 88521357582479)) (node (lf 96716463925156082222497824) (lf 8560009904213916385294) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 131407277777063) (lf 3195229)) (node (node (lf 125356406513826) (lf 15301640232) (lf 125356406513826) (lf 125356406513826)) (node (lf 1925327) (lf 8117414153830718210074) (lf 1925327) (lf 1925327)) (lf 1144045712696983726) (lf 105562444922908))) (node (node (node (lf 1171595) (lf 1008922877850550356) (lf 1171595) (lf 1171595)) (node (lf 11363716799950966136852) (lf 123159530176596) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8120770585) (lf 122057602613296) (lf 8120770585) (lf 8120770585)) (lf 139104664527069)) (node (node (lf 10268893333) (lf 327708) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977629) (lf 90169349013516) (lf 35738221977629) (lf 35738221977629)) (lf 70925010329693) (lf 3440913)) (node (node (lf 1318945) (lf 16912449564) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 129751902421006) (lf 141300197695649) (lf 141300197695649)) (lf 66527500738633) (lf 3539307)) (node (node (lf 10920940896786848227364) (lf 8412616112101741101100) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14832738445) (lf 96767761055776) (lf 14832738445) (lf 14832738445)) (lf 8121131093) (lf 954870333990141982))) (node (node (node (lf 7600842271574514024582) (lf 1135030260728823904) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1396149973103722518) (lf 9298185957018279116896) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16846151899) (lf 9445777909713082318918) (lf 16846151899) (lf 16846151899)) (lf 141304358756543)) (node (node (lf 981886983751221386) (lf 954858784151683100) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139101174472885) (lf 8707655913298387664908) (lf 139101174472885) (lf 139101174472885)) (lf 140752589652128) (lf 3375413)) (node (node (lf 123708011454623) (lf 116558836432926) (lf 123708011454623) (lf 123708011454623)) (node (lf 1459221260487196676) (lf 8117288049742616723476) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 8255299691) (lf 3187075)) (node (node (lf 130304812916909) (lf 9372062976718496792620) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071978770998018190) (lf 127554087092256) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443547829) (lf 878304193461829676))))) (node (node (node (node (node (lf 155655) (lf 1008913530458210348) (lf 155655) (lf 155655)) (node (lf 130304812884109) (lf 126455514972206) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 8560280130087163756576) (lf 14698602707) (lf 14698602707)) (lf 13872528070710125199416)) (node (node (lf 149536802865164) (lf 15302418532) (lf 149536802865164) (lf 149536802865164)) (node (lf 1564823) (lf 139653010145376) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 140752253354076) (lf 68725718605853) (lf 68725718605853)) (lf 1153061709118554302)) (node (node (lf 51129505521691) (lf 1135002771930857500) (lf 51129505521691) (lf 51129505521691)) (node (lf 1135012671898730668) (lf 108861046964236) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 8634112179769926238370) (lf 3359035)) (node (node (lf 123158188531870) (lf 138549069316126) (lf 123158188531870) (lf 123158188531870)) (node (lf 127008023060679) (lf 103364025614356) (lf 127008023060679) (lf 127008023060679)) (lf 16040943843) (lf 3441021))) (node (node (node (lf 2483134469) (lf 1116999922052169780) (lf 2483134469) (lf 2483134469)) (node (lf 855780697969049742) (lf 123157785346106) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 129753378816036) (lf 1761367) (lf 1761367)) (lf 16980598971)) (node (node (lf 83418980732527781374738436) (lf 10200776728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622809) (lf 5903624713299868942348) (lf 16711622809) (lf 16711622809)) (lf 1135030266232520916) (lf 14167680481138641207360)) (node (node (lf 51131384569869) (lf 1135012667535654940) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325103) (lf 9445777877827245113356) (lf 12819325103) (lf 12819325103)) (lf 9003074085041039229092) (lf 3211591)) (node (node (lf 55528894341157) (lf 13422362664) (lf 55528894341157) (lf 55528894341157)) (node (lf 876623) (lf 87971265249306) (lf 876623) (lf 876623)) (lf 1135037413930598572) (lf 1008913529116033048))) (node (node (node (lf 13356032135) (lf 1116998270033264704) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783085) (lf 8412724213885960978504) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885321) (lf 1622086) (lf 8120885321) (lf 8120885321)) (lf 141304224768221)) (node (node (lf 10671562903) (lf 1008893184392282140) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026805) (lf 6051252709085342334988) (lf 35738222026805) (lf 35738222026805)) (lf 140202833862815) (lf 3162371)) (node (node (lf 87421577519247) (lf 1026943867054456860) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744829) (lf 8707601871202370748430) (lf 141300197744829) (lf 141300197744829)) (lf 1071984270166999238) (lf 3162463)) (node (node (lf 6912548903) (lf 8264925065921484406828) (lf 6912548903) (lf 6912548903)) (node (lf 1794187) (lf 127553684439066) (lf 1794187) (lf 1794187)) (lf 1666398940121808978) (lf 117660831105052))) (node (node (node (lf 11543879818) (lf 1135023667417153620) (lf 11543879818) (lf 11543879818)) (node (lf 103915996881045) (lf 126458065109076) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 8560280138883256778800) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 12416458905) (lf 864785690750451740) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810925) (lf 108861046964236) (lf 68723570810925) (lf 68723570810925)) (lf 8657838173) (lf 3162395)) (node (node (lf 53330676293663) (lf 783713199668396062) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595480224) (lf 8707908115977032499214) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13282196222757233557544) (lf 3285391)) (node (node (lf 33538393350157) (lf 9150539918246993887276) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731143) (lf 127554087092256) (lf 7449731143) (lf 7449731143)) (lf 7852564565) (lf 107213926793256)))) (node (node (node (node (lf 1138823) (lf 1116987274916986924) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025420) (lf 7084387492795500675124) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 103365099356196) (lf 1744981) (lf 1744981)) (lf 1153058410180968632)) (node (node (lf 10403094675) (lf 16644137080) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 139653278580836) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 140752387571806) (lf 68725718556701) (lf 68725718556701)) (lf 2105473)) (node (node (lf 33537051025421) (lf 1135006070465789980) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592315) (lf 122055186694156) (lf 4362592315) (lf 4362592315)) (lf 59930430971941) (lf 3350935)) (node (node (lf 2617548835) (lf 1135001672419213352) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 8117414150532183326740) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13429788191944845590572) (lf 3383707))) (node (node (node (lf 303109) (lf 954870335869190202) (lf 303109) (lf 303109)) (node (lf 8781505959783715618958) (lf 116561118134336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 103365904662576) (lf 122609976533143) (lf 122609976533143)) (lf 16846250171)) (node (node (lf 83418980840616371656237060) (lf 9150485864056349065240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104751533025091610) (lf 81373255860236) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1826911) (lf 141304358969569)) (node (node (lf 17044242358287) (lf 13422362652) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 8117234003248553295886) (lf 17114325167) (lf 17114325167)) (lf 1099008067021611172) (lf 3195211)) (node (node (lf 88255274414894044227608580) (lf 1117009263874179112) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695949) (lf 8117288053041151606810) (lf 1695949) (lf 1695949)) (lf 1135037413527748780) (lf 107212987154460))) (node (node (node (lf 1638534) (lf 1144021520621748288) (lf 1638534) (lf 1638534)) (node (lf 105564995961004) (lf 126457259802696) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967253) (lf 1933420) (lf 8120967253) (lf 8120967253)) (lf 139105067049149)) (node (node (lf 14429642899) (lf 1144001175226662940) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 87970325725196) (lf 33539064504365) (lf 33539064504365)) (lf 8265145767599913156766) (lf 3383707)) (node (node (lf 122608365592719) (lf 1144037459110920220) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557171377) (lf 8560081961807954444302) (lf 106115557171377) (lf 106115557171377)) (lf 1071983720075411622) (lf 3318163)) (node (node (lf 15503581351) (lf 6862999537914772619308) (lf 15503581351) (lf 15503581351)) (node (lf 761933) (lf 8560280126788628873242) (lf 761933) (lf 761933)) (lf 2056419) (lf 1597468))) (node (node (node (lf 2080497671) (lf 1117010364661170262) (lf 2080497671) (lf 2080497671)) (node (lf 846777897163456660) (lf 9298276022413756923988) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8255168603) (lf 8560280145480326545468) (lf 8255168603) (lf 8255168603)) (lf 2089087)) (node (node (lf 85232590831888008332066826) (lf 1026915279751708700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557187765) (lf 129751768203276) (lf 106115557187765) (lf 106115557187765)) (lf 123710025212065) (lf 3277089)) (node (node (lf 4362346521) (lf 7895981169550786134046) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 7305604288900155785236) (lf 1728707) (lf 1728707)) (lf 136904835899593) (lf 3252619)) (node (node (lf 59927477723173) (lf 123156845821996) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731087) (lf 8560081971703559094304) (lf 7449731087) (lf 7449731087)) (lf 16712114405) (lf 123154631229480)))) (node (node (node (node (lf 1204363) (lf 11678081070) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 123157382692916) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820693) (lf 129753378816036) (lf 6241820693) (lf 6241820693)) (lf 2056315)) (node (node (lf 14161240211) (lf 17046790270) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 139654620758136) (lf 8120705081) (lf 8120705081)) (node (lf 105181121517887267174711324) (lf 140753461313646) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 70927023808609)) (node (node (lf 33537319477269) (lf 954865381221548060) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341807) (lf 140746884644876) (lf 4228341807) (lf 4228341807)) (lf 107598678076773038304280612) (lf 3547567)) (node (node (lf 15235080355) (lf 1026916379263352872) (lf 15235080355) (lf 15235080355)) (node (lf 598087) (lf 122055723565076) (lf 598087) (lf 598087)) (lf 13429788191944442740780) (lf 3277185))) (node (node (node (lf 1171591) (lf 13087752250) (lf 1171591) (lf 1171591)) (node (lf 3288719405) (lf 138551351017536) (lf 3288719405) (lf 3288719405)) (node (lf 122060220711062) (lf 129754184122416) (lf 122060220711062) (lf 122060220711062)) (lf 70926889607277)) (node (node (lf 98966248267922) (lf 8265105198911463276568) (lf 98966248267922) (lf 98966248267922)) (node (lf 138001394393243) (lf 5903651734897633214476) (lf 138001394393243) (lf 138001394393243)) (lf 52232909938719) (lf 141304224751809)) (node (node (lf 88521357615247) (lf 1026937269984591900) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862567473) (lf 87970459942926) (lf 70922862567473) (lf 70922862567473)) (lf 131407277777123) (lf 3227993)) (node (node (lf 125906229502117) (lf 15033172008) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679499) (lf 103364428267546) (lf 1679499) (lf 1679499)) (lf 131407411994799) (lf 107213926793244))) (node (node (node (lf 122891) (lf 1135017070347386952) (lf 122891) (lf 122891)) (node (lf 33538930286629) (lf 8265105231896812109908) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967241) (lf 140753058660456) (lf 8120967241) (lf 8120967241)) (lf 141304224653533)) (node (node (lf 7895918115861830975622) (lf 116553870016540) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 8707583855704349605900) (lf 68723570860077) (lf 68723570860077)) (lf 9371950412022486253726) (lf 3293453)) (node (node (lf 8191210140627843104910) (lf 1144039658134208540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197728417) (lf 120955809267726) (lf 141300197728417) (lf 141300197728417)) (lf 66527500755017) (lf 3178857)) (node (node (lf 10920940892388331929636) (lf 105564659515436) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6241755149) (lf 8117306070738196004896) (lf 6241755149) (lf 6241755149)) (lf 2007157) (lf 138551552344092))) (node (node (node (lf 927828394254614662) (lf 15033983072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319459988) (lf 139652339056726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16846135515) (lf 129755660517446) (lf 16846135515) (lf 16846135515)) (lf 141304358985967)) (node (node (lf 837756402512576650) (lf 1144008871808172060) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139100906021045) (lf 8117360102938608271372) (lf 139100906021045) (lf 139100906021045)) (lf 123709958095008) (lf 3424553)) (node (node (lf 87046201075363972919820312) (lf 98966650126366) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1459212463857270788) (lf 6936696429023057936404) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 136355080077512) (lf 3449251)) (node (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9445624766435030515744) (lf 16040845519) (lf 16040845519)) (lf 16980549845) (lf 136348770959400)))) (node (node (node (node (lf 1597587) (lf 1008913530995081268) (lf 1597587) (lf 1597587)) (node (lf 131404458762415) (lf 8265096210403906191418) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960574963860) (lf 108862657576996) (lf 120960574963860) (lf 120960574963860)) (lf 8523833403)) (node (node (lf 46731190542357) (lf 1144050654123114616) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 78074720927756) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 9445795937305731367006) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590849)) (node (node (lf 51131384602653) (lf 1116994970222805020) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575611) (lf 8781641047976964751372) (lf 12953575611) (lf 12953575611)) (lf 134706081112293) (lf 3260741)) (node (node (lf 55528894275619) (lf 1144009971319816232) (lf 55528894275619) (lf 55528894275619)) (node (lf 15570903238) (lf 140747421515796) (lf 15570903238) (lf 15570903238)) (lf 139104127590573) (lf 864774700667502616))) (node (node (node (lf 10134610055) (lf 1008911878976176192) (lf 10134610055) (lf 10134610055)) (node (lf 35737416605737) (lf 9150539933640156676168) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167513) (lf 122058407919676) (lf 5839167513) (lf 5839167513)) (lf 68726792364093)) (node (node (lf 116560313385109) (lf 86864103194652) (lf 116560313385109) (lf 116560313385109)) (node (lf 1126004373065261210) (lf 84671790792716) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 123710025195735) (lf 1157564759124410560)) (node (node (lf 122606352326807) (lf 1144030862041055260) (lf 122606352326807) (lf 122606352326807)) (node (lf 96718788228421268288241712) (lf 90169483231246) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 128108608413863) (lf 3244381)) (node (node (lf 1026919682631049378) (lf 15435874344) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1695883) (lf 8560136011600552755226) (lf 1695883) (lf 1695883)) (lf 1076488969238724782) (lf 107215269134364))) (node (node (node (lf 1269899) (lf 14228676692) (lf 1269899) (lf 1269899)) (node (lf 11363716797751741415444) (lf 9150593983432754987092) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691900407449786155080) (lf 127555160834096) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 139104664527037)) (node (node (lf 10805780631) (lf 138546786926620) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311925) (lf 8117306059743079727116) (lf 68723839311925) (lf 68723839311925)) (lf 53332690051105) (lf 3178773)) (node (node (lf 2214846493) (lf 17046683676) (lf 2214846493) (lf 2214846493)) (node (lf 141300197630113) (lf 130851414065166) (lf 141300197630113) (lf 141300197630113)) (lf 66527500738601) (lf 3178861)) (node (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 103364830920736) (lf 15906480269) (lf 15906480269)) (lf 8121131061) (lf 1008893187278503966))) (node (node (node (lf 2214715405) (lf 1135030264486920288) (lf 2214715405) (lf 2214715405)) (node (lf 1564857) (lf 126458870415456) (lf 1564857) (lf 1564857)) (node (lf 14967070875) (lf 122060555403356) (lf 14967070875) (lf 14967070875)) (lf 140204578824415)) (node (node (lf 8043618172539877081226) (lf 1008901980485435420) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472877) (lf 8781442889593360089100) (lf 139101174472877) (lf 139101174472877)) (lf 6913040483) (lf 3391797)) (node (node (lf 123708011454617) (lf 9150539910550412492830) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 8560009907512451268628) (lf 1630279) (lf 1630279)) (lf 13355992209000642732130) (lf 3219847)) (node (node (lf 130304007577741) (lf 98967723868206) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 129753110380576) (lf 5839167571) (lf 5839167571)) (lf 16443416757) (lf 954857688331354156))))))
set_option maxRecDepth 524288 in
private def p24064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35b45ab863f1b17164c3b187670e82362627484949a6b041408b811f178634d45ca4d83802606ea6c0c013037135be00880768ecb311c1f287651b0535360428b0c8ecb311c1d483e91afa0f8c1d383a117fe2fe459b81e90c7e01742c9803700ee04a40a58d4c8753311c3b28ce1075135b61f18d3687530fa46c38d6f09da0ea26a3c105157d1d966238d6d19c20fa46b78d87075335f402e83a707422ffc6018acf03d218ec2c987650e9e1b5c1d4810f02422eb46a38b7a87530ea41d0802900c935b66278d6d19c3016c6704d6d988e0fa46b78d6d1b0d35be1f28d829adb311c0f483a1074e35b42c98d6f07c6350c094814b1a9a35f60428ae89a9b2b3c5d6810f1a9935be1f38d809adb311c1f383e907ca0f8c31a8d7d07ba35bc6be8635188e0f9462583dd07ce0f8c6b68c509adf2d645af84731add35f66be8c469b03360458a4d7d87d235f46c3ca9f1b0b021459b4d7d8c6a0f946be8d83961e02145fd4d7d87ce08cc1f18d831afa2c526c1c3e704660f8c6be8d81810a30026bec6791af935fe27484929afb1b0435e82a506c2053c11284d3078a17026b6cd43029a35b26bdc28706c135e636086bd054a0d82370c76f0dc11b9e373877d0e3135de0748d75850208a26b9c03719b935c601b804e9adf350c33c84a31a4e13326b6c47309da19e42518d25099935ae2c485870ba935a60a1865480f7017403d4d678c6a2d262398b489acb06f4132828a9ac7022c0524d61960e02045a94d5f803e0f2a32ac4f10ca9357634184d29ab7039c0294d598cf217026abc5ed0cd5355631382bc9aa70dc42ea4d5185460d826a7c4dd092935361d483a507421d7c3b2877d0e9e1b9c36b80ef000601926a5c0e505153526070804c9a8f052c69d46d98e1e1b62377c7670ddd1cf63bf873c9a8b333c24a4d4388e619e427684d29a830f8c69c4d3f8bee199269bc05b1a6d34f602f8d3b811e33ca69cc05d1a6f00dc03b4d35811e11fc07c406987ba017403446558cf2134a324c6490caa1752699c5930e8713543a14d31869a0d741454caf995e164a697cd2f190e136c6474d2f89c2139c63f4d2d81ca014209ec13d02820a2a26ac74f0ec9134626a83bb09a1340e1de83c5099d228e0678432909b0cac681484b85ea09cc13882bb0362023c0114847908e228c42586911099228e34c869f1145224e449888e969313bc25447338e660eb241fc07116911fee3fd87b905ae1ed23fdc2d905d61fea3efc227039e16ea3d2c2a300951e7e1e383bf09a6059c2664173854e32fa0b3c05f00ba0c8c069815082c7058c41f87df0f49058e0b181670f3d058e0b98162841b16941064d2b81da0aba3c7c28304fe05423c6c78f0f191c6e3bf871a9a5303bc65886d09a4f034c692c40108691e6e36c870f0e451c1e3c7870682cf059c3cd47df82c205cc3ef4d23865a089a68bc06301da2a9212ecd1104b921d619785be8eef21d444786a3108510963bb8424912f21d434b8896967705940388b3a8eef345c3bb4d21824e2e4268fc1251581347631086849a370bf414e8d198bf209ca449c8930d3e210a68acd1503b51be63b586f895732b24575810715712206051848b01da2dca3bbc84d0d4622023bac7770ee91f6e2fa866682c7058c3ed4d178d2e1a6441f4d0780be341a68ac6f90ed61de2689c29d04e5344637f877282af201434e881082a7054c14381569a1f043455b4b6d96da04445c74d0d8bf2199a38ac5f90c42199a366c6cd0e29342e5e78b1b0206301a684c5010a49341e18f82ba8edb17bc68282810c1d1b3e2f982a10c1d171e367876d0b8d3416280854a8dff1e1437f4d038c5a1a22381c6cf0e0609f2680c7130def1ddc37b47558f1e1d5267fc5ed0c1d2da608e8b688e2317f413a433d8e220cf267ec21b05153036088810316f9227e31685d49137303461b81f115c5211e44d889f0d2a211a116c1f3185d08ae1158285045933ee67b80a699f3064c0e94cf78e3e1b8e3b386e299eb10042104cf388f203e2336c139026a0a2a334c66d0b9219a23fbc62705811fbe065840108651fae2fb866a8a5f1fbc3fb844f0fd514a60e585050a910dae29485cb0a5d0d9e1b5827f06cd33c651a8a950d2a2a5a677c5fb0a4933b63598ceb864a1a22674c05b00d11d6e1ad834b05151b26364875a99cf016c10283df00d533963b0871d8ede1c72671c28506c533861ee806899bf0a9430a47358e361dfc39a438f86da0e3a212c89f10f21a6c423441f883e173421248b58b92174420e48b3916622d445c843b117526e605a8420936b0a9c30a49b3854e184a4d4c9a9136a26e421d89ae935326a44d9843d135526a6221844f135122ce45888b7087a22ca458c443089e22c266ec05d00f1336e0e78cd98a02152266bc5ef0c1933561e8850d0b21334e14e836499a31b54667c7670e8133361e88515005e0de2665c581079533260178379035a331e39086f58e9e1bd2662c47b0ba9330e32e85d4998311fc1e54cbf8bda184265ec02f03aa14440d54cbb85460da2392c77d0e4932e6009804e996f09f437e878f0e0532d619082308db71df436d4cb381be0a2a658c77d0dcd32be3b2874f0dad1bce369876f0de532b61fd807c995716e4654c1cf0a9d329e54885551381329614681a705b6096a651c0cb0865328614682c7067d) (q (ReplayFast.packedGroup 6 0x52c69b41ff83fe01aa73dc44d08760e026bfc4111afd05260a381490e6b0a2c0728d4088c30ddc39a84609cf300dc734ce691a8139de047802303260a2c0a4821d00e9399e03b8e6719b939d620685d49ce70e7c6b84e47853e09ca67bc4151c8e33dc1bb4e339c660192738c0a70dca1d12737c223044a0a2a736c4191c6139ae0a6814f051539a603b8cdd01ca0374733c32d1b51399620484349bdf137c6f74e63811e03f2730c3cb01fa18bc15e4e5f81223976215840c9cb706d40114e5987f601da6ccc1491b31395e0478db5095603f40a48d549cab0cac31682bc9ca703946d14e518112029a727c01303793936216840c9c870db47214e47882a391a725c0dd05153926023828a9c8f036c05345918af61642722c3db0cba106c2554cc180be330229dc3f30a75390e2c08dae9c831b8c36a419f833e02b2710c5f31c411e0e09987829c7f02dc2ff80b89c7b050c1fc8d389c770fec03c813d1a7138e627984a89c6f109c29883929ad30fec6b44e358b3e094a719c79b06f138c62c28e2f8b061752716c0b7017217fc1384e2b837206ec29182729c531ca439f4e278d92159a712c4290701330e1ed83cb095216146614e239a8e17542c283ca9c3701741fd85810a42386a6f4c3e71bd1388615086109c3f00740dd4e1d84aa02fa70dcd291c29386609b807c9c2f12042ea4e1587b61694427c65d0c96351c42785d49c2704dc6da4e11864e35526eec1091bb9383e2c081f90b5138061e78e009c1b0fec69b4e0b87ea3372704c41506ed381e1ed8e058cae1692701c51106f1380620b83769be307e46f84dff865618b43464dfd8d52199a6fdc3af077a16a26fcc077007e0a2a6fbc5090b5137d62c085a89be70fe426940f188d603c26f8c24d1b4a094c10d8cb31a8537be23484929967039c6594ded885e035a6e8c4691ba137a628883991bd137ae39287189bd30de429987190e4a0e0a6f3c60514bd1d3629085a88e5712ec3a6872a9bcb17dc3334de383ee019a6f0c6790999377e045810d01dd0afe31882be819b033406880229bbb022c0774ddb827203f415e8d550ba217246ecc4210955375e1ee806a9bab00440264dd39b761c626e8c4db092533061fb8cc09b9f0a7c1384dcd81b2029a6e5c3af19d106766d1804a801b02b40ce800c9b9308441294d29832a34a26e3c35f0301371620883769b87064c0114dc186be09423c9c70b0f250096091802500c9195623f86549b7f105c1be4dbd8cf21b026ddc46b0d9536e6235808b01e136de01e804a9b6b023c07c4da78692369a6b7c0e1009535a61108cdc9abb11c43c14d439b4e012a69ac3f3071934a628d85370a0d1b1e1fd807a833f067c3634ca187ea010c03e4c0d811e02e24dcc53d03a522c600e80b68f2f077c129453b8a760e3a3c2c3f5008601da3c1c0251a511dfe1fd8d348cab0fdc32a477d87f635a23b7c3f71ab91dae0848c0c8ecf17fc4dc475d88b622c2078c05901e103be02c80ee80e7015c0394753861e3282032c05500c91c5e1fc8d6e8e1f0fdc6a1470b8e2e1c2a37dc7170df50036387800c8ddb1c3c37646e58e1e1b92378c77f0de11d3e3b587528e8f1e143c1470d8e9e1c3239cc7670f2d1cde3b387388e631dbc39b47298ede1ca2365c77d0d951b1e3be86c68e5b1df43a3457f8eba15fa1d6c73107591b2e39683ac801b1b2c00646c78d8e00326cec05f00ba054a679c3d11b39228e67483b301f11db620488a28ad315a43b64cad80be33ca07dc05f01f503de02f80f681fb017c07e40ff80be03fa1c9c36d072501d602e8074994b0174656407d80ba01f207cc05f01f110361b7840c80cf016c03345e98bd232921c8c36d07210e361b6838c8a0f0dc4283407780ba01da035c05b00d501e61fd80788e9b1d9c3a64d2980aa04240458d2900c936ce2a281d281c70a2c0718db184ca02da6d7c3f30795351e23b8d469a77039c025472f80ba34ea393c429075a0e04397877f0e4d36b61d783bb094936ae10c8cf89b53086414547698e9e1da22dac6710b6936860708da09b4f0d646d1c0391b4536961a4821f04a1368e01d828a9b4302e46cfc011009536761bc8ce50b21125631f849480f30174020822300f1366e14e82a3016d36660a3828a9a8f11d42ea47058e0a046c6a34705959e043c5d6427d84fa1c5c3824d578d82355c36146e98efe1ba26cbcd970226047c5d64d9797f204145e14d95803a02ea6c9c5770aea14042a74d918c121b126b7c05d08fe052c6b74ba997522b3455e810716052ea65d48103023a2ef25d4cbf102222ea26c7c1eb15c9213e1b783ca90932104427869710911d063a087670e3d35be6b780f89a7704dc69d4d8d8c561a226c5c63f0b25362613f82289a8300dc0254d358cf608942e042bf86520afa3b2c7650236041408f8ac08ecb1d940938113156d1d96568810f175d0e8662383e916960e8462383e51a82050c62543a9830e060c1518362874f039402543a1874230f21d2c60b0d7d0e8662383e5074e0e941d083a90eca31fc6458bfb0c7e047c0f48d8a8ecb313c3b283a9188e0fa41d383a5074207a45f08d3516ae18fc08f8d8a9adb023c05e4d359a6a052c6b68105023e2f0a6b6c1e9074e0e941d08d6d0b261d8c3b387411b1231226b6c63f189134d60f4805b07d20e9c1d283a11a6a) (ReplayFast.packedGroup 6 0x3e2623c84a89f0f05cc2bb422f864208ba7c2c5cd0c213e0e3318f789f0311a425d4f21819610b47904f7f88220e5c7854f1b9a9203847ba8da71e353df60708c0c90eb21d42dd4f7b82720d240c34f7988f212aa744c1191d113dde159813901ed3dd6027803b1966014a7b9c13b1bbb11fc07c46eb9bba1054375871d1e153dc6094821500e53dbe20a8e929edb0cb41144f6b854e18426bfc3cf1afd37462088dd09ed302c40114f67893a0f2a7b2c5c70f02190a6a9c36f1aa53d8e2f8860c9ea316fc2de83310b123aae2638688857f11fc75540f581ea0afa0d5c1ab06f1384620084308f2705e46c842f985f238422e1c31b0c3e0ab43c986728b7b170c1de85bc9a233d446888e869ec3023c07b4dc386da011c6e14e2587ca38927afc0cb01d13d76345884d064a0c1a7adc61d0c852ea602f805b0ecb1d945d44f598bfe02d47234f57878e0efc3cf817909a5176e2ed855f1eab0a6c30347df87920efc02e87df04553d4e069815a9ea3177c12d4f4f853a3d362fc82709d531adc1528cbe981f303c7548ae4967f01fc59f4f4b82f2012a7a4c32f0d153d1e30c8674864f0c9c2e0482d803238840de481b905a206c16f88388de71bcc0d6415785f60bf40ab416780be01740a983c7077e059c35c86ad09993d1630f8674912f225c4474f438be63d0a6cec32306c9058e0ae8d9d02c50a8615082729e870a843094f41854217cc138415782ae203a79fc3c9076e07e42d5485b90ca21f4247885a9e7b198c2d548659e7a122c24688649e7b1f0424487d49e770db41b78d5e9e7304dc4518ce900220ebc03b4f378be226ca33ec67d028a134a79ac28904513cce4da804a9e630e7c02646a5866e18f43524f2f8cc21752796c9b303153cae13081b89e530804035426f853e09ba793c03d009d3c961e180229e4707b40324481811e36d42408cad1e4338fc20e80b89e3f00f41c7418981b213640c44f1d86a6062a78dc13903013a4609c8e9083f707ec0334093812604d407c4f1984ce06e278bc35706153c560c981b88177023406e80ba9e27148c28e85d49d6b0ecc75a427d863209f229ac4ff0a69331e17f8668856f017c24182b7198d3c4629083df040a37d2787c1bb0382065413485d4840f0f7c103806a9e1b11ac08380ee892b047c26f846907aa1252785c3d300520dda784c3770e821242783c0d308653c1629085a69e071cfc38e83749e0319642d34eff869e094a724c0451c913bf606384ce9dd71dbc2a74daf86da36ba6c8c2a306c9357e0658434998f357c07e4b6781fa03e419482bc968f00740de4b459c9e012a507c3e91dd5273e26383310d150b961728b450a1a2d1a172c5110a2a2d9a170c2e105ca0b5450748e3939e274447182c711cd27464e782cb05a2274261bc1f91d85274e1e88b12939f23944e782dd13a52be60f3822d186d2bce57c8af298c3194c6c848ab816a22aa2cbc0c9018a008a2c7c58f0746165a538c65b094d292e0ea89bc948b075412c81ae94831e6c03248bb86f222e666381ae916f14646a348af819e008a456c541072522ae2ff827488bb2c4c630808116b911261e98b10888f194c2fd84a6888311042238449115a110c457444988961114525444788822904455845b148911062208447116e115c45c444788ba116453844418882111c22488ba9def00d41f48072921b243448c82d3129915762ae8ef69df70f141d985a49d0f177c7434ef98ab2256252cc7070f0122ce2b686128ebb22cc3ae8a59088a10fc52f4a5994b21144538475d88aa1d742258a569d373a6c05c455d8aba27042b08a8c8abb158c2ae89bc9def269c526855f14a12be62148af89deb07ac2c94e5181b23942256c0350705129e25383b309593bce66784989de303f475b80f8897b19c425e4eef8e5a1c62657c3d9195e0192776c4291dd700d41c04ee988fe04ec2674db99b7202b4773c2d3092d377e2358dde9dcb104c6e84ee387f634e23a2c741092d1bb637687449dc30ddc3a084929dbf023c09c8edd9dae06726a1c0e10692350a76dc3df19d1376e6ed80f89db30e7c0294ed781ca098c05b4ed59b9635ca680c2951a0107fe1ef81fe9da700dc6b44ed18d161a1413f85af8b9218422d3c5a7076a16ba767c47f01f53b362608ced0ba2328a765c02303920a2a680c1db1a020d02311c6230c4a0f2a764c225028201ea29dc39d007a14ea763c3dd09493b1630f82ae9c17010c7054ec38b0216aa760c6210d11353e2348d4e9d7f11cc1fb83ca9d7b10347184ebb8d961d7c2c94d03877a340c26683310d0d3ae637c87009cff39fc6da4eb78652355275ac3c50b513ace1e284a49d6313b46f04eaf884e3782756c13b030537861fb8de0875b0eb466784909d5704ec6da4e2f8b5e16a43118e2e9d5307c46214ea783f2094a752c65709e612a41e285a49d4704ec0c34ea186be094a6f9c1431be514fe29f828a997b00bc2888cbd198e0de274fc47f02b13a762c085c09d1f17f47474e9b811a0a2a0d5ccc703553a667338e97829a01da74ac50303920662749c02f0a2a0df2748c8b505793a3e0db82709d1b34dc1968d729d170fe40a78d369d130f3c20b8e010e8237ba743c2930c0d3a162868cf29d070f441bb4e81895212942fb86230ba90cae316832b0d0d39fe19480fc9c0300b47004e7d87f2))) (q (ReplayFast.packedGroup 6 0x1a26b9c371032a008a2bec5150a1a3092237c57d08de1b2a679c55f12a1305e14e828a835714440d543a1832606542a7438f83c6305a034cff100d1010e02183f5071e382c0e78f6c829b103c749406980d205345748f39177101a6574805900d2313c819878507423834679846b1ae6362a1d0cae920661e1462783d100d2016480b8c3d206a0e8462d8c6318b2104423581130c7e0f9c39d8496874340d45749017187a40cc3c28c4f07a201a4624846b0c7e0e8281acae91c1a40ce094814d15d201a462486e720633f2c5c4502f8af63ef61f58fbc9c1300b47044ebb812210726efc4ef08e61dba6c5c3d11832318c62c8ccd07ce1c62679cc21190a33cc62d43a1987a01641d081e91d763142672c57b1c0233946c545b98b7215c2376d02b0dda377a816ce010e8240ae2358417021a124a814c265017d409e0f4863f0b1d409609b8caca0473d6413985f9094d4086436885f087a224209ec05d06da0fd47058785028204f476581cf0eda0e4a80cc32106c5400e76480791fff32cc0254d6384b2358a794c3d106f23bce67285949d5f0e342b583929d1b10545c943e78af60f9c3654e8b864a1a2a6ddc2150b7936262338eae9aef10a48014d759c02105c08c8d379de61c7a600c54507252fa672e85d4892b065428342018af6164a0e4c67f0c6505366198ff1189e2ba40a68d73040205341e88037009635c41ce8ed51a6e362407481c918022fd41f38be91b75072669b8037009636240748ce1039235dc1d7806b1e52077c61e849518a1072669b8037009636240748ce11cfa3a2c11481c91ffe408224ac57b189612546244201829a08046b9cc5119e63042100c201029a35cc80c8d7507ea39ca6bacd371d1a35d46bb4d739c1639ca100c20117c133ce2bd8cf284030fe46b98e8b1cfa0534114828119c2019c0ef9021040230446288c4d005e3a162bd8e84a04330f41b083351b2e24920a6c14d20320fec74680790292383280ccce11d1105365f083fb1d1a01e4706814d2031405680a8b88a03339f45c483d1202b3cd45dc4db181ca36c2809c1930379400e06d90109e6b022c0808cf6800300048094f0d800632c47864dbb9b9635de01b9015200633a269bc2871e692fa601b805d07f239f47458e971aee338480c82291e2a077c69b850917d22e9c5f1857b0b2236ec3af501f8e4213542c7501d8a2a06aa5ecc5150a1a2f626c4c2811b11406e28a8d2c9a6f0fe46b98d371d2e3a2c01b805d1aee406c0a64d7787f235cc74b8e8b1aed406e80c81c9037933ce017851503ca33ca80cc0e5016233a41d88ecaa02f080403350159d1a055469b50138e4a3892808c02d082a1182701c02f1c0514fe1d8806a829305340a4853ea01f031c145500d81ba023406b500b83be019a696c57b19e514fe7cb8154874f0e74696853f071d053601b814d074d402600e81b8874f0e9c1455007844a32826c5c1e91b153aee2bd8ebaa00b002c0565003811e01741d883b3004636d40c98d98829f08940a78ca4a0030bd40de4fff84023c6229ec53d19f13ff613281b89ff713542ca4d33825a11c425d4495892a18fc6994ff9811e02da7fbc47901f53ef602c8fbc9edb1e147b68e0a9feb31341cc8c469fe72c441cc8b069fe30e546b84fef88f2398a7f6c41517053fae20a8b88975f10545ce4b69823604845bd476b8ed62da408a8123175d2da63b58b6916e53fa60e08fe79a36094a744cbe118962e247448c489fcb09940e04fe38236049c5fc4fe183da30427efccd100c93a5e01f8e969fbb30847448c229fb7099c7ecc35306153f5e1d983c50b553f560208e6697e304dc07d4b7797e2049c0918b7697e32fc40908b7c8803100420e4fd3824210547e8c0650f360dda5b5c10f02422daa7e7c21d028201d2373ce010dce377a7e6c35904a53f2e0708d409f9307f433185a69f8f38047e2c79b00493ed61ed86631f6a3efa7e1c3f51cf13f061cf804e9f7f07f479e4e2387b6388a6f7c11d1bdd3e3e1d78f8e9f7b11c43654fbb88d611a45e24e9987f200dc74c414780ee051c7334fb987f2052c03b4e178906385a7dbc0371a913ed61e284a881c704e46e180e29f6718142324fb187f2050c03d4faf804206e27d6c3f900f93eae13081c09f5317f41384fa78b92173c2954fa580861e147cf83929bf304f46fc4fa3844209327d0c5830a913e7e069828a9f3b19647604f9b9c9606727ccc3db0cc62d222dac3eb0b693e5e06e8d409f0f031c7334f5d818e03a2790c26703813bd60678f20835700bc0d54a458056291267bc02d19ed36ee02c8dba93a334747ae43d987b23bd2170c2e113a11e0e23887829d4b0f6c7524de9805e37a27b7c1f91f0d3bb61e88f6e9ba30f3c6e84d1185263442416ccd7105919f6278867c9bdb0fa47764af9858a2be2116c1eb045901160228dec8e9b07e43a64dbf805a36fa3c9c3230f2512b61f484ac9e8b0c6c7a248ad87e622b2459c5f11165274e1e989d29f2b13cc5384e9387a23a4a762c31b1d893b261fd8ec8804b0f5c0124655827619527c9c3dd1e513d3e17e8f4e9f231ad40b948ab853e22aa692c0cb1a4934a62c38d289f1f0ef42d54f3d87b63cf27c6c35304a51e2637c87889f0f0f6c29081c11c1e06ec0c981950b4e195c7c580131f0d3e2e1ce854f1c4215c27c3cf8700a1) (q (ReplayFast.packedGroup 6 0xde439084d50cda163a3b4cc5300520f4c2be83790e321c9439084d50b6a163c31c835318922fc407084ef189637b46db8c468e732cc40848b2c8cdb18ec61e44c581c2062c1ac8d9f1c590bde17b80fc840308042da820103e6318217ac121024e2e8a100c2f5040200a4608851507c334b462842f596960804004858b00c219b417a83e1098919b629d80290cda30f41a98251042a1a9c38c86db0e4a2e246238ef702521ce47e38c488e73061c2778ded18951a9e7418ccd1fd919b62438b888b2722c478c448780520f4c7e944678c723122100c1ad1696002472b8cf508ce395c62981ad090e06b461e863b00520f4c0708da10096103c008803b1d061c8439184d50db219b4032810f04022f2a243c3d3005230f431d84870e421c8c26a86d900ca04841008b9c890f0f4c0148c3d0c760de47418e090a122ebc746857b07de00d42c987690ebe1d8c5b887250e72283c6f68e7b087a2e5c35384ef0666121a233c1ad07a600a461e8e5719ea369467e87190e461c9436c80650242043c23380e1009600446d3c0b704ca0672233ce5717262dc46f6847901262e5c23384ef1d5933f60148e83081e36847f544679b4a3dd407380491966119c29e4cf580520f4c61e8cf5024e0194369871d0b223a0a67ac02907a631c401a85911d061c6439187250db238940328c7f0242043c5ca82bf178532be0708052990b145480f8ccc98f307cc0ef8f8d187931860d68c3c8b6f369c12942f581c2012c00880b7017200e42db83531f1a3c7417a8251030213bc24d80fd065a056a2dbce2d04223f32262c0e1009600ec00a800f0022014c05c80b71c7e107471085d30806350c2968251031606042b88f8b09ea13142db83ca8cdb038405b82650cda34f2071c4790126038a3cbc1f51e41038e02f84791b6a023c07140338c6a18ec01947698c76043c65741ad86a61da2004c1ad00121bd23c4c39500a51bd61ca804f0c3700f47fa44b7809611bc02941ad801212dc0d685b583e230420d6c02907a615f41bc87230db201940d684f318923f1c0938111187a2e240708dc701c23b7c5dc41ad80520f4c2be83790e461b64032858b06d60d7c0c5818701c206b420f85b51f8e04445b884110276296c26d8b96835b162c03081ad0cb637222dac18b01c22e5420f841514c51656070808f1eee3b7225bc00906be00a41e9825303be07d461e8c4d0a1a0de439186d900ca049c09084b709e6312225bd0350315121e5f8818b1ef6039c6599023202511be01e839e87cf0f9c0c541ad835a129a233cda519f90f9e0638186835b3cdc3624033987a07d47ed400986be0f4c03080550f2e0944129821503be2d2c6088515200600241ca805301c200cc2798c61035a1c8438c84d50db631442bd83ef030e1b2c2ca812908ce18d477b80730952129c01883af19ea0e3462341ad8b163a4c2078f95042100ce28a81df00520f4c019857b07de121c74984111dda2e52019cc850b6a2e747e28e928013400c608851506be094c0ef8251042a1544347823300520f4c02a8ccd0e421c6439186f50db61b6403283e7090a13cc0c3812918a215ec1f78f290d9601cc30d8009006640740d6828f0bca0ba40ed87890c850f9e01483d306be094c0ef87190e4a1b6c128821500aa40c463c8ef7141e04a46e3818701c213c480883e708de12dc63f503180520f4c1ce803d1a9240442bd83ef090f121c6245011990a3f1c5ce4c7998f231c42bd83ef090d400e608835f04a2085429d8da50436400c6668e93072a014c07083971d19400e38c86db188e3bdc65981291b8d400615f8bb4890f015439087190e46135436586d90b2a121c03247978f2e3d9672b8397188d03fe70b80fe991b0e5c5a9479786be1e5c6464e0d875e133a646ce0d06be094c0fa84f317e200a41e98c3d1fd62e246468e829c1b0d7c3cb835f189210447064e57873a3c9a706c02907a63a0c39186d904a601940fa90329b1700a41e98f7f1483049c5204c8d824229025f8c0e103151da60fa82528b6b1044642459188223122289c5770aea1404296450b839a3b2a237c02907a61c8c36c80650e3201542bd83e7090e3ca2236c2671ff10f6623c8e5680d330cc0348c4e81572e645e38d5d191101a605580691b163fc481b81eb07a600a41bc872109aa164462840ab9fe2145403481eb1b1638f41e980ab18460f641fd8d39025204dc7e58bb51aba2e0a1ecce3d0a2a308c285851303d600dc1e9802900aa30a42bd83eb1f963fb45c18f0b1f8e1c8438c872309aa1da470686cb08de1b641ec813708da019403a8121042a16d47b240ab9b1600dc6a080df027a400c055413d806e34ec71e813c8157311c6c58e3d1a82038406c85150a1a01a40f583d3005240e478587190e3e1c8c39286e30e6e1b64032903117e22e7464684291c4a4044231800709c234440554bf180d207ac01483d31b1640e478587230db201948188c3d0e42135438c80550af60f9c1ec8467090e3124284857b07a63c2c38c8e3d1f7a40945f8801d2002387a818c069024240c281cc415206340c46c5503581c22e22612cc250a76307a6d6c3af07760fe46d690350955362e6c58be09ad70f142068d6aa06f00dc80150358cb613ea66ac57b19a940ce0938c3c9f7b312c7de8bb8a05f11e45f84e0d985240bc5da4d8b810a) (ReplayFast.packedGroup 6 0x4540818b6e9757045408e8b9496f32eac0848b789d3f00dc03a8251018e3a4615180e8949f106404880b8934f29445278559134d39ee2fd841d1b9f174c2954d379d3e03f25c3c4e71f650bde0e08e1f05ed0626700871f199e1b8c20b86e7011640ac0948189014d106e626841b1c6d290603f8b7a88373bdc20d84c5170e3a0c520845f07a6077c129835f00c630f40f68c211fda30ac700863d09ce34da520c4c507a600a46e78b95187a39ec5204e8383f22cca73dc4111729373e0ef8b3317012e1e77b84c508360f4c0148b871b9e30f40908cf49b9f3dbc2628bad9fc230f25c3c41b1711001e0038e2497032e1c0f68b80966714847f48f048f370a047b2441b8836313210ac129042916de6e780b888372ccc5a585b707a600a420d879b0a12147c1bc87190e461b6c39286d900ca01fc72b8e7b1fc62fd45fc8c3d07d200d46f6811103fa2fec5d6824d08fe023c7b880f89cf7395c07084c51b42012c61e841d002239ec08784031d223a0a3cdc79b1cae3e1c61e8e7b00fe362c5fc4f8783fa094c1268343069e3ca23cdc4c51cae1e6c61e4e919efa36d474880fc9d07362c5e14e7b87a600a47418c71148329041bb441b96962ccc1e980290836142428c851f06f21c6436d807f1cf62f847b780e11b42012c20c8011001e00540188e2d06b2388c128818107c63dc220dcb33083638da7bbc5a70b5237d4129824d0b063aa465485709ecb09fc1184f298b4e3aa42b881cf1f3539ee1ed81fd1f92198c7df8fd70a32147c255858508321752262c1fd1f19106e6d0841908360f6c7b78fc91c62131424f85a49a9f0f4c01481271fbe34f631e8d4e99170f6c7f78d3d06523f2415e8d550b0a16925d7c1fd1e012cfe1e284aa966716dc79481f319222ccc0f983d300522cfc1bb87190e4601fc39286d91cae2ffc641806518ee04446f68bc9057e322a59fc1f30822320a599c1f307a600a403f8b3306ee1c643928e5717fe31dc0708ded1a86062c2778c8a9667103c6d081f317fd16de6268ef71cf6077c2db8521175e38da2dbc1ed03be2ccc03f81ed03be16dc5ea4b338b6e2cfc5994f378c7a1262794c1f316b93bde0f98c4e9ddb11ec26b4edf82222e9a76ecccf1ba139ee5a5807f1cf53ab61ce838c896f038425b4e7b987a077c7c68be09ca703740ce4dc98a421e5a2dbc0e10b6e012a6ddc66307b616b225ec3ef08e204cc25e46a780fe2d6a1f0c04f1ca6014a1ecc24d04a60c843ad8d9083e70f641f0800907a600a43538c3d03e633d603286d30e3a3fac1bb4cef8a6236ea1ecc3e107a600a46778dc9187a046c03286d30e3a0ddc2c8802907a633bc6e483e11cf630f408d80650da61c741bb840f0da235040728ed31cf23a641d783d919e93a0e2088c709ba7388430885ef037936b614585b504a234b619285c099df0f840f98c3c96d31c8c36c8065023630f2353cb69187916d610d8dd287c3162c00483e103ea39ec2da8cef1dbd16d673d8ed30b6a0f4c0148dc90d4e14241bc87230db2019408a8dad1a5a2e726d6ce7b07c207d474146a79cf60f840fa8e8d1ae23b4c0dd81c1032606547c543e1805216d473d86a71da60f82353c5151b5a37242da83d300521a9a6d6cdc91cf600dc00483d300523f0c7cb8d41183e03640728e671d32308c271842908c2103c2088dad18411a9e5c1811500ca1b4c38e86a699df07d467745b59cf6162c0ef85b51d5a3b740048edf9ae20e7c6a08785018e03a47958261069e3eac28185250bea0c2a76ecfc31ce53ab60ef85b51cf635c401b8009073a2f847418cf787a600a40318c471fd62e241bb8f3519ee1c645dc80070e4a38947dc8c4a9d1b0d541294e839a82099c7cb80e51e2a0a2c10e824c9c6f38dc5f04e7b9b9238de03f8b4a9ba7087c1454dc980122f826e3cf8700ed367e08e80649acb03f4690c0970ba933f665f86110be212aa01fc013007e3592677c2670f2e3c6400e819519de02f267acc510af63ef266ac78d0ce914f6020853c98f31ad47104c61824e043c5e1479b988e362c62446f58a1a313209ecd711a820e7c06f813c8d9314547944565872e31ca004c00909ab350401b8fcf19660864128817900e90e461e980250f3636fa100c3ed0d9506b638f86e3015d00260048f650de900ce01e83908013002401483d3006631e40d682010a1a0de4390872309aa1b642b28064840306b463c803304022e6422fc487187906b60d6845e842b085477b466d9ba63802237ce49085e0e4a019c45f0402002401483d30d92313428683790e461b64032803308de07d4336403380520f4c626850d06f21c8426a80330b1d2ebe6c18d6e94f7407c1bc46c983e630f40ef845f0cdb099c0708d810095117e100800900520f4c5a5866d0b6a15f41bc87210e46135436c806508be0d4c2b2cc3d02422e7c31d858e88bf16d42be8c4d175e00a41e983790e461b64032871f0e6e1c6439287210d9213542c5836b18a6163c31c8b89021231245dc8a7b09b213bc6258feb1bda1814623856508be0fcc01e8e3694f7062c0c3813b136a312c30284e114f52ebe01483d306f21c8426a8cd518a12e860908c6e8ed334845d0466d801208045a5802907a616d43b4857d06f21c8c36c80650cda11be622810f179a3c6c2378d6e8cdb00241008b4b00520f4c2da87690afa)))) (q (q (ReplayFast.packedGroup 6 0xf41d3422d845a310a28fc5190a3d15060ca85411bc13ed610285a886770cec62243bd877a16927d6c6390c7e31120c4c02d03113e9e5358a2f0d2a29b21c7c1eb071d3e9607081809f43388405b4f9b83ce362a7cbc1e31f8d097e147825e9f1700440274f898822139c4f14c2d83c607ac6164b6396c631940408b189f0f10542088ab09f0333c47c08f778d323dda7c0c691146d3dde34f8a988e9300a43a480649ee30f3c1cb84db20593bbe21484db1efe3bbc7c04e398cae38e279acfa70b4936f62788dbc9e5319647614e1d9c3a0bb2791c0371f593bfe0e585050a953b4e003841a8e570fb4214872b141d3a7e06583871cca152c02481cb00452da615285ef0d76184255ec17f1b220d9c190824c852305fc1518f5e84bf096c75c81d881430a44050825e92273e3c2e048e3883e023c6d8805f116a368c47180b501ba0a2c0c981bd004617ec6a948e3883e023c45a8e3f08da10742018b6885c3257c4ad869712910b6e47182e105b62424164890a85b70b6c1678912938f099c0df40c9818e032403b499596062ab40868abc9317271c4c582371329271e11d8241138d37862c185069a4f1aa42dd470f88e63784693870e9d33337419680769d2f393c0284e8d8c3e0ab273ec3db0cae3b0a73cc409019e026273bc5f10c21268e4cc823d134535661fb8d589b9707e46e54e698b020f6c75f4e2f800e01a2124c231049137be1018dcb8a4207026d5c3db1c8536a611083fb0b0216fa493c92705a6244a6cfc3db1c5e19742d3451f8a3e388a271c11f09c534ce2fe85d499ef321c26f8c8e99a30f8c6688498916f147c45b4cf5877612aa5d5c3d317552da615e80fc966700c41c046df8e4a1b7a404c1ad06ed1fe614f90228f2f346c125474b9caa135a3a4ccf50da51ca60fa8e8c8de70f3c62444e38c7e1262012c123004a334477244d5821e0f8e0138f22843b1fe40d2880882ef032c21b412d83fa3bfa072c12104b21bcc032400789aa35c47e1839f025a378c09684d51a8203947f880371ade3f0c0bb8e791d320f8c394821d0f2e30f45838acf161e2afc2718006843b13540968d4101ca03746b880370ad608746d5828a8e5313540968e790772350407280dd006e017473b412d89aa35040728f97025a2da2374c52d0ae104b601b8dcb1ccd001e214812d1a6611c408287490e961ba4394800701dd13567f884d516652da667b817715b92cce67b8b691666378c6138bd517060f446cf8f351769367e73e8ce11fb933de67b8ed318a133de01b8cf7072a013a6bbc3f91d2d33de6bb8b33201633da6bbcb69189d33de017901a99eb1c741be4bab879e2c325b9c0e900952db62718d7696d307fc599c17715d122e613780528e6b2c140828ad4843b00dc10e807506460942377ce030a2222e222fc109177905de5b481771f96117a36cc1370301117e0bb8d7108be0e7c01b8fcf1c1608646598d4088bf05dc74184c5175a05dc2628fa487eb0d7c279818a83e72db4087812716e505de5b481f3043a08646b8845f03be05dc6d483f516663e846a043f582ee117c0ef81f31f0e35c20bbc45f03be2f840f9821d1ae23fc41e98029006e0fd41fc80770252052c39a8bab1f860e7c6a0825301b203941998f290a120de438f86ef18921b64274817697570fd401b83f900ee052c5f08ff107a6405239ac3f507f23a5c0f9821d04321cd41fa803707f201dc0a5845f03be2f840f9821d043235c47f88ed300ba2eb467a8f8a87eb117c0ef8be103e608746b88ff107a600a45d583f51f860e7c6a08f6f04a6039427d8fb51e5214241bc871f199e312c62484111bdd0fd67f88e891756117c0ef8be103e635c47f8803707ea33d61ce8cf687eb087410c8ed3073e0fd47b784fa97572eb422fc45f03e636a46a08d7103f22ccc10e8219073e1e147cd8f768db3040c08e8bc288bf33d436c8be11ae23fc41cf8fc308be3dc45d54cf599ea07f436c8be103e6087410c8d711fe23b4c1cf8fc31ede3e245d54cf58db235c47f8839f1f86117a36ccbe103e608747f883d3005233d46cf81fd1ee2094c1a786d89b3f33d47f8845f006e0fe47344cf597c207cc10e8ff107a600a47dc81fd1ede094c27d834f1d3e1b665d58f290a120de439186d91b3e31225d5c3d300522eac67a4fb983e6087410c8fa51f673e5c39a4fa59fe2117e22f8b889f430e7c7cdc785018e3bfc1454f879b522ccc6a082191f0d3e2e331847307b60e7c1b683cb0b0616142a482c30726130c21584a3084217fc7cf834f06053e261cf84fb07e93e1e1cf87851eef031c1ec4f71806e0fe403b814b03e6087410c8d711da601741ed84730cc612a42618f71073e0db41c98fa107953dc633183db03fa0e747bb82531f7e147c1a7858505860c242558275016a3502797cf3b09990fd63c283f507b6198c79784a902aa0f141418dbb19b63e927b7c1fd1d1936a67cb8d4101ca08746d44e9f87b6198c7eb84a896d33fc477b41f383e6077c12641f39d3e3fc40f98be1189e3504072803719ba0fe47058f97086e01741dc83bd07760ebc03a8ff107a600a4126825103fa0c8c1b28155011e008c5b4837906ee142420785a5081a19443228d99032e175274fc0371d3e012a7b2c52b0bfa17ec6ca432986520b0a797c6631f11193e3278f2e96f313ac63f4b6f96f2) (q (ReplayFast.packedGroup 6 0x46c5d84bf3821e040c5f94aa3853e09c40fc8007049a013c19081cd1b2239f41184933954624ca593c5210aed24ce0798d91053e09cc1388de3151a3884190832505ea24cc27e82e0926738846f18c45049a077c0db804f0aee00f464e8b271b1631f2495cd6b0b8124a64948933091224aa4d3c9a717e62efc0838c6e934f269c5d88113180d2f3e1708c5695470a7c1a583e104e526fe0388aa2934f047c0828bce922b378c48a42f58aa23d0c17a49158eca03f440188e987763f522adc933122a0b5c47445578ab6269c2ab8563137d329e2a2858107e61fcc2e04a9192b63be446e48398b563f5c75e48118646329a3fdc4d1119e30fa3eac7fb102220e416a87d494f3074401e854a94eb12ac27e488f881a18cc2ea47f3864a305a317c7930eb6064c75942f585ea18bc3f9824d036e0a7c10c81b1110a157444781d1110e3da4139862f04da173417a87f3049a06dc2ae82191eb2347c0bf8f7714c629d421d8a78911f18bc2a8829f182e0d2402480e910c302c46b98f6906da152a3f9c8610c5e0a7c19089c1043217f413980b10fe6222e0e68c168fe7222c3f987f51cb5222e2ac888d11163982430c8611382223c10c49c18642073c60b488f8c5e21842a8829f0bfa09cc05889c10ab6012444788911cb527062da8cda8ab7269c548855b13812186430824c994f200c0a84a8d86460d247b0876490c30bd431781b715190bd665382f50c5e341c0d8855310c201247b445538aa62242430c8611a3f0a7c0744d078c5e14240dd819310c21d6c3c98d91064214246c180751bc633c671b8ae8994f14242ae4c9f9b06013a498c931193e2a940898ab0993f042c68f4931824207ca44ec8791965225e46a855f126121e60c981ba90c305e41a482f50a1218bc079829f0432305c0c981d110c20ee41dd8147004603ec437c2730b9a0262430c62f0a1208641a48c17039e09340fc81d102f2064c2ae83951eb2378c1af817f05ea154414f80e11f0209cc68d87f90b9a17242e586870a8e370c1c380991dd230f443088cf05c2327c64c8f0b1749218677b88550a1a2c7242ac125155d0bd6284862f1eb20a7c007801900b60edc1e38867037607e4123821910aa09cc68d85c909562ea40bf834906be216c60b8f810d0e225c62282f5164121561e483c7076e0efc31785511eb20a7c13680e11752129425586b91b22199414285cf1b5a1522317c29f1f523d0410c8f591e9e18bc1db83c709560a7c7d4888504e217347a08f5910ce2ea40bf852f0abe158443c886110aa10ec7bb886e90cf1f442af87b08c5f18bc137829f04e2172c7a08fa90aa208642a5836d0aba0e2467d8f688c5f09bc14f8fa91e8209c42e5862f028e0862401cd3701ed1b264aa891b05ae23ba0a3c1cb028d18be10c8021002a0db42a881cf1f02151a2a9c55f0fe903ce14f831f01e63f0c13842198aa6329c546414783a23da207ac11f03de18fc36440f3863e0a7c6d180f51a0e0a7c18f82bd051636d467882bb01e617241398dc30c5e173c72a8d551d1a3da40e9829f06c20ee41398d911eb217042a382190d7a0ee414f814702b2130c81042198ada0f8207ac29f063e0af414585c904e636d41b08e551aaa33c407a8d911d1a341c7ac8247039a08646f18f6902b20ee41d884ab1e5e1aec2618fc51006219c438843d1139200e448885f091e10f440182eb00c62c0a7e2c7c70f8610f43e94db582f233c67e2831f19e236d415d4cf187760f041d98cf0928b0c7c15e48cf919e25144a084b9129d251625a84b31289233e46388c50962233a7e2c29f063e09cc7e1c5c905792cae0408b2a9f03074c4dc85451f813dde1c384349e1718fc092841712793c0e47688f5091223aa759c29f04e617f40dd4e8d83260a2a730ce5b1f5138963838e8c9bdb0e5c6e88e291c4935160708480999b16241e54ccb90ea3b020c4c3cf0311326e3068cd70bda1692314c6290d091d2628a874897b700a40938e32835f01741fd8cca831304340c441a9876a3aca002c1af000a06a25ecc50303312f4e5ec8bdb181512661e784111e06126259dcbd31e1a326a364c3d1199a1b2438f83ab1a891b2601786c8951717246f64a0b941601c44c349c58ba6172c20e49bd818e131c0aa4999936e27144cc896d096a2cea2a9ca8b137a154c4df4a8b8abe15645454bdb8a1a14445ed4ded8b9e14b21c5c76d00460e2c06a843699f7072c282819899e30aec15e808f09063982652c1371a712966191836293e7022c016810919f63c2a4f6c3971bd91d260f8874893d708946524973880a100c07e46418c3a19044b8ca59055d202e191817d02b109762ef825d1d0d08d640587f3046a205a4b7c96f13d625c425c89f292df27b44b784b112e527b625984b513d92be67c08cf11eee28e208ac11d022a2e3a376c3cf0dd908b657c822c9f0319bc7c0474987a61d2271cc3db1c7100961eb80249f7b0f3c8154de189de37822a0c51d0a8139fe0478e7e814317ac0504e8d86363a3272fc47b1cbd377e0a28dde9f7300e48064e6583f23c126dfc3cf1b7d033e0678e64833f00ac0cf4e6180be3982740c3c51d013c360958d7f89d210441e7846b1afe3b84786873a9ddf023c73f88e29d8f0f947774de188e63b1a3a5cce9027611fc1d7874b1d9d28362598c3e931328340388988874f) (ReplayFast.packedGroup 6 0xd9c35c810311da019c747891519c2041248ac3df0b4923b6292817f0206019c03d852502fe040c67088ed053e3a3c7ac80f300f61fcc292817f06ce1ae4081805b0d7606c448a8049126203a2476c58b041521be1d78cf48a4b305c19180f30a4a21bc7b088ed02071c145728bb702062f7a082c1051886047c0898bb2926724cc245848d14c924ce52d848f14f904166218c09020a2f42498c26d01623da46b983c107863cec44748ed81e6305c191886f1ec2149467088ec922b15742bb89a691db365c61e488b82be05b44bc848f130521be68f8525982e0c8c1c6807b01e603843fc852519d20ecc07d88118fa230f45ca810b17851f4661e812502262dc2292c7f90a4a03dc07d8011077638643e087d1024e048c5958c2e8fa32aa40928ae48f832bac3e08081185e04845c647c1965e04845a8462f985e049c0898aba8a172984544843d14e5120e4d5848f13750f361d783b309a50e361908c168713089c72c822883330a7c13782711ed2172c0cc42f582f20c8c0aa42318642222a03dc38d009218bc3e083b507620edc1d7829f1ed201ec13881b103261fcc1268321138216ec003823080f71f041db83b10c5e3da40c6829f09061d6c730838d0a160f341d7807b072a0bd47ac82550bf217cc73384a704da20441ef806703be33ec1c485710fa23052408c62f04da120c3ad829f0f820e342f983b707623da4730839505ea33ec2b887c48eb70a7c058886e8e6b05e4408450b8e6a0d2c3e083b1076e0a7c0bf80e90162142c39a86bb0f820ec41db829f071a01240bf80e9016239847b4818d000e0f34241807b072a0bd412a81df03621d6c0a38571182a1f141ee83df0fa333241728bd30afa2cea39ac38d02fe0e5417a84fd19c21cd2332c6650fa123a616b88ec913b1a5c4b247c59da62bb2023c04707e630023e0cce9071a0e5417a87359da62ba2332c7c1089e1f22317c483053e09cc2e680990bfa17cc1c6826f00f63d6402480e9069222746598247036233e47bb8fc500461f043e8843d0f89120e079848319d2378c1d98e6304dd120e079848301623d840bc80071021120e14f80e9053e09cc2fe85f30b92173403d838d072a03cc0bf834902f20d7c7fb8ecf0d12117c65181df119e0b8464c81a996463f1c5d2407b81e60a7c03d81a9090609bc139862f0bfa117a241c1a901e602c47b08fef01fa05e41d98482835301ec03381a88a170a7c60b850b049906a617a81a90e6a05fc29280e10e6914963fc81f28a370a7c292445f9ec203dc70f826e839b0ec41e084a483530a7c0d485fd04e63ea428d81b500f624cc7ac845f1a8e09341908c17039a3da41d88d53094a12ac3238abc88bf0a7c0d485fd04e63ea4058807b01e60a7c1268321182e038448a41a980f606a42b88f41037638840c9875a8353301c03dc1a902fe0e2403d80e10ff10e266f180e104dd01ee07982f5071a0e5412381a9069205e41af807b01c207ce498838903e6048c22f43899262265203dcff701f63d8476783bb07660f146c6807b19d2170420d83890cca049461e466595422c7c58c8b210ce226221c4caad10aa2ac20d4c0f3053e06a41d9838901fa141e05880e8871306a41da83b1075e24cc1c682f5053e141c3b289a71bc609bc7d482711e82172c2b8814719f636b47b483890a9d141e0d483b112660f741ed838d053e01240748f69036208420d4cf590352141c674876509560f040d4850712660e3417a8f59053e129c239804901d233a47b480b10e6a06c47308f4109f62c142b845079eb23de4241c29f01d203cc14f80b119d22a344748c16835303cc14f85f91e9a346c0fc80b103523fbc07e84830cd506a614f8f4d1bc606c455181f9036e346c2fc89331eb21d9425281a9078218946a386650a0e2c160a3875a9547346c499838d00921ae47b487931b220ee41e08f3b064a26fe26b84fa92670e3417a80f31eb20a7c02e8017077e016c02f83b7078e24cc4df817f10222ea439a84ab0bf23d347c886b9036e07e46c884fb0ae2199419284d70ba23dda4dfc933078e0edc02f805b1eb20a7c252876506be26fc7a681f9198d26fe02f805b078e0edc7ac84a50eca216c070805f00b624c45c78bbd02122c0a499c3c7076e017c02d805d071a0e5417a80f31eb224cc25587d50eca05fc42d841b160524ce7ac83c7076e017c02d8d1b12661ae455e4933894a03843b2438d871a003c02746a797ce1a9c57648e99ec203f40bc88e9102124be5c88b05024631ba47dc3b5167d0e3617a80f31eb20e342fc85f30bfa23ec13789331fde33844df895b125e114c49c491791d6245c16b893c937f129c0bf85770e6924ce47d826f1a8624cc47d826f071a17f42f982f501e626fc1a583e0937f1e4c6c88f61064a15dc4d38bce926723ec137817f07c20d2c27e48fb809e0a7c1c6826d01d20d2401d8c168a4b1fe40bf80e8871b0e3414f83d981c209ca1c6c29f04e624cc0798fef016209c417a8f59000e378c4088bbf0e6a0e34123804f007a3fd400388fb11823b4c4df438d853e09cc49982711eb22efc55183d9193d00ce019838d07e614a21ecc29f04e209cc05885251ae609340e683d8977f0a7c5f98bbf0aea301e4e0824c97e7184475486bb094d2efe0db83e10aee0d2c3084aa3954624ca39acbbf0e6a2b0a5dfcbf3177e))) (q (ReplayFast.packedGroup 6 0x3d543b887790eaa1c0c37c80c314e60e34138819b03b10e362e685fd086a29f41bf853484df0a6c14f826f04e6066c2fe8a7d0abe176c3bc86f903b10ac60cc82af00f60a7c081828506c20384079807b053e040c142836102f205fc7ac84a71022122c07b80fb00220eec1d9807719d21f02157cf5914d60a7c03d8103050a0d840bf8f59094e06641b1868f02f203cc15889ab14be25e450f85d9063203b416c861d055e30bc384870b04821dd43c589e30bb60b9474789328563066414f807b02060a141b1868f06c205e40798f59091a0ac44bf8a25063203b416c861d055e2ef43858f610f1609cc2eb82e485630664246829f00f6040c14283630d1e0d840bc80f31eb21764158838d0abe038413985fd14c50e36347848d0bb23d543b9874714460b9616c8f5a856325a44d0831901da0b6430e89711eb506660cc829f00f6040c142836102fe3d6449c895b089e25220ccc29f00f6040c1428361025717cc1ec410581c2346a081c12b0aa23d0c0958103071a04142fe82b0820b040c0958a910aa20a7c2ae8561020a09c42e580490a960db40cc4105820604ac2b0855d1522154460b8323071a1fcc14f810504e6146c2e585490a960fcc1c385c1078a135c074817f069a34bc22f410585ca04ac2a881050eb60e343f980f31eb20124226456190ce2212226c26d126235cc0108eff0a523a7c1c2892a85cb04ac081838d00f617e42b982b108be3d6403d81030ae619941c68c17020604143ad812b0bf20a7c7a68d1b00f615cc158855d1522154419187f3009235cc03a886101c200842b08e9f12a213442af8998856315445488d050a0215246538d0882570a7c09585f905621adc30842b180f604ac2b98103182e0c8c1c687f305620b94698829f1e9a17e47ac844d0ba619ae01b80748ba71fec72b89490d922fec1e684d1086a17442e984070ede12942a7866b0a4215c2226c44d1942395c3fd46c982ca113c46142e580f604ac1728d1a8ae705fc35c836685cb03841b342b18206256a095c12b0fe60ac403d857302563d6415884a70206305c191838d0fe601ec14f80e9069a0b922b9c0e10d7a0d9a226c4af02ee233a095c2b1053e1134747812b0206305c19187f300f603cc7ac85f31e8209cc0d886111a623d0c72b857302ee233c364457386463d5c26889311abe01242e984071dd615ca364c4a70d92301458c808518c91b2636489310092159449446c990ca1f22158c44d0206305c191838d0fe601ec079817f06ce1a3c35d8903053e3d641868e8f12ba1b2448d88c912ae24dc4a987af0562236a364c30d12ba17844ad891d1196257c46e82b18c3a071414d8f550ee21c1c3c687031e8e04c4158444d8256040c03d844d0a121b242d3895d11e216341168afc8d9303cc1c68103025601ec22686c9107e08dc08188f08fab30bc6c78c428d9330bc28488f11b1e169c621444d8256040c1c687f300f603cc2268c2f0faa3d0444b86c911e11f566178f59053e1f5444bc901046e23ba3eacfa90a4a1b266c78c430a423102292c8f511d623dc47288f311a2178c3488e250ee23d52226c103182e03cc7ac86c9122e11340bf834d0a4a38842278896889b03cc14f8fa90bfa09cc0da8f590206245c03d83670faa1aec22685248ab715bc7a1444d889a3d0c2b7855a8fab3d640798103122e1f543f98931112e0124229855a912f247c4b082d711e520fe47c890705ae23823d7c5dd0bc6258225ac29b038a0762095cce102063d6414f812b1e9a339c33486b9129224e4095829f1e9a339c33486b70d72305c08183230fe60a7c7a685f919ce19ac2e88ce9079a12d22b0c8cd0ac2059459a44b5889e10ec65189428257040c60b8323071a1fcc03d8f5902560d9c0bf8e2105cb0b9425a8961089e253225ace21096a253c47f894b0d2230e411d88d8896b113c24488cd12c6158434984b516ca3ec464c42e5926a23f449e893f0d2630e411d88d6825704143ad8103182e0c8c1c6807b1a620b9476a812b0f5e3d64461829f107e230444e82711e821fec2e688cd1cae10f46af88c4907f114c22688cd0d76231a095c1051a620e3476a8f59020601ec76d883f11fa241c61e889711aa22fc0958bba91ab020c45fc41117f120fe08181051db601ec1c6875b19d2019c1d8883e912f2d7431f8b56907f0a7c7478ed51eb2082c44e883f112d149648c88e912990b962a8829f182e040c191838d00f63b547a185251f523b6c17289011192236c41fc23b107d0b962a882e50ac2157c4698071117d15864668071120914962a888d51e860a7c7ac805b02061fcc07980671d1e06c44988049112e14942b1856112a523566988d1e913b016c02480230362019a44bc8d711b60dcc46a4105982e0c8c0798105078a03ea082cc17064603cc08283b301f51fee62f8b5b01062ff22d6c96d047625d2082cc17064603cc07b8011020a013a292c897125904161c680f3182e0c8c07d83bb01ee004403e829f1ec209cc2fe85f3012e09bc23c8d1b1d9e040c3f9807b072a328c0828ce70b5a077c074832302fe0d343fd88cf16c606a431e8961113a253222fc94b128e157c46c410581e6305c191807b053e3d8413985fd19d2083c22f4103982e0c8c079829f0a4a05fc0818f6101d1040e292817f020a0ed46748102820b0a7c03d852502fe) (q (ReplayFast.packedGroup 6 0x14d20f8c07b05f607c4157807507b227744f2845313ed0f6603d82fb03e20abc03a83d913b6276422789e087b301ec17d81f1055e0dcc186c9e308ae279a0f8c2af00ea01ec17e81f101e6018c4948373126a115c49d41f180ea01f428d81f100c201f428d807b05f60c3464f852518350c3603e807b05f60d4c0038c9f17ae01fc5a142af80ea08d62f9807b053e18441ab8347055d01d603e851b00f60bec17e829f00ea17cc308835706aa0d1c35d80e90162099c0248506835301a422e4075835208d403e807b05f60bf403a830d020901d603a807d18b60e541ec851b1ded0f6603d838985f6019c03e8aea8633304c0f8c1f118a906a611a8075063206a403e8c3500f60bec03e823500ea0c640d48067161a146c1ca8ef6863301f4186c17f09f906a61ca851b00f60bec17782fd053e0c3407480b104ce019c0d4889b000e1cd407981a31dee2bc45638ae10c7213ac445894c81e724cc079430d80f60bec033807b06a6146c44d834505f621e460b41059e06041422689f0820b123c24689e280eb01ec186834502f205fc119823500fa0bec17782fd058a0124033810510f20e243f98075097e08dc12083d912ce0c644c8410580f60bec186806701c201241a2817902fe08d403e851b05de0bf414f82750b9a17242b089c1020a14941c7c241035306a4241848d0912235a0d4c9b11376122c46f410581c2012411983950ba60e3c781809901f63b3c1dd8ca31b1a25bc1c981a9020a14e422645d3961a08cc040806916ad158603a85d3097e1a247678099071e262c28585e70d3a15822f3c98d0476272a2e9c525046e09044c588d3091a267225fc4bf1316142c29c8561931e08ec4e645398d3a1a4c4fe450b96ca0204590430d846608d403e807b05f60bbc17e82c5053e0da4024830d06460c94190806700ea0f642854525985a14921ecc2370482267c4c9896711a626744cb89911336179c348858d07b1142e08184fd097f3c0c25f898a8207040c5688081167108d603e851b00f60bec17e829f06ae0d541a380e90162099c02482350a0f30cc283838f0a162f8a283c0670bb6141c292cb1d03ca2b7a285c067071e3532283c50b0a0e2b6a285cacb09d2226c78189e3091e27c2283c38f0482079456b84e90907120c46c438f9e06216c1c784bf891a113624589e8871f262c4038eca846b01ec17d829f06ae03a4033826701620d1c1aa807d0a360bbc17e82c50d6614e41488219046a12fc1dd83c11d96305466e8803089a142c1c78afa897f01ec17e82fb053e03a429c826705220864033807d0a360bbc1628e63089a0e3c44d88f0871f3054292838f097d08d661987df04690a4603d826b01620bec17782fd1382305c0e58291098618cc6a985068a7301ec13580b105f60bbc17e85711382305c29c81cb0522130c4478f3b0a0f051c282c2351865130e1e48f2485230f1c1e0802280fb01ec17782fd053e15840bf855f11f6175c148807d078211d423b8473194633b426180b104d62fcc2bb80490ae2008c28285d2898715840bf8d1e80fb15840bf807b05de0a7c03e8e6301d101f603d82fd0ac205fc2af84ab0762175c437829f0a0e13b407480b109861b2401b864100f91b2603d856102fe0bec6eb8cf089870c8c26181508c830c84765450780f60bf42b0817f0abe0a442eb886f11f60a7c07484fb0d660d1c1d3c07b04d602c417782fd053e065c1d38177111d0a462b0817f053e141c14844c3800e0da2148c29f00f60bf42b0817f0abe175c3208f3b1e860a44261817709f600f41a38ecb0046305c70581cb04321fea261c17f09da130c1b483211e461fec2ae8219070e0e7a25fc1e516490a4614f807b05fa15840bf855f0bae190479d829105de09ac7a18ecd05f6375c47d83550686001c27d8c17032e12fc0a386330baa397c10c870a8c8301ec2b0817f0c820c943f982fd0abe175c43786c88e172bb4384cff508351b2614f8da301d20f841cf836d028e0e4a320c07b0ac205fc14f864104d603a2320c07b05fa15840bf855f0bae21bc47d82ef053e174c0cb8323068e26fc23984fa8bb70e3c44d419786e2305c6d181970045175e1db83c70955174e6a3888e8ac301ec17e84a711560bec43c807b0ac20d14659456180f60bf42af84a6889b342c2268ac3023a2ec22afc29f016a03a22a4c26701d114d629a8081010a2cf2226c44d1a15142e285853597de01fc5a7451b80f60bec17e85a68a17078c292444d820e044456a426f808209ba1ecc0ed0c810e3652f89e7135e29bc0318241091a2bda158c2b10222043455a42b1964204245d1426f850a09ba157c3e101d109be02e8ecb19b904ae5678abf02562a7a0ccc199010a020459b419997d62d345dd812b91163c32082c4830a16123c4f18a570482018c5794103810a020c55040f392aa24dc244894680f70a7c03d8103050a0d84082829f00f6040c142836102560abc0cc80f314520a7c03d8103050a0d840bf80f3089e289a0ccc2af053e01ec081828506c205fc0cc83630d1e05e4137848f0bc60b6430e82e50f0e1e043ba870701c209cc2fe82710562113c4b585db13010ac603d829f02060a141b08179130909c618c8d2a84df0abc14f807b02060a141b1868f06c205e40bf81c305622a244dd887f130621f42ee829b063209bc0a38a810ab2) (ReplayFast.packedGroup 6 0xa0c13f8158899316642ce83ca898711d41e383bb0a3d12fe14e81bc896b12242d544a1802a013a149c203138d0976149825c892717dc20e448d8c8a19446a944898c9a197c6a94483811611ac20b8e010e321c7c65886e3199e36e222ec6231a7d115e2648f0688a70c8c0ac43ad88d20fac1d6444d882e124c39d873f0d961c742bc8df71b7d0f8606d846487b31ac434343a7873638221d1c3c51c8a39b21c5c05b0715055674c8154871f165c074438d8b023efa18dce270e410c66014811108d63b8218bc64d0ba90ab62c084f71ab213f2100c05704010a8646e824512490a461898cb7045109c62508f6684df0a943074235865a403a114c5e505be096a0f8c5f11ed506662f982a081ab035445741578c5234742d5414787560e8c26d84110921041624f841c820715ec1f7873281d737ac4f640b588d21caa03dc5d9096a1a4437d877b1ea901d60cd820a809303ac03a807b05fa0a7c024834501c21c4405a8da3094e17f4210836f08ea101425483b71cb502d602480e1083e0a7c03d82ef009205e41a280e100ea1c440da823501d60d4c1ab82fb00ce040c0ab82fd0332051c62d8c39020a139c0e180631556104c1c68a610c0a02d42908afa838724d44a0843d1295066614f807b05de01240bc834501c201d438881b5046a03ac1a9835705f6019c08189a902af3cec6d180230eda3b3c73c414780f60bec03380eb05fa09040828b0d00f60bec07582fd00920d5c120810501022d5c71e8d2f13dd040e17e8c33083e1994297885b00ba09040ab850a809301ec14f8549038601ec024835501d608d403a85fd05f60bf44558a710256051c081803b0fe61af20a3c66510b611343ff8805089e203a095c3710786051a081c075053e1c4405880230a06063445580eb00f6012453881c306aa17f428482fb05de0bf412a864104de32e41ca852d1f1e337439a8103033204aa081c44d0206306c5d58cc8838701ec17d806680930a7c03d85490091065e1b783b10952108a098caaf14822cb208ec6331aa5012614f80750e2202c445582350bfa01ec17d82fd03e20d0c09880490aea305c1c78da30396008c26183b70b56070a024c07b053e0bf417d80750bfa08d40758711115602c40f8804900ce09340cb84c3023a14b40a385ab076e008a0cbc01900420f62098c07b053e01d438880b105fa0bec2fe823501d622ac0f882290092093474a81310bfa130c295811d85de0d0c003880305fa129c17d85cf032e16d434383b70cca1e7c2d5811d1a5e2012114c34307c21c420f8c369050a0c94190838f0a0a07c41148049006e00f468285570ff508a6142827083e30a140f88049045107c62ba85010a5a07c472b8d9284e30e3c114cbd9004503ae0bf829f01d203ac0bf855f00ea17f403d82fb05fa099c114804904e213f42eb852d06e2140c7b442719fae29d41ed84fc845301ec17d82fd00ea17f411a817f0abe099c11480eb09f908a647d8f3d0387144c1b5411d8632047455c4147876216ac2964131840e0daa075c131074e1acc347817f0abe08d403d82ef05fa0b140e181470ee21c1c3c680eb091e2a6422b8a2a81d729b4511861f1d8a3d1413880eb095e0bd44be41c3952a123c534414782620e9c03d817f0abe0bf40a389ad091e270a0a3c07b05fa05fc2af814702620e9c359834706aa1a3c14f80e91eaa158c2ac81c3091e28f41488a6683871acc03d834706aa1a3c0bf855f05fa114c53541478bba176453541318d6601ec1a3868f02fe0bbc162829f123a1f344af87cf0262240c2e185b312b2305c0a380e8826301ec162868f06aa0d1c17e82ef046a1acc48e895b12be257430e81310ee217644e088dd1df23d52098c31b0e0e1e341568ec51e8a19cc48180eb095e16c417a82291196070c09888dd05361c0a156c3170559115e03d82fd058a187c1388ec51e8a03ac25782f5130d114e03d82fd053e17747aa85630ab2294c54980e90523012414843a782fe0a7c074807b05f6019c229807b0d660d1c0bf855f05f60bf447d84ed1e7a01ec17e85d710de23ec13380b100ea17f414f81971a8e0e9c293445388a605fc22b438f9e760e3a22bcb0d010a2fe2229c07b06aa30d211ac0750ab608d2226caeb186a078c609411d823a3b7a18cc31915d50f6619082311d950e3e1b883b1107214b21c4c3250d620da20d6c02d1b7e105c0d641f18b02244a080c76b071e2b04558810115a103ce3158cc4816b2c0431c8afc80eb01ec17d8075115621e460b807b00ea02d414f834501d101f61d983af06460c9426b407580fa01ec13381f10a360bec03380751626145456e407580f60bf41c480f302fe01f417d806700ea02c40f882ef1ae21cd47b083d9156e104449b897b01da28821ecc411126e057c4bd438980f607c41c4426f9ec2398c39a8d9907760f04137407d853e01f4074438f871e343c553438f8232041c552407d871e07c403a851b00f60bec17e817f06a601f40338105193e0c3644d81e515b501f603d8353071e07c403e830d15d6405c1ec430d80f60d5c0bf81f100ea01f417d80671c423e1c18689d8871f07c403e851b00f60bec17e8d1f02fe0e3c082806716390e3e1a982fb05fa019c58e838f15f90f6661a81e518250abe19183210cd507c60f8817f055e01d403e807b1ae213f41aa85770aba))))) (q (q (q (ReplayFast.packedGroup 6 0xa9406081d9023a0d941928898823b04740b082a5018207641e183c10772007c25087350ada388430885c911320c941c4879f07b216fc12380f905860c220cbc21d0fe21fa40d387e6823b04740cb81f10451065e08e88530182058415281d911320e241928365096a0f041d8802109461e8c29681f51e3217bc1e0837106de007c44f80fd0f1604043e7411d8182058415281d911320e2419283c307820dbc1dc836d023a337c6af86110ada17246758687099e16fc06385b4823b05841528e7710ee217c22887a881830304422886f052207641e0836f07720db40cb8287064a0c8c18f811d068a220c41d87e509a617cc21c882b10e60b4c506419784220a440cb853f101a0f0c1d885ab10fe0c320cbc21105220a941b183c107620bc42ae84a910b2065c16c801f078203f443b8825106e0b5c3e742d9802a3d2a16bc85f11021f8a108c78b03b222641a48291054a08442d783d884230a441e183b107720db416b82470b7e15a42d2829105ae0d4c41f821085af0b5c43f829085af0d4c0ec83c3076216ac1488f4105b239541e084a910b20b5a16cc81310560b9c60742d78782007c07e82d7181e07cc3db42d785ae1edc16c87fc85af0bac16b87ba866718b426382c285230a444554311863e0a7417783628523314c437869c847303b40388a9b02122ca20eccc530cde0764432411d87860f0418f811c83b3314c0b082390186217c7108291105217ac66f8b690aa222241b981d910ad0a4662982390186217c2f1816119be2da42a887a310a607662b68c53112a186441288870fea223414781a509fe071c0ec8f3b10da0ffc2e386fd0ea2096c31d851683b320940ec87a8847322543498876845300540284161908a0306060889481870dbc00f887c8183314c35083330f960304199848f01860584629837106da1a5442f8887100632ac2f1886d111a0ffc2aa84ff0fea388441281a504521bf438085c70e9e18dc28b416198a617bc7b5869510be1ea4401843f10d90306199848f18a603040b080c30d2a0f0c1dc836d139e0a4411c85690b7d0a461dc87350ada3d4211cc7a310a505864478c528183314c44783330181030e1b785f10fae1072060c48f18a60dc41b7869510321f8c401831110da030c14888870bde1fd47b5889f052a071411c87a9106e058416680c106790a463fa8e21052a071441281a50521123e629869f0fa50cce6298333091e1f0400f886303e2388405e4863803e3e8240ec33102f626f23cfc3311d55123e2478c5306661f02247c79f004222bc20f8e210e6a12842b78887037a217c41287f5034a123c5c247a3910e0dcc42f479f8f463884629869f0f3e207420a8862903b0dbc2ff84228f3f0f041d8836f0f3d1e8e62983330f4622bc3e047a3883e028a2afc55f103a02743d140a390be028c412488b91162112457c3c107620dbc25585f10841223e44a86a110ed2126447884891571f0462944c78782007c07e84c701f11e7e3cf84aa914317dc1b7841c913b21a4051882a913721dc44bc6a31121223e44788830d3221ea447c6a30d362282445c8990d3621da401c36f06da200a442c0d910cd14b61b8852c90ff008471081b88a5b17bc29647d798a60f041d8836f003e1f5c255869f0fa621f60f88e210be202dc210486f82fe219e00a804a90cb224444c86911129218634b889090b717dc1b78420832f0f042f8819690b3314c00f80b7017a05fc0f8869c907f00841528dd290730bf46694821864234b22c6c3b119d2083a263c4c71099154e2fa81dc84f3221c2c6889483bb154c44341d783ba09e40eb421d843a06840d18820901f217c082c5f7020920161408ce29007130421847ff8c42354a114c28d045115562aa87f48fe722442ac87f48fab15ac02747c99b220a1c07447c1912a224434f88448d3b21dc44a869d11211a5644c869511291e765858bf700fe02143ce8b548f5f096445d44b587860ec40fe84b48f3f17fc210479d800e30e23c5c3b119d11e1e0408b608f030db400a8fc08eab042c3aa476b90ba1ccc4314755879e00b42414735802a3cca399c36f06da116c22187a31abe2162385c0151add1c1e20887c28e07020461c43f987f2017423e8ccc8df706c401146c9807a3ab2344ca31047a281216fc927058e0b7c490464182420f8a30fc05f08f236aa30ec4ef17e1179e2eb8b668bb702fc75d80b68b27099c10185928baf025c789455b850209cc78a411b879e3c2208bc3cf1ae904562ad81150236047c08b8ab08ba7073c68285ba8b870f3c3a28dbe8b3311f47894597882a2e522bbc9f913f61a5c4f745758a5233640de45638f1e36722adcb77022a2a9c0928ad086273ff400e8db0822b0c4c08a855b16050c4e5bb8acc85330a8c19082350516032c26b40c181820c4c38141d98532076475c80a08ac30a7417d836084df17c4137455f8146027c3ce455d853a0bec1b141cf8b76073c2e0455b8232047c55645579dfe152c1b880228a9316042dd42f5818e0bd229cc6450b490c3618685db15dd08b63ea822d03d22b8a186c5db061914d626181ae8a5f196413382031e2d0df61cd831b06f9149e286839b14f514965418a850d3e28c2285c50b1c71147e2f88f2c821304245dc451b81022cc2289c3571b79142e45b8ea48a0f0e5c70445058ba217243188dd88a03) (q (ReplayFast.packedGroup 6 0x28c038836f030603b42fb829a82db05e41e08171064a0c8c1dc828702be0ec4674807106de0db41b386b9038e123426981a9087208b43db896f100e05b45f2417982e20c8c18f815f076233a4051807106e20dbc17f864f048105c60af83b119d201c41e0837106de007c10582f305fe03f40bc82d506d209740b8864f02021eda16ac20b03bb01c41b8836f0c9105e6038820b05fe0bcc17e815f076233a4051836f06ae0774433817905aa090624980ed803e0f0407e87c30fba20bc40080ed00c62aec12087ec85ab219c03883c107620dbc33084a50537038421041dd803e0f0407e831d02fa077405b87c30fba20bc400855f1a2d082e0af80150416097e6a8804a8417028c42f870b0415097600f8d9a8417216c03841dd8bee0dbc00f831d093e02dc211417185fe0bf42448faf061905a61e0801f0c4e191c07e876482bf01c40b886b906be1adc35683b119d2028c00a815f0096013c1ca887702d23bdc769859f03b905a61e083b906da217c44c87cf1a4a05b4266886d09622b4a0afc07102e21ae41aa835f0d5a0ec467480a307820ee400f836d04161f2c42e88070bee018c12f816902be1e9c12e87e084bf0dc41b78acd05aa17543138832841705c41af83b119d2082c3e7425d9a4a133477882f4841705b45648063101905c60ec8c53041605c44308876841701c410585f7041b1ffc44c420b8146217a0fac5ed0ffd0416038836f0209076e450807083b3028c03881cd86de203a0e3c48d03e9028e03880a31a36103c00f80b9032f037402440a3881e007c05e8197039a1f3c051887709162e520cbc40f00e2007c0e38d1b032e02e41438048838f103c00a801f017a071c02580710d720a8c0bf87c8838f103c00f80bd076233a403883c105e603f4433817f0f9e04041b8836f0c9d071641281a11019028605087010df2075a0cbcd1b0d72007c41c817f0171006e1b8836d0036151a0bac627063e0bcc15e41719d5201c20b0c48d041504ae122817517d901c6095836f002a012c3b3801500e23cec0254071a04204ac7a1807102c21a3c0b887f510da217c21d844f10ed0306448843d10d901c61e1812b032e0bec17783c10f1601c4060863307620f0c2d581a905ce0712060c12b032e0f04038878b05f60bbc00f80fd07620f0c2d583c1004222543e7880d01820c341ab86b31e3212a408041978256065c095829d00e20d84143804910cd065e00a804b01be01220b8c7f502560c3c14e807107860ec4120880d05f63a3c2d2858c82572254412812b05d21f3a095c1c7061e01c43c08551112a097c0b888910f16030434788251a22066c09587f504820824406412b81821a3c12e8d1103360764178819702561f3c2fd80a283b303041ab87cf003e0f0407e80c10d1e0ec4743825d0ee6026c3a38101090a12a432182e50d66186441d41c78fea097c448878100e2097c10681d9112a05c42a88f550ef21be414d801503b61f540e3888c83b31a3c3e0869d01820764192880310e20c7422587ac863b05fc65d42c5805238ca106c071058a0ec4674820c858b00840de83c307621694162420d804206f41e183b10419097e12f85ef002a013c025856f13650b160e281971839097e01081bd07860ec42d2825f058a01c41058021037a0f0c1d885a5038a065c613401b8786006c00a83b9003e0db40e785570b750c3e3fa82451089097e00a836d009e0e7c2a8856f112a15b43fa8887104a22340d285e1038e097a173c37106de34ca14ac08301022b3a147caf500fe2faa13dcb4b042e30ca13cc819047a2112123c76b048e1154228887a848f1e9c1ff87aa81a70f041b783b906da10c421a80d309a507d61a3820e82e317942ec882682df07d40b78171108107d63d081750f4d076606081d91149071613c880c80e3219c44a80c1052a0d7c1aa87f50f02154434783c107723cec13d86bb0d6213340fa816500e2220c43587e1063a12e47a38c3f0f221bdc06086bb06aa08cc0eb819b1e82207c14782e703b6201c0e28247102901c603887e282cb031c229407182ca2cd403884a1072a106c1d8886d103212cc123806b15a509ee13d8f3b10ee21b4221889084f73cec14a87f5112a03043c085510d1e08cc359800711222264187829b0bb23d5430c80c70ee21de4405878d0df212bc0ed827b0ce90c3e060868f10da224444c87e30bb23d5430c831d097233543b84295912a03043c082510fea1544347823306e20db418786bf19562114448888d052a17647aa81c71a290c3e119889501821a3c3c087f5061e113e3578551108a226418a84a10ada22340e38d0102d705ac3e7430f912a03043c0860904a21fd42a8868f04660dc41b7836d0d8232ac44f888d108a21dc41b81c702ea0c3c68040e59caa1afa015c02b01c910fe1e28d02883b0e5c5b643ff889e1cca1ecc5850a7100ce01e8032818b03143ad4223844614f21c4c40708ad030631a80c082933f2c0a4433d879e19b2199c02d101103960f680e485d700bc3774041879e3b8201fc041007d0b66141846e85af0f546724291876a3a02083c1071e1908a60838d7e843b13b4387421187aa138a0d3c5031ec904760f08a448183314c08e869d03b2226444287a901820584263881d0fc61f3c0af8ba701da069c41b41f5802a0ee41518dc6834f0c94199411d82c2) (ReplayFast.packedGroup 6 0x16fc43a822681670e2c6c6403f832a017401f8d73037a07d405982e883631dfc1fd805d007e0ee40d88265002a07d4048808d01660ba42ea8e6f0a8633e21dcc1bd07623bfc69343b1837a3bfc10c438f83c230421c5c2851a0a21d2035c1df189e2ba41ef806a86e3080c6fa40f381e613421b7cd1304a50db60708ed8868f1da40918ba085270a4c13380e111610d061ed8f82867f080c6dd433b882214341ba433984063c0215bc3db056d0cd677d865105350b9e2c282e6818303042ab431d88260f8218ac1371dc50c3e2c08e7d1f7e3112186c33113d50bee045810b01590be676b8da285eb350c30e42f384b2048400142978cf20a5a0a0c1410cd50bbe23c8dda85db1a0c2e042e9a0523a6a12dc3f704b50b9e23e81ca80fb01f427a42e584063c8216ac3311d390b2e13c89228463004c01c82310371096e23e8589039505be1ed858102be06bc0b788b704b50ade2c08e0484f309e461c8339185d0a6e1fb81d904e10a5e2988548851b09640014279866a0cea12ec70d04b909c61fb8cc5039509760f082590c7a0bb212dc6630b49091e0fe864d1d85005600a86fa848300541fc422d802a1322110c01508b9083e00a8270819b005406640d5802a0352106c015071d082e00a838a83eb00547b441af802a06ba0f8c0151cd1077600a8e5a83b7005471141d9802a188a0e9c0151d7d074600a8cc2839b005466041cb802a0f2a011c0150045071e33c84f6838b368c4dc41a584063c120cbc0371bde012c7d982611eb905e675a8ef082e707e42908dcb1fca065c0ce4171800e07e42908ea7049a21e465a416f802a0f6c0d784c304123ad20b6c51117b505ae67784ac82d31d141ba416188163c4a0acc0150b020f7c0d783fb00b639a40ac84c30a6e24547038ccb0a91057e6d4853702b104ae0fc8dcb1cca04ac110879682b711cc7584159802a16041fd805d07b614d470a412b87f616046e5822103f2170412586211b921ab468641058dc24012068c10d090502be00a808f1cc603e473f81590a02031c0688e3f109602da054c411082a2e32001c0af000602a2076c015065639a442640c3818603b40408069166d03b65f580c380fe02147178b4c818300540e581d10045028e2348726814304cc270872a813f00ec0e9407580fe2d32038c3570d8900861418d7a803f139c610401b8a420f6200ac0a3108a01c400a801f1122154c00d8c530d32083200fc0150aa2006c39a40158146211400a801b18a6007c44886991132008442f8803018100860828014803f007c412801b002a028c03880c31f22217c3d48021110e0c3c3fa81a50141008603880151f221ea400d80c310be17b400f882501460dc41b7830f0fea02842ea819b038a167c545401f8036314c00a80a300e217e43ff884511321a6463c8890803701c400a86b500361fcc076812b003e0a5c3478075062a008438987750256007c14b8071002a1a3c30385dd039901d600a80710d562262010c16b0681007e00a80710d6a224200dc01500e21ad4448801500e21aac347888d0036154401088250bbe3a1c3b9877b0dfe1b3404f8071104a04ac347837106de192424685d50bea221c2f4880d00ea20dc17c801e813f04ac038868f0146189c41b830f0ea5008603880150d56006c2a8812b11320c5414b868f01460dc41b7836d0bf2175430b86270c8e20dc04f87710ef61e343668673004216c46548278813f181c2ee88b510bd008604f833e803f00840de807101460dc41b782510c92058200ac071003e0f041d884a50bee028c0ad868f002a1ffc42481f10095056e00f807106e20dbc62986530c8e175200fc3b119d2007a076c0a3061d034e31085ed1bf901d614682c70ea6096c1198074803f028c422801f01da314c051815f06de01c41b886491aae189c43b815b01a62284418843b105d056e0768c5306de01c41b88649187a027e16587ce803f01c41b780ed18a60dc4324815f0c421fac00f809f10bd007e03887ff0bf20dbc0768c5306e2028c324815f0c421fac00f80bd030e05b204fc071013e1ffc2fc836f01da314c1b8864902be18843f5801f02d202f40ad816d822a1f3a0adc01500e21884198868d1ad20dbc0768c5306e2028c32483c1003e0f9c778815a82d301c43ff85f906de03b462983710c92057c31087eb0d52132c00f80bd02d2045409d81f282d31f4c21e87c681db028c038888b03ea03b20afc48d00e103b644d8844813f01c4076809f0bee17b4123409f82d203b403887ff013e1e6406984450f8d027e04f80a301da062c038837106de057a0b4c09f014603b40c5807106e20dbc3e5815f83ba05a42ea409f90ee314c05180ed031605bc038801f013e076c05c815f0bda225a0afc69b00e2225c3ff816d0fb221a444e815e82db0f0c1d8837106de0ee40cc87ff0baa0adc08087d8813f028c076818b02de01c445087a10f7e007c05c883d0916027c5be415f89162df2076c87701da04ae051884481db01c40768c5302e6225a076c1dd01da007c03883c11de103b603880ed01c23cec45081f30f8e1f0c21d87ca81db028c03887650f7e1f2c3d9812b11421c1a051c07107620084674815f02e20a1c191817902da028c104820f0b3e07640c180490379028e0bc801502be01c405185730095028e0b8816d063e0c8c0af83b119d2))) (q (ReplayFast.packedGroup 6 0x3b4c630818f182101d6035822900e90336066828a845303841bf8ed8842b03847fc83f9053a060410a8250820b0964320802b020a1b4a03ac075098a01d40ff8229187a2e240908ae8846b0f6c177422983fe01ac61e8229189a2ba45d68ae90732121a114cb9917062abc5c081918732063e288816d87a60b1203acedb00e9057e1ab84f4825f38442188475095503be32c851280eb2ba42d8858b00d601d40778c3d175604bc2ca828f16b62d345a08b5716620e6428881e302220b12097c28f16b62d345a08b57165a0e647cb40ef97560dfc0af80e102da2bd454f8b0d15ba2c447f9805707d2144401781e103aa380c65e88bb0e32002c0c7819104aa095c6588ff9157e044c23580ef01e21b2c09782ab04f905b61148b5b169a2d045ab839903ce05b2114c0810896306462d8c5f0a220e645ed415f86fe08d457a8add16223fcc1148aae80eb0f6c035837f0b02093479e866303be16941b685091f3201d421d834080eb2ba41e98075058a04240af873880eb0f4c1cc8b9900ea2d6a126c37f06da30f4574823580520f4c11a8b5b169a2d0459681d50732078428887ae846b0f4c040844b02be306462f81210a220e64162422983aa078412c82ea832f080c7d540ad8b46076468640738d32257a035c06b00e607e47418ea7049a087c0b9407380d6339c03980ad02de0fec03c8e1b006e337402580771d3208d40a481970546089e20f8115054206b60548938815b01cc81b8b4a80d701ac0ff800719e201ac03980ad072a001c0ff855108362a72035cedb1866089c03c83fb006e3a647d9806b044e04c45d58717062a06b45678b0f083a0f620d6c08517c104c61ed8479035d01ae0d6820700d601cc098816f052e08a4619429787f600dc74c80791f6508a614b810104510a5e5d38085157d08a61fd803700ee04a403c8297045239ac15082a300a508a61ca8383010a08a4586438397f21b9c5bd429797560a5c5868acf07b22c3c26f86ec852f02141e08bfb1aba2dea0d6cedb0359089e0398b4a835b01ac09882090eca30cc61e838f11e105be6c38b4c826301ac0b78073169a361409841a183da121a035c07300d63f2c5a5406b86fe01cc76d806b03422eac0d68e3d044e2afc58683e1155d089e11383c11865089e1fd8d39025201e47648e3d1966014c1ca82271f8e3b1c5cb4227972a2f0c6ae8c7e835b2d3454f8b41165a2d5c0f183971f8d06862c08131086a0f4c1ed86630b4a142479e81df0e723234162406b80e601ac7e58a9f187a06845a68f9b16ad0686070807306fe16041ed813102de2d345a08b31191a078c285802f07a6043c26a82c516c21b5c3698509066e1c3438e85a506ee18d42078e1c80d706840f98c3d0b1608244788fe100d5068661e807302622dac1ed858107a608245d685a90a120e5c162413182de2a7a039c073026206820d1c3db08f210e42d241a180e6339c14b416b81c23df4240813911c504c60fc8e831d4e0934190817280e701cc113838303fe01cc113838303fa16047df806d04a609340968f6f068605ac56e8b0d159e2c5c2da84eb09fa394c20f8f8702623e244d5811901b606840d181ac82d715440b54383840e0282113c073098a089c0394297838a30ca147c081186509761038ae8844f30cc10381c581022ba20cfcc3301062f82039cedb00da01cc678416b80da03b61cb841a80e701cc574806d0aa2106c1ca80ad9972014c6d280df01ce32cc2da81c480e701cc050c295051d01ce0398bab187a00d41f480a107ee02b415f839701da2c3456e8abf082200bc235811306ee010438c84e70e4a2c5c14b8382815b02840398bab187a057c056865501da2bd45868add162e141c092833704ba1c82056c15f175630f401a8811015a2c3455f80b5872e1d52056c02d00ae020422580651832316c5dd86d10da6105c1c8808b0dc2067a050c073187a028407080ad011e12041fc8397016e04a414e818b09b203b458680b5161d03b6040844b1b16316a056cc3d006a02b45868b0f157e044c6f640ad806a020462d8c5d0c5e37b2050c073187a00d40af80a1161a2c3c0928dec814302042258c5b004a317203ac08118ba1e0c5dd407380e60a5457a807517d501ce1ed8581015a01cc070850b072e028402f8479181a023c1fc81cb016e0a745f8849f04123e3a050c0a101021112050cc5d1776028461c40ad87b601b42c083f703a6377c27782091eea39f42d4856b0ade089c40287770e062c5a039c15f005a0f6c01a83e906fe1604056805f08f238e40498397086e08242d485ab0a1217d428c864b0baa025c2068973195a103c076812906f61c6436d872502d601ca056c15f187a0e5c05681df1cfa112c222c445161d112e04081ed183102b60568487161d02b6016848715ba2afc12c808b021610544f686df0159111655f8b17014311c4050415f955e02045c5412b82be04aa221c113157d10f633b86bc84ef0f6c13b85ff0cba12aa21dc5fb1b9e108221cc65d0c963484778443580c205ba211cb5b0c0a2d821ffce1b02dd01d61ff8c191c3601d21ffc061033605bc03a40d581aa10da1fcc08f1c5909c60a2876e84b7096c138427d84fa15fa1f3c4dd162d0f867b88b0e87b33b6c55743cb957e04cc58743c39caa3a721e0c1e318210ee67948e2a8717017c0478022844f) (q (ReplayFast.packedGroup 6 0xb6407f82b904a900562d285a7076e005208ec1e715d101e603c8df881630474588408d87e616040028541069a09b404682d9200e0b2404780910162175434085c1064206040a442c9800a0d341f98581007a023416c900704da15041628d6f02931d947a182e8811b0d340028265011a39246b7409f859230f2046c34d000a02347a182651ca60a2c353854504310236002834d04ca052400e808d051639bc2a2809e82930174002834d04ca370c0a48314869b0fcc2c0803306ea09fc16c834d06ea16041f982d9006600f44f580a086eb00140de801d032602dc6d88e4a869b03840c0832d869a40641928e9c86270fcc16c868306dd0ba61bc86a685b30cc419685c085ab0b5442a8b0c85ab049c0908b94859331842218b0c82cf106c5884033800a37c40194151961a0f9c587403382ce0544019416787e60c120a8c151000a07e47f382d50b4d00ce0a8800503f215040b385230ab606e400e817905560a2c6db80c7019600cc20f8395058a0aec1ba8e88858b385c07c42ab807a1e920bccea70009059e00281f9038105461f98305000a30f41f9858103f2150418d815102f20aac1328705057639240ee8f3f0f721ed416487bd10721ab40b381cf05d505e600281f9063602dc1898f151c95054600281f907e60c6c61e8e0f02f23f941db8705000e0c546e1815302a2031c16282e905b20e5445983790f890e2620080d6870f00640dc437f950e2a0c34c8a3086f7087c74e867b0e290de646e8cf312b50dd62c0801d0032096c1d9859d03922fa21b7c3f30b760e1c26b431b8022007404681b904ca0a2c2da8db2862b370c1754305800a07e412742eb85163bd47dc42d583f2148c1b7417982f2169a05dcd950176352a165c08f1dde02f2127c21f1d3a0c9412742c587e60b1410f82d4858b3e7c7248d348557023c02f826d04ca385c73f8ef11c9207742d3428f9716042c5dd42559caa0c9c15e41558b021dfc6bc40859c2e390a002cedb15d2055404282090009055612a8be1055605540024255800a001c12a8bd518322b7461083151c7a0f5c5da8c2307820444014828e84ab0aac002820917562ba45f081e3005e14ec18a8e3d04aa32045e38c8902220a3e0328edd0da9095662481e304aa3edc1ca818f02222ee212ac1e30a220e445c44209800e30ca0aac05d026200dc00383fb1d9234e41048e3a80ef055403b42099b5611dc1c482c31b5611d41ed8581115a076c42785a51d8617f410483510609001612a800503fe067a0b7cb110c0a2c5a050c0a102dd04160138413020909ae1e68e551d9d09560028cf0849b0d9c27d82ca845301ac03a40059db600120f0c39b0ea906ae0408b2c830b2d5c1c88b2c826730e462d8d4f18b904766408c951a9e3222078c4170b850016155853b007a03c41ed861f000a3e64331838d030a04740d5838d0c3e14ec0f083d30a2204cc2118b4d0736075418d8e02826702047cc803d177631741cd847102661bac6b78b8a823b14ec01e8a9f15ba2c4457a8b17157e2c3c017851103aa0e6c30283ed09c211c409985670eb21d5c38d872d06f612ec2078415084e12ac55788ad1a8e038413580be800b0aac078861f0a7630f411483d9000a04740d5c1ab1681047661e811d03c3317c0408b5a823b07b409a810f166202045dd400595ba2c4457a8b17005e14441cd81e103aa18142b387590de21c6c08e800506f62abc12a840f01c202fa114cc3d055603c430f853b04c60e3c57483d316d62eb411480ab16b508a601483d300ca1b4c38e83a7026a2e0a055cc89178e04cc05541358736063a078c2ab0a7603c41148a9f16822d6c5ab84c507a60e6c2888b4d03c60b147e38111165a04d4598422981e20aac29d8229049a0a3c5d58add16222bd45868b170a2207541cd84110c0a0c6c1ba424d898a03c2114cbab01de1314574853b05d600a41cd808118b63174208846909b6010418c8123177604d45c540f1855614ec61e80f1153e2d045ad8b57031b0e6c0f6824c81e330f4155853b007a08a407883d3031a0bae0408c5e831b06340d5c0811831063601e851103da0f841bf81ed0a2202045ed8c5a81e32b745888af5161a00bc28881d503c20e6c2088bab06f222ec0d587190e3e0964005818d1962333c557838b157e044c2358ee701e108a65748c4d175a0f4c61e822907c214445c1839b090d08a61758d49072a08a21f0c39b17b6121c5ca41858cc63e6430f82b709e60d5c22386c10d8a14ac4d9867b115a3d4c0c243d9841239f21c7c3f3007a16040f8801700320e3c06f813f00890e3e69d8dad0b6a3e02131c03d1add04d607084811ff23df40478e3f027204d413184010707011c145437f872a3522175c0e11a760fe2155c06b188d0a5e68285bc80eb358462c406b86fe01d40358e7284fb03240ce423184623f0203ac07504fa067e0cf8b4a84fb01d40ff8cf084af175c11a4075a06e2d2c12b80751be20a3a12bc0750323339c574412981c211e40478e7f1b4d01d603a8297040e095c1fd806b06fe0c5471e8d39025209f40c88c1915ba2e0c5da8c2307820f4c6ae419187f634e40948e3d062a30cc57481e307a602ac5c4810903210a5e76d8075062a095c035837f18662ba413e8c3d071e2dac6268191182109f61cf8fb684af001c03a424d824e063a114cbad187a) (ReplayFast.packedGroup 6 0x216042827f050e0114019803d000a00541728b72810b0214002801500660ce4022819309f2080c43c83f3007a15040cb81c105ca387c1458269083e081c02580c7019603242d3864d1e1e0b1420681010766117c70787fa810b001400a820300660ce40774045800a0054101803310f20ce42a08293010a107c0778165017a0584659828b027e011404a82cc82c30fcc341814502c217542158eec82c3160432682b5039103be36781c0819b08dc05440bd84d2197c3004085800a00f400a8203006621e404283451ffd02160028033002a0ce427a83f30b02021416c8186810b001400a8203006600f400288791ffd00ce00280150406150429180331e52021405e80cd19ae13f41018581056236bc00c805b1e3204040e340cd802a02f4066816106860c8c80380ee8327089c0fa8b7917f505860028015040600cc79480cd017a00f40b087a506d105860028015040600cc7948d2f0a46033405e84f90a8202141f9858103fe001c1a7824702a633ac0e782eb02022522066c005002a080c01980bd07e61604066824f062a03be10380a0819b00142a08523010a033410183f3007a1604077864d1f3a3c4c0e785c10516025416182530fbe077418040ef800a080c76140cd840609fc13081610c9a0b0c18040bd800a148c019801504063ca4066860f01de02f41a28382817b00146f8820300ce1504291808504063ca42c082b11b5e005c00c8f19083e3974789864d0cfe211c61c80bd0f621ed411f87bc81df0054077834507060012077c005002a080c0198f2909ea03ba0b0c20303720c0c00c82c30c62390a077c0150066160400282030b5619347948d2f0a4603343078df106ea1ddc1bf8161109a06d418040cd99ae0592019c0050a460fcc00a85810766167401980cd03260ab427e8679039e03bc30980d706aa0a640d6836f1cd6348a0c9c581007a013c025831302f632cc1b784c1008d0596130835101ce0aa2066c581002a00cc00280cd01de0ecc10183f3007a013c025831302be03a414581931e31057e2178efc81df001400a803d0b3a080c13087a5061503361d983b707e603bc6f882710542335c33f8f130856011c2678cb3019a04fc1458351055100ce00a83170066057c27b4033800a148c15586130b020fcc18b88210b3a0ecc1db838f02ca0da435e80330cee00740c98f13051610b42068e53083d05961c782ab0b020fcc18b8821000a00f429180150406001c0b2826706363c6478a828b017603741c4846d02a50596002801505560c5c1aa8d2f000e0e3c291861307be0ecc1db841f1b6e059410680e9003a032c07c810103850e3e00280150b020fcc18b8821070700f410183798096037e06f80491e2a32ca155c2ab062d0236541808d15090c5e002859d07660edc2918015062e184c1bc84f509ee1afc29780330cee19ec20f801d03263c4c726828a86f300142918317002a184c2ce86c51a5e14941018379064f0c9c61c4379800a0054101825286eb30e4101832684e709cc3624327946227bc11f89b6862f001400a82030b3a098418542cd8b4e197c18b42cb85b21a0c26b42b188f61662066c261036a0332150c3b307e616040e783cd0b8237cc691422799ee300a0fac4e509ba2fe20f9c94912b61a8c49240ff86fe252405ec2b100bf2b140848b74806719dc33d8f131c92008c04a8409070500560028ce707e600540028523017a00f4019858101fe344c410825f1a760d8c6db817f0a4609cc0fa805f03e6071a0faccb303ea3c5207fc015017a00cc07f822684e726cc6db40ff9b6e0014291803d1a7609cc1f985410b020b2c78a9009196603fc0f982df05420b6c61742cb8a4615041f985810b42167c0428374844f02f4019822683eb06cc2d0859f087a05820e3c41f0cc9058601e802302c2390a0d6c03d00a102f605e803307e600f42c0882104c6097a05ec03d000a005401980bd036a012c6b781f500ba028205ec005002a0fcc01e85230066071c2ed80e1059a06b42ce87db03b222d400b80bc835b00142c08fd7059606b2166c5810366167c1c582df04ab1d9416641c7800a0054291854107e616042ed89b301c2035c2cf859d010a06b616f82db1879035e36281c70d7d031621680d6811b1a44543408580be021200ac3f3007a001404680330b020c9c1a68d1904e6012c00a85a50b9a172406283b304aa06b407d82d9027632cc6518046864f0fcc01e8005064e02340198581009606f45a38193035a26d469d8cb305b20cb40c384f51bba0de21a6c29f00950b5616a8c3c864f00146db808d006606b406f83271a6201248094327800a0fcc019808d1b6e06b42a083270ca20d344d9837983e60de46264327807a160477d8dbd064e066400a86bf0eda19ec0238cb2864f16042d283b707e640dc193837583e60b7c166c2a1059a30ba0d6c115035a0a840108e90835b107c0d642d3943a284c1698a36868f24bc1a38ab3024a2c6a099c13315e90d362c086510c8a385c12a8d64864f2d1c1f980f901fa370c69183c2862b0fcc16c900685bf395419382ba859b0b7c484890f059a242a0c1c18314b2062a03dc8d9129a252c4a7845f00f623fa174c0291fa10b265d58bcd190e0c6458b41c988fa07220e6c26b03990b1e41a823d90860b1c41141498292090c11b8a008293272411e89d681ff)))) (q (q (ReplayFast.packedGroup 6 0x35c01f8339006e02b406980bb8b723372056c033008a0fec0a7803f206e13dc2a481590d8500fe06b8033008a005403583fb029e0014095822300ba3c44290903703262fd427c81f51d3a089401f80dd04f227542d180ad03b206f46f280bb022a093201fcf110a4203cc10182e5007e0ecc17b80fe81af0014019804507f616040a7822302c61dfc81b80d70c1604fc1454163800a00cc02283fb044614840b18037009604fc1868cdd05160a9c2dc4163802a01ac0b18af918f5058e022803307f615240acc56d1ae1011600a806b008a1604019800507b61d347888074808b00cc0028f1100d600540228074829f05641ff413187aa0cea081c4e90639034601680d080b3016419e40ef99ae03ba080c3d305d103ce290837081970f3c22640c787a2149a060c057020502461eb8318808b011400280330a4207e47328dcb1bf60bf41bd8033000a372c73281731a3501de0128b92808b00cc0028f1101e500fe29082031c420702019c06b002a01dc0198015018e00fc35680450cb200142c083fb0efe174c2dd8eff206e12fc1b04077808a032a01fc091007e01dc00280330b0201ac00a80c70cb219143288c75006e08641d88eff037606c4723804a807f024400a80c70066196400285810d5201dc1fd877f039e16ec77f854b037a00fc0cc407780d600542c080050122071c03b4091800a339c04840b3879e05a2048c5810066031c2ce859f000a191432c809100ba1dfc0d780371aaa3c4c61e840b03ba0b6a048c01500d601de03a8045800a07e400a80c7006616040bc86ad008a37ec2dd8eff037501160bc8033002a031c35685810ba60efc2ce800506b60d2c0fc86451e2601146d185bd01823bfc04883b8806700146738033018e001403b805d026202cc080814e8167001400a80c7006601dc09880b302bf0fec2c08821206e06d2059c59d016504c60fc8fa280ef01ac00a807700e904062c0851d0a46167412d407780ee0fdc0198015018e00142c081f9104237c402288390b7e3bfc0dc407780d6005403a8033018e00142c081f91be201dc6fd81c1104220e203bc00503f200cc00a80c702be3b0441c81b91dfe01142de4033800a339c03b8015006607c41cf8ff510a100ce03b816300d600540638005006601740808c7507ee08641d88eff0376080c056403380d60054019807482031b3c67f85ed032e070433385a3048100ce0b1806b002a00140fc80070376070477f86cf04323fd4019407782c601ac00a80c7000a16040e381ad039201741fd8077020231ec0fa81cf1d3a16ec2a582250b96173c01f86670262083c0f98b6f160d07d67608331065e1b1a080c1c704060cfc1728eb50f3a13e417b810103e501de1fd805d000a031c3678cff0bda07047278283032e168c0ec8667026201da0e4c581000a058c07981c787be3ed20d6d03701e705e407941638b0201ac00a80c70b3a001428e852302c6096c02e81ad038e01d20b1c005002a01ac06381c70b3a058c059c58107f606bc05985d2838f38d406341c39c9e34ea0a7c0371c7a053c0dac367032e0da2065c0cb00e906b62c0805b07be096a0b1cce700e905866b98e7482bf0a141928321052d054e6d18fc080f320841ae8078827f00dc74c828304f9042e367839f136a3a5a063c00519ce005473980c681bb037461d40c7818e03ce00a822881d30cdc16940dd9862079c57340cb99ce0012063c015000a16040fc8f8f0b4e147412980450b7e3bfc2a58a7903720a241cf80490099011600281f9002a08c2019c41b1611005629d8014802f0a242198046802b005401981f1000a011432b882d0cc60fcc30f87f70c96197402d801700ba11cc2a085d50856397424f8419099e031c3c785631a321ddc62282db03f20282063c58107e600cc01e8015008a192c32e80050a82175421584730596011c7ff4045802a00cc0f8805d07b6001461b805b014200541ed8b4900670114019803d002a0fcc0028581018e032c73e88210406097a065c005002a0f6c2a0858106ce0cfc7c985231a8e06bc05040c7800a00542a080c7056e148c6a38e38818f00141f9803d008a00cc0638d3b065a0d8a063c203068a0de205ecb6b07962a7a022c033017a017402d80a1007a00540638005008a02f430f87f70cae006469d882d0196037424f8da11a3206f206ecbf10eee34641638c448197001400c803d0b3e0312063c0bd00b6017401980a1002a031c00282b70a4613cc13940c98f0e2c5a063c005002a0f6c02280bd00ba016c1e380c9018e006401e81bd00963d6425540c980660282063c0050a4602f402280150c3e0fcc2c0860d018e06dc16f8893188a08f440d40c7800a006401e80c59a7635bc71540bd87e6001400a83db0a8216044278daf012b11dc23a8f130b49017e04a805f021e042c55a409596d61384587408589c23172022c005002a16041018f3c80670fcc01e8005002a187c1ed85410b0207e40ff838d000e37c47078c3700660c1473e824b02a6148c325884f1d8213ec64d85d5002e0064212830f008a16d471580dd0189011600c81b9053e058c3e68ba7021e2b62019c3db07e616040fc838d1c1e208473e852306ca150414e8d47070e36aa00ac015006601140428005067213f4002820307e600f42a0819703820b94134804b01d23d7421780f302bd) (q (ReplayFast.packedGroup 6 0x192c331865d149e175478981951b42127c5f884bf0305007600980e100e60074149802104ca13d40c1402181c22d1200ec013002a001400e82671a1a35bc312800f007a0ff4116401d89ea001403980150b3e01e40ba8013015a34742bb802101c2164a009c013002a008c33180ad00e60014115801d02ea30f40248d1b093e05f40bf8ff700a2017c4ff89770472284202fc2d11452288c22a88a880a3229c4ad8455127101260028d1d015a346c3318c3d02ea0f6c5a382ef0132017c0244021987a01ac08e8084803b004c00a80230cc60f6c0568073000a347404a849d003a34641a6800f0119007604a8021093e198c61e8005003a166c05d80a9142602c41fe82d100a201ec50e40bb866e0b745c58415142902c65198373145d0076331801d1d6e0b6a035ca27059e285a009c0150046198c32580ad00e600141158d1d0b3e01ac0588d1b01ba095c1b183230372004c025817f187a02640248085017a16b2058c59f0cc6192c002822b029230f412b828f0041008e00a80b1015a001468e80bb0ae2395c0118d1b074206f205dc0ad000a347469784f50046346c0de81c10a52080c10c8347129102c600a80ad00e600141158d1d0b3e34bc27a841f140a15dc0668a5c80f3005403c80ad815a32fc71081c2815b14842cf8cff0d9e035a054c0951086083a04cc949144e0b4450b407b80f60e1424a409586fe0254351869b152d02561bf8a390d2e28d2046c005007a360c1fe859b0395007675a81bf05b6007407c87f680f7198c0d187f680f3001468e802280e707e40568ea680d7198c32587f708f2179a028ca2d14a21a6452a404992b61a5c4af40239a5e13d41bf402192b601cc4924015800a0054290802307b616943148583078a01140d28e6518a60084024857115f220142a740499c42393c69d8cfc8047005478280051cca08ac10281df034a008c745805100ea30f46298d2f09ea0124502823b136d012627a8d2f00920e5c5248a05150e02342b685b314fd014629080450041012657f8c691a9e31b2011c0151cca1484002822b18a634bc27a85251da238847278d3b1ade39dc7d38689015100861ce803d0d92014459380e71f0a328a00ac02107b600140118e8b002a314c02484ab04de0e7c7fa80ba80930f6c1e28094802b0054011806b000a008440283db007a34ec1b18287009605fc02484a7095215d43f783bb072501ae011801506b201ac1cf81f919720db4715406b83f2008c1a4803d06f1008e629802107b600140358af911261a2c6ff862906621a140ab82870b4a3fdc2e885c90b9e06cc0ed83fd007a008c6b7809880d701ec002806a8043339c00a802100f203144028005045e153403a8c3d18a6037c0ef80b081bf2014002822f01ba0d8c1918b4b189218f450540dd853a035e6c08d3a816304cc05880d304f614cc50340d3962a02045af40c580f207e405640bb94a229543488a52815b0d24019c359006501e66738021002a01e403d81f9000a08ac0ef83fd187a314c57c88930d1618a434282850c5615340e585a1043202b419b89a304762802056cc6b18ce353c57d407b99ae042a03cc00504a601e47a48149186501e612980ef15f230e4002822b029100866738015000a00847458cdf007a01e40fc822b015a34ec69784f506c60a1c18f83230336012c6b7804900f62d1c07b8810815b0054010807903f200f428e8523036e34bc27a8c3d1a76012c6b783630f260c7c48688111c2e03ea03cc03d0042337c27a85a70a4614740028e8b002a0314025801d0f260b14629809f05c10086002802100d607e41158d2f09ea14943448c3880d7335c02286cf007a06f4294860d0c2a0e4c2e68283086501161d783bc8043169c29182530c1a34bc27a8525064d005600a8345040600841a88da301be3cc200ac203002a00142d3852300d609fc115860f008a274457c406b804201ac0b2815280d7080c2d385230c1e3cac0098fc08043080c2d385231fae001401083db1e7a23ec0ab83c91c62161425484051ec61314115806b06a20d140be80f91c920b0c0ee830880d72be4022c149187100ce06f819c8043080c0108351068a39241bc4021802a080c2d385230c1a34bc27a852506e900561018f8c800b160400280330a4234a4022805d044600fc05680150042194414d85a31aee0a2c6c1834d0381008601980050a4234a4022803f002a01ac095833907f619e42a485811ab202b403c80211382393c12f40798cf2088c1d28d77051501ae33c805d0b0213c40a1877d079a0cd200ac03f0066011400a806b0b02053c002812b00ba34a4788807901ba02ec5fa836704f213f406980f301ae31ea079c14b0399035e2c0876511ce07cc2d185ed04b5034e03c8033000a011409580bb06ce160401f80ad029e088c7888d77051600dc38b834d0576095205dc0451c7a00fa03cc5810066011401f80ad000a088c6bb8078815b0fec11282ec80f314840cb828a807f00cc022858107f600140958d290a4200fc41080ad067202ec32886450d721adc2ea807906c2354414e81c10b4606bc20184070eb902ee0198005008a04ac29080ad067216041fd803f1042053c782807906c215841528e4f09ee02ec0aa40798b0202b402283fb00f200fa056c033008a00fc002812b0a42057a01fc033008a0fec0a780050a42) (ReplayFast.packedGroup 6 0xde674847f027600dc6ee404589e233a407083af0766062c33e835d0339010e22c80a68047008c619403f845609ec47e402380462ba201cc411073614340b44037819e3832012c51b057e06aa011c0011c7a008a00dc411191a0402000c0011db6006a010c2170041006e5748c330092006c000850b18a5006e02480390036323c63f8fcb172e107c72b84110aca31cc7e38f9b048630f41ab8a2e8037012401c8001007e006c64b8d2f190e0fac20880251fe20b22012c46900aa04dc6a28ca5173e00941d7812303be032a00dc01b00f23f2c6b88d41072a036401b8b95178610544f940378052104426d8091008204245b8401b806e017409b8d45194a1e1420f83af0776010c2908d41003634ec6fd804502ee080c3288d19168e0582021c1370f0a2eac0348c4908520e5c014841109b63e6c2308c3d01b2010a034c07103c6307a024c13d007330cc011c081169500761cd8130800330cc00e800119c206a200ec01d00d2067a00ec06900023384064800119c20f440348c4b003a395c03a802300722abc54f80eb0a0d00e627983d103d6020401c8c8d165a141c20a84870e3e30f439b835700d6062c30180d908c5008e2798bf1004635ba00ec00119c201a400e8085153e2d6c0f5850d00ee30f4024839b090e05b4596810f01c62cc2042c00100f733840e2405199c22ba2024c36b009100760008ce100d200740288a9f16a62d6c0f5850d073205b403b8c3d021e0484598812916590146000801d19c201a4625808100ea01dc5888ff3187a14340f4839f10a2277c526842903660354521401d8afa0dac670801d00ee012610989f48003000462740218456280a000cc4900d20084625800100a2395c80b8c3d00f62d6c208850d010a012203dc6f5013901460288ce9075e025a028c36b182201446264001989611a4034802100f6405c61e863f014600045a940a3a02e30f431f83d10062311a04ed017187a18fc23483d1204e1d7c3b18201199e051a03dc0691696312c623807b1821026609280f0812f0e743648f1f19f6082a04ac4111d261d0402440858e86409a000cc8d0822136c024811b00021cea018c03500ae0f94018407b8b2227b46f58e9280630e5c4f680a31c52051a010cae900d201ec6258075018602045ab8031012a02041f28725007232345998020806301a40408b5700ea07ac0428031012b1c647bf403180620f940348725007232341c0408d880e102407e407b989600f403d801d00d20284574808581022d0428a8d6f030901ee01e806901422ba4010c1eb01022d5c010841109b635240b5839501222cc203bc4f306ae01ac28f8f9480e32c1c03b8c7080d713cc32d807080bf04e415980fa80a3143c525404988d20f5426d863f0921010e1ab86d8807310a45a94025804a2e7a011c03b007234c2010cb2d004a2d5a00ec1e503d62b7200acc4b008600541e98020802b0074011806b046619c400a868f000a3ce4812872f205e025c195895f009230f419b8a3906220c7c1b18a1b0546014445e809d155d014661e8121171101263318341084217ec2f88d9f05e22be2010c02100873b6c5744021803a008c03583eb0ce200540148043000a1a3c1ed8c3d03ce014419b8055177211c408780650da21b2c2bc80210d1637fc7458d1d04fe03a474785a4804308cc51c80371a760082021c0150d1e0014024801d004601ac1ed8663046619c400a800509c22a1c021805f188d0076379806b010a30f419b807b004619c400a868f000a023479c815109ea0072046c671189230f426e86a50f2a1cf469e8edb013d021612e807b80460054338868f000a01ec09b80851bfe1a1431580fa810b312409b895f02462e2470983bb1a7101ee62486710d1e00145dc81110092257a03ccfbb08e22f0a035c2090029017e097842914ed010e347878500863db40be839d0502185457c405182ae27ea024c68b1e920502011c00518a100861578362802b3b6c5a581c5002a30ca00eca871d1628c200ac1ff15d2001400e802107b61a3c0098c3d00520f4c011855108360e54024801500a632bc45c8f8b01b2039c028806b16d60f8c36986e100be2f146b18b9680bf2dac338805f165a0964488406b8d1e11e46568cfd0f2605ec04a405f8ce22dac1f186d10e5a138425e891104b22dc2028c3d3173a10543208e4105e501262a8841b072a0f4c61e8c23168232bc7c58b831fc21e0c11a8bb480470f4c002801d004230f43478013004607b40248b5919120144701818f0e32048408786db172e2f1410a80e107f231cc01e8d3a80a30e6c644404996961a3c009801d000a008461e802300a219c41ed804907a601ac0b3805f00e70e54070861b009901ae3388005004230f40f6868f07b601242888a8f13f6167c54c839b031e04841718b891a8628e202fcc3d03da02ac5cc847904b2048413b891080a307b40028c9300a2063c090810f173a2f2c0708c8b034e3c6c1cf803d071501461cd8c92804700143478013003a0f6c0248c29184630543388022809318a43428d1d1e69008e3028a9719be18543cd825080431a3c3318fbf03fa0d4c7ec86291c422be200ecae917561a3c009801d18fe308c2628c3d1a5e18f4093841119a100763478013098a30f46248fe11a9d00567458f4904a1004e6738c5300e6005400980e1003a))) (q (q (ReplayFast.packedGroup 6 0xe7c7fa8fc100ba269401d81f91d42153401b8a3b0ab228fa006cae90006000425b800d07e200f402783951dee31240fc8d3b009611cc27783db1f3238ac5a487f9003200fa006c4b700021c241cf805d1ab632e40fc8e2b1f323122005c57b08220f3c1f7805708d60164086808b00161b2c372873b0029002e1ea80c080072f840008c1115d2000c007800b0056098c2a8839f00ba063461e835301c2375405c818b1cf6010c5d784f480172ba46088003001e0f4c0068c710012320c070803d1cae34ec640801f0086002a00fcc3d03da0fe404f8134801b00d46f480ec80072f840008b8915d2003c608800308260f5c01784c5187a014436986e1004e036402983950341000e007800d15d230442a88039098a30f420d800301b21e22006c001001e2ba400f8c4d171200a4624841f00be0d4c209812300ae0e6c7008fc703121c7c3918bb90dc6333c6e88c4b02763dcc461808900de003202fc12307ae30f4288810480a30b541f18c3c80730024641401f805230546108b8308260f5c091839b1c023f1c38f81df0dc6333c7728c23003e30f41a98189176a04ec7b98e510301007e6108e010e3e333c209801f1d4230aa00fcc21003e3cda013c2d5051a30f2007c00f004e02842a88051083603b41ca8f2717e9009e000800f004e01442a8802b80ca32ba007cbe1004e0004028805b05ea16c413183db01c20fd40158a4f073e0ff42188d491baa110400780b909360e8c0e5402b8d9e3d8c05f4027804e00ac0008294804f2e2460880270aa2014402f806901da2fd401e855108360e5402980d9000630f40fe812d1ebe00e2034c551098a30f4034805301b2000e09083d308361904720800280d31544032c3950835017e0288be1005f00246274027804e0004028808117b9009e013806500d22f840fe83410cc611e41a9805f1fb217fc017828104e901a6028805b17fa01740284065982201446268b89187a07b40908134804f3044013806517c207f433183db06a63f6418385050652060407387111f910196028805b00ba2dfc605841502121d2202dc05d00b5009e608802700a101761cd8ef6804f009c61e805d08922f1c5cc8641082a096436986e105f5017661e81ed16d604d202dc00919210136026802d171101560288c48809b3134627839b1d0900fe11681c0805700045ee400b807e3c72001c2590052000c0528373001600aa024c1ef082e049401040458276011406788a2808b07ec3a540338066094a021c3531f4a03840a2804b00220be201fcf6f09e900e63318fc91f1e3aba017c00503fa0922012c05b19d2019c1d980ae80470f745a48de100b60fdc110821d07ba016c0e9858707e637842778b4905220884215815a804318fc1e785151d26008439083ab1ff500861e787451d25006e1cb8dc4802b010c7de40019866006c0118001002a0fc471e80050d1e009401083db09de11cc115827b102e0b9c0e58583087e10ac0e8402180463b6c00080250036008c00a8e3d000a1a3c017827b0072020472b80370846008201cc0230002005471e8025005e09ec00d80050d1e395c0b78037004100be00080250036008c00a8e3d007a0014017839d038a2d5c54f84111a92107c5968123007d00be5d5868f005e02045ad8b571682108c014851103aa00e2017cbab16222b74586816f0a220754017803988220df2012c0230002005476d80051c7a034a00dc01b186500861158a088037008c00d83db19c2000400a8f991c7a1a3c61e833700ea009401c8b31153e043c1e981e700520194369871d0042141c0d540219ace008201cc07b00350096277813b1fee061c1d482b9128900862778e3d01360384012810f0071006e0118001002a006c71e8b4a8037006c04081910045006e0118001002a38f4024804d083e01140108a9f16822d5c59681e30246006a010c0050042034a026ce3d057e071454f8b4116ae2cc40f181110035012676d8022806f26d47108cd71689008e6198c4f0002008c6708037083e01140248067009a119c535404d85fe28bc12289ac80931a3c61e86690c7629aa022c4110b2d00de000802319c2019c0ef8037202e119c0708c110a2a32142c783950ec2375438e814d017100de011806703be0384674800119c21a3c61e8669195e0cdc31d895d072a28dc642803702d6368445a82c114560b4450c826d053a1574200807d030500de61e863b0d1e19a400f8c21150a00dc80084f480470714011403992ba229c4928ea91292116c4ad40239c5e2d2a000cc3300463b6c0008c52806f30f43348fad02262572000c00109e2008c670803706ae3a8c5f88c4919c2107c2088939171204345dc40378002008c6708c49008a00dc01e80491cae1f442088c3d079e00e4016805503d218fc02e846b0eaa022c24b83950e7e01343708dcc80bb031c5e34055979207846484039879e2e6c5b88b990c7e11ac01c404989e233a409d826a806f01142088ce1083e13c401b87d1187a012431a805518ee2f045c9846b0eaa03c41ca85090a2a3dd460f827f009e34647274055879e13c401b8e3d17120e5c0688e0117922cc438c871f05ae1c946678bcb141e362424b4049879e1f4461e84f1009231dc5e08b930c7e11ac3aa808b005a298424b84591ce101261e78c3d00920e5c0688f0b179101265cd863f14d5) (ReplayFast.packedGroup 5 0x3384006c00300022ba4017800280131044059400397c2002400681ff001e020c001400d801a003e002800981060022001c00318c5003603f8003162900260048ce1001900266198c49001a0024005c00318a100260368009001e004c5e4800b020d004e0fd808f004a11fc6f18e7f01fa0af42e488b50b6e35b2007c1fb187a047c20884e90422006c39f871d003a003c1cb8de31849003e20884e903f630f4108873f0e621cec392811f0c7e1264284800f1bc615f2007c4e90a76003c2b88531095a311a007c1fb0c06119406c804b0022003c0fb8d82801f3d0405b40098012313a005c397073631dc72b8c90801310442748009072e0e6c6f1800f1849002627484110016004c004801c80272e6408c81fb002a30f2005c4e90aa214ec009800b1725004e27481fb187a03d40098b88801b01fc57440038006020c619800d00fe000a006c00d1bc62ba200ac4e90c7e045c24c850d1731000e0018be08027046406d802d09d20f3c2088397002a045c199871f0c7218fc39b8d11020500360018ae900aa1044006841103fe07ec61e811f1822006c627400d879e2f540ff8bff03f615ec61e863f0019003e74980098e3e333c10880088017045c0fd863f187900260fd8c3c80070004005815d00da00840308003001216c40b884b6801716c40058009002600840ae806d00c2000c242841f004e11a426d8411005207e42428171001e3a8401e84f5009e278c1ca80630081009e0fc8485172e05c42098ea1191200dc27a8d2f1bce323a010c00100261214004800b02ba01b42d8841103fe000c58781f909b605c4750816f006e13d452f84b7083d004e0ae806d00aa01840018009001600040fc8ea10025002600480011bc6000400481fb187a018402a800b00ae313c1e784110af618fc0068c2309b60eb2006c5151d2607bc779400993a6057403680030016015c2d8800100122c3c02a8b1309b610442bd83ad0c7218fc58b872918790026000800900b5002e036815d001a002c00fcde30001002e036815d001a33842d8800103f607fc005826301c232bc1cf8da11ade2714008803b0a9e02dc71f8f410dd1002e00f815d00da003400081fb187a07fc03080550042395c02287d100162f245cd80b518ed002e208801b17062ed4016800a80432e6460a80491921007e0ae806d001a154425b8551000207fc03381df0099006e0f7802080330f3c0184015879e006a006cae9000600342d880098aa200040048e5702e203b463b400d80062ba4006841100520f5c24285b1000212dc20f800f007a013c025839501b2106c77b837703f23a8438f8737170e314a007c0010e12)) (q (ReplayFast.packedGroup 3 0x40fd8c3d1b4a31240088c4b0c7e025400c8c24802307dc01940098022003c00680030002378c0018001001a07ec61e8c490c7e3eec001857d001202641cd80731731002631f80090027044c5dc40098afa0022008c00f001a000c67483b300261544030815d000207ec1198c3d002213d46978669189218fc4dd80870dba1bdc0eb8095189500466d2809306be370410d85b51ffe182c00880fd1de20392009c003001a003c009839f1fea00046f1836b002a13d4697857d148d00567ba821f1b81004e001800d001e0fcc0008ce9007a0ecc1da8d3b012616d46e084f51ef60a2c2a28047002e1714426808c801f) (ReplayFast.packedGroup 2 0x240028003000e00046be8be080130824001400580063b6c71740039696002c0028c4f000600340008009001e07ec0118c3d00220afc6248c110822004c00d4011800207ec0118c49187a30440248b88801f007c0014009801a003c00485510006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24064 : (runProg 6 (evenMask 217) (s24064,get4 s24064 0) p24064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h40 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6417 u21 21) u40 40) u85 85) u104 104)
  have u89 := (R (R (R (R Z6418 u21 21) u40 40) u85 85) u104 104)
  have u59 := (R (R (R (R Z6419 u21 21) u40 40) u85 85) u104 104)
  have u123 := (R (R (R (R Z6420 u21 21) u40 40) u85 85) u104 104)
  have u34 := (R (R (R (R (R Z7589 u21 21) u40 40) u85 85) u98 98) u104 104)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s24064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4336,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,(R (R Z5538 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u121 Z2093 121),(R (R Z7466 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2998⟩,⟨⟨(R u8 Z356 8),Z4670,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1380 91),Z5845,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),(R (R Z7804 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3252⟩,⟨⟨Z672,(R Z5109 u78 78),Z672,Z672⟩,⟨(R Z1547 u78 78),Z6981,(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u121 Z2516 121),Z3568⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5292,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R Z1787 u33 33),(R (R Z7202 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u101 Z2729 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4448,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1184,Z5674,Z1184,Z1184⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7540 u40 40) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z475,Z4728,Z475,Z475⟩,⟨(R u91 Z1424 91),Z6895,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2369,Z3280⟩,⟨⟨Z688,(R Z5136 u78 78),Z688,Z688⟩,⟨(R u91 Z1584 91),Z7026,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2580,Z3639⟩,⟨⟨Z894,(R Z5354 u84 84),Z894,Z894⟩,⟨(R u37 Z1873 37),Z7279,(R u37 Z1873 37),(R u37 Z1873 37)⟩,Z2798,Z4080⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4528,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1213 8),Z5761,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2228 44),(R (R Z7584 u21 21) u85 85),(R u44 Z2228 44),(R u44 Z2228 44)⟩,Z3180⟩,⟨⟨(R u27 Z518 27),(R Z5063 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1498 u85 85) u89 89),Z6926,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2414,(R Z3314 u120 120)⟩,⟨⟨Z758,(R Z5165 u78 78),Z758,Z758⟩,⟨Z1631,(R (R Z7087 u40 40) u104 104),Z1631,Z1631⟩,Z2632,Z3746⟩,⟨⟨(R (R Z935 u66 66) u84 84),(R (R (R Z5412 u56 56) u84 84) u120 120),(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨(R u101 Z1898 101),(R (R Z7362 u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2856 u120 120),(R Z4154 u78 78)⟩⟩,⟨⟨⟨Z247,Z4610,Z247,Z247⟩,⟨Z1344,Z5800,Z1344,Z1344⟩,⟨(R u44 Z2245 44),(R (R Z7664 u40 40) u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3203⟩,⟨⟨(R u68 Z602 68),(R Z5088 u78 78),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1514,Z6956,Z1514,Z1514⟩,(R u44 Z2441 44),Z3415⟩,⟨⟨Z783,(R Z5190 u78 78),Z783,Z783⟩,⟨Z1653,(R (R Z7151 u40 40) u104 104),Z1653,Z1653⟩,Z2663,Z3813⟩,⟨⟨Z1106,Z5470,Z1106,Z1106⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R (R (R Z7415 u21 21) u40 40) u85 85) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u57 Z2951 57),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4348,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1142 u85 85),(R (R Z5581 u56 56) u120 120),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2106 121),Z7476,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3089⟩,⟨⟨Z406,Z4688,Z406,Z406⟩,⟨(R u91 Z1390 91),Z5850,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R (R Z7808 u40 40) u104 104),Z2341,Z2341⟩,(R Z3260 u123 123)⟩,⟨⟨Z676,(R Z5115 u78 78),Z676,Z676⟩,⟨(R Z1551 u78 78),Z7005,(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2541,Z3593⟩,⟨⟨(R Z828 u72 72),(R (R Z5309 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1801,(R (R (R (R Z7219 u21 21) u40 40) u85 85) u104 104),Z1801,Z1801⟩,(R u101 Z2740 101),Z3877⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4464,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1196 u85 85),(R (R Z5702 u56 56) u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2175 44),(R (R Z7544 u40 40) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z482,(R (R Z4998 u56 56) u120 120),Z482,Z482⟩,⟨(R Z1446 u84 84),(R (R Z6904 u21 21) u85 85),(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R Z2379 u78 78),Z3291⟩,⟨⟨Z724,(R Z5148 u78 78),Z724,Z724⟩,⟨(R u91 Z1591 91),Z7037,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2590 u98 98),Z3645⟩,⟨⟨Z905,(R Z5382 u84 84),Z905,Z905⟩,⟨(R u37 Z1881 37),Z7296,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2802 u120 120),(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4544,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5770 u56 56) u120 120),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u44 Z2232 44),(R (R (R (R Z7606 u21 21) u40 40) u85 85) u104 104),(R u44 Z2232 44),(R u44 Z2232 44)⟩,Z3188⟩,⟨⟨(R u91 Z546 91),(R Z5067 u78 78),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1502,(R (R Z6933 u21 21) u85 85),Z1502,Z1502⟩,Z2421,Z3326⟩,⟨⟨Z764,(R (R (R Z5174 u56 56) u78 78) u120 120),Z764,Z764⟩,⟨Z1640,(R (R Z7095 u21 21) u85 85),Z1640,Z1640⟩,(R Z2642 u123 123),Z3752⟩,⟨⟨(R u91 Z973 91),(R (R Z5427 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1903 101),(R (R Z7374 u40 40) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2931 121),(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4620,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1351,(R (R Z5811 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z7676,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3208⟩,⟨⟨(R Z614 u108 108),(R Z5092 u78 78),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1519,(R (R (R (R Z6963 u21 21) u40 40) u85 85) u104 104),Z1519,Z1519⟩,(R u44 Z2448 44),Z3443⟩,⟨⟨(R u8 Z788 8),(R Z5199 u84 84),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1657,Z7173,Z1657,Z1657⟩,Z2675,Z3824⟩,⟨⟨Z1110,Z5479,Z1110,Z1110⟩,⟨(R u37 Z1971 37),(R (R Z7421 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2955 57),(R Z4264 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1146 u85 85),(R (R Z5594 u56 56) u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R (R (R Z7493 u21 21) u40 40) u85 85) u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u65 Z441 65),(R (R Z4712 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1397 27),(R (R Z5863 u56 56) u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2350,(R (R Z7812 u40 40) u104 104),Z2350,Z2350⟩,Z3265⟩,⟨⟨Z680,(R Z5126 u78 78),Z680,Z680⟩,⟨(R u27 Z1558 27),(R (R Z7012 u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u34 Z2557 34),Z3614⟩,⟨⟨(R u1 Z840 1),(R Z5328 u84 84),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1815,Z7244,Z1815,Z1815⟩,(R Z2776 u56 56),Z3883⟩⟩,⟨⟨⟨Z88,Z4484,Z88,Z88⟩,⟨(R Z1200 u85 85),(R (R Z5734 u56 56) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7569 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z3150 121)⟩,⟨⟨Z488,Z5021,Z488,Z488⟩,⟨(R (R Z1473 u21 21) u25 25),Z6911,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2388,Z3297⟩,⟨⟨Z737,(R Z5154 u78 78),Z737,Z737⟩,⟨(R u91 Z1598 91),(R (R Z7060 u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2594,Z3666⟩,⟨⟨Z914,(R Z5388 u84 84),Z914,Z914⟩,⟨(R u101 Z1890 101),Z7303,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2806,(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R Z4574 u56 56) u120 120),(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5783 u56 56) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2236 44),(R (R (R (R Z7610 u21 21) u40 40) u85 85) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3195⟩,⟨⟨(R u91 Z555 91),(R (R Z5073 u78 78) u84 84),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1506,Z6940,Z1506,Z1506⟩,Z2431,Z3372⟩,⟨⟨Z771,(R (R (R Z5179 u56 56) u78 78) u120 120),Z771,Z771⟩,⟨Z1644,Z7122,Z1644,Z1644⟩,Z2647,Z3775⟩,⟨⟨(R u91 Z982 91),Z5432,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u34 Z1911 34) 37),Z7385,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,(R u121 Z2940 121),(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4644,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1355 u89 89),Z5820,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u37 Z2291 37),(R (R Z7770 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3219⟩,⟨⟨Z643,(R (R (R Z5098 u56 56) u78 78) u120 120),Z643,Z643⟩,⟨Z1528,(R (R Z6970 u21 21) u85 85),Z1528,Z1528⟩,Z2471,Z3489⟩,⟨⟨(R u8 Z795 8),Z5215,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7180 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2695 u84 84) u120 120),Z3858⟩,⟨⟨Z1114,Z5492,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z7438,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2975 121),(R Z4292 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4408 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1180,(R (R Z5648 u56 56) u120 120),Z1180,Z1180⟩,⟨Z2150,(R (R Z7504 u40 40) u104 104),Z2150,Z2150⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z455 u89 89),(R (R Z4720 u56 56) u120 120),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1402 27),(R (R Z5871 u56 56) u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2355,Z7836,Z2355,Z2355⟩,Z3271⟩,⟨⟨Z684,(R Z5131 u78 78),Z684,Z684⟩,⟨(R u27 Z1565 27),Z7022,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2568,Z3632⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R (R Z5336 u56 56) u84 84) u120 120),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u34 Z1821 34),(R (R Z7268 u40 40) u104 104),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2784,(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4506,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1206,(R (R Z5749 u56 56) u120 120),Z1206,Z1206⟩,⟨(R Z2222 u123 123),(R (R Z7577 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3172⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z5033,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1489,(R (R Z6919 u21 21) u85 85),Z1489,Z1489⟩,Z2401,Z3306⟩,⟨⟨Z753,(R (R (R Z5161 u56 56) u78 78) u120 120),Z753,Z753⟩,⟨Z1622,Z7076,Z1622,Z1622⟩,Z2624,Z3729⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R Z5400 u84 84),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨(R u101 Z1894 101),(R (R (R (R Z7324 u21 21) u40 40) u85 85) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2850,(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4592,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1324,Z5793,Z1324,Z1324⟩,⟨(R u44 Z2241 44),(R (R Z7652 u40 40) u104 104),(R u44 Z2241 44),(R u44 Z2241 44)⟩,Z3199⟩,⟨⟨Z565,(R (R Z5081 u78 78) u84 84),Z565,Z565⟩,⟨Z1510,Z6945,Z1510,Z1510⟩,Z2435,Z3380⟩,⟨⟨Z775,(R (R (R Z5183 u56 56) u78 78) u120 120),Z775,Z775⟩,⟨Z1649,(R (R Z7147 u40 40) u104 104),Z1649,Z1649⟩,Z2656,Z3794⟩,⟨⟨(R Z1013 u4 4),Z5464,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1915 37),Z7407,(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R u57 Z2947 57),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4662,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1364 27),(R (R Z5839 u56 56) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2311 101),(R (R Z7774 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3245⟩,⟨⟨(R Z666 u78 78),(R Z5103 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1535,Z6977,Z1535,Z1535⟩,(R Z2485 u104 104),Z3512⟩,⟨⟨Z809,Z5278,Z809,Z809⟩,⟨(R u34 (R Z1735 u33 33) 34),Z7193,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,Z2700,Z3862⟩,⟨⟨Z1134,(R (R Z5503 u56 56) u120 120),Z1134,Z1134⟩,⟨(R u101 Z1999 101),(R (R Z7462 u40 40) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2979 121),Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4340,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,(R (R Z5555 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u121 Z2096 121),(R (R Z7467 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052⟩,⟨⟨(R u8 Z361 8),Z4672,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1381 91),(R (R Z5847 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),(R (R Z7805 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3257⟩,⟨⟨Z673,(R (R (R Z5111 u56 56) u78 78) u120 120),Z673,Z673⟩,⟨Z1548,Z6986,Z1548,Z1548⟩,(R u121 Z2523 121),Z3572⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5296,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1788 u33 33),(R (R Z7207 u40 40) u104 104),(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u101 Z2732 101),Z3874⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4454 u56 56) u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1193,(R (R Z5676 u56 56) u120 120),Z1193,Z1193⟩,⟨(R Z2168 u98 98),(R (R Z7541 u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z3136 121)⟩,⟨⟨Z478,Z4730,Z478,Z478⟩,⟨(R u91 Z1426 91),Z6897,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2376,Z3283⟩,⟨⟨Z689,(R Z5141 u78 78),Z689,Z689⟩,⟨(R u91 Z1585 91),Z7030,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2585,Z3641⟩,⟨⟨Z896,(R (R (R Z5369 u56 56) u84 84) u120 120),Z896,Z896⟩,⟨(R u37 Z1876 37),Z7282,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2799,Z4088⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4538 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1215 8),(R (R Z5764 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u44 Z2229 44),(R (R Z7585 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3181⟩,⟨⟨(R u27 Z531 27),(R Z5064 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6928,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2415,(R Z3315 u120 120)⟩,⟨⟨Z759,(R Z5169 u78 78),Z759,Z759⟩,⟨Z1634,Z7089,Z1634,Z1634⟩,Z2633,Z3747⟩,⟨⟨Z936,(R (R (R Z5413 u56 56) u84 84) u120 120),Z936,Z936⟩,⟨(R u101 Z1899 101),(R (R Z7371 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2857 u120 120),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4612,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1345,(R (R Z5803 u56 56) u120 120),Z1345,Z1345⟩,⟨(R u44 Z2247 44),(R (R Z7665 u40 40) u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3204⟩,⟨⟨Z603,(R Z5089 u78 78),Z603,Z603⟩,⟨Z1516,(R (R Z6959 u21 21) u85 85),Z1516,Z1516⟩,(R u44 Z2442 44),Z3417⟩,⟨⟨Z784,(R Z5191 u78 78),Z784,Z784⟩,⟨Z1654,Z7158,Z1654,Z1654⟩,Z2667,Z3814⟩,⟨⟨Z1107,Z5474,Z1107,Z1107⟩,⟨Z1958,(R (R Z7417 u21 21) u85 85),Z1958,Z1958⟩,(R u57 Z2952 57),(R (R Z4240 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4354 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1143 u85 85),(R (R Z5582 u56 56) u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2109 121),Z7483,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3096⟩,⟨⟨(R u1 Z411 1),(R (R Z4694 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5853 u56 56) u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2342,(R (R Z7809 u40 40) u104 104),Z2342,Z2342⟩,(R Z3262 u123 123)⟩,⟨⟨Z677,(R Z5116 u78 78),Z677,Z677⟩,⟨(R Z1552 u78 78),Z7008,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u34 Z2547 34),Z3596⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5320 u84 84),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1811,(R (R Z7230 u40 40) u104 104),Z1811,Z1811⟩,Z2753,Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4468,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u85 85),(R (R Z5703 u56 56) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2207,(R (R Z7545 u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z3143 121)⟩,⟨⟨Z483,Z5013,Z483,Z483⟩,⟨Z1457,Z6905,Z1457,Z1457⟩,(R Z2380 u78 78),Z3293⟩,⟨⟨Z726,(R Z5150 u78 78),Z726,Z726⟩,⟨(R u91 Z1592 91),Z7042,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2591 u98 98),Z3647⟩,⟨⟨Z906,(R Z5383 u84 84),Z906,Z906⟩,⟨(R u37 Z1885 37),Z7298,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2803 u120 120),Z4112⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z4546,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5771,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u44 Z2233 44),(R (R (R (R Z7607 u21 21) u40 40) u85 85) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3192⟩,⟨⟨(R u91 Z548 91),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,Z6934,Z1503,Z1503⟩,Z2427,Z3327⟩,⟨⟨Z765,(R Z5175 u78 78),Z765,Z765⟩,⟨Z1641,(R (R (R (R Z7099 u21 21) u40 40) u85 85) u104 104),Z1641,Z1641⟩,(R Z2644 u123 123),Z3753⟩,⟨⟨(R u91 Z977 91),Z5428,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1904 101),(R (R Z7375 u40 40) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2932 121),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4624,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1352,(R (R Z5812 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u37 Z2285 37),Z7678,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3209⟩,⟨⟨Z618,(R Z5093 u78 78),Z618,Z618⟩,⟨Z1520,(R (R Z6965 u21 21) u85 85),Z1520,Z1520⟩,Z2451,Z3445⟩,⟨⟨(R u8 Z791 8),(R Z5201 u84 84),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1658,(R (R Z7175 u21 21) u85 85),Z1658,Z1658⟩,Z2676,Z3830⟩,⟨⟨Z1111,Z5481,Z1111,Z1111⟩,⟨(R u37 Z1972 37),(R (R Z7426 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2956 57),(R Z4278 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4368,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,(R (R Z5604 u56 56) u120 120),Z1147,Z1147⟩,⟨(R u44 Z2130 44),(R (R Z7495 u21 21) u85 85),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u65 Z443 65),(R (R Z4714 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),(R (R Z5864 u56 56) u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2351,(R (R Z7813 u40 40) u104 104),Z2351,Z2351⟩,Z3267⟩,⟨⟨Z681,(R Z5127 u78 78),Z681,Z681⟩,⟨(R u27 Z1559 27),(R (R Z7013 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u34 Z2558 34),Z3616⟩,⟨⟨(R u65 Z859 65),(R Z5331 u84 84),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1817,(R (R Z7257 u40 40) u104 104),Z1817,Z1817⟩,(R Z2777 u56 56),Z3886⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R (R Z5739 u56 56) u120 120),Z1201,Z1201⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R (R (R Z7570 u21 21) u40 40) u85 85) u104 104),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3155⟩,⟨⟨Z495,Z5022,Z495,Z495⟩,⟨Z1476,Z6913,Z1476,Z1476⟩,Z2389,Z3300⟩,⟨⟨Z739,(R Z5155 u78 78),Z739,Z739⟩,⟨Z1606,Z7068,Z1606,Z1606⟩,Z2600,Z3670⟩,⟨⟨Z916,(R Z5390 u84 84),Z916,Z916⟩,⟨(R u101 Z1891 101),Z7304,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2824,(R (R Z4128 u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),(R (R Z4576 u56 56) u120 120),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5784 u56 56) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2237 44),(R (R (R (R Z7611 u21 21) u40 40) u85 85) u104 104),(R u44 Z2237 44),(R u44 Z2237 44)⟩,Z3196⟩,⟨⟨(R u91 Z557 91),(R (R Z5074 u78 78) u84 84),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,Z6941,Z1507,Z1507⟩,Z2432,Z3375⟩,⟨⟨Z772,(R Z5180 u78 78),Z772,Z772⟩,⟨Z1646,(R (R Z7137 u40 40) u104 104),Z1646,Z1646⟩,Z2649,Z3780⟩,⟨⟨(R Z985 u84 84),Z5443,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u37 (R u34 Z1912 34) 37),Z7392,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,(R u121 Z2942 121),(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z326,Z4648,Z326,Z326⟩,⟨(R Z1356 u89 89),Z5821,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2304 101),(R (R Z7771 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3233 u59 59)⟩,⟨⟨Z656,(R Z5099 u78 78),Z656,Z656⟩,⟨Z1530,Z6973,Z1530,Z1530⟩,Z2477,Z3491⟩,⟨⟨Z796,Z5221,Z796,Z796⟩,⟨(R u34 Z1726 34),Z7182,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R (R Z2696 u84 84) u120 120),Z3859⟩,⟨⟨Z1115,Z5493,Z1115,Z1115⟩,⟨(R u101 Z1996 101),Z7440,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2976 121),(R (R (R Z4298 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,(R (R Z5649 u56 56) u120 120),Z1181,Z1181⟩,⟨Z2162,Z7506,Z2162,Z2162⟩,(R u57 Z3111 57)⟩,⟨⟨Z459,Z4722,Z459,Z459⟩,⟨(R u27 Z1403 27),Z6885,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2356,Z7837,Z2356,Z2356⟩,Z3274⟩,⟨⟨Z685,(R Z5132 u78 78),Z685,Z685⟩,⟨(R u27 Z1566 27),Z7023,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2571,Z3633⟩,⟨⟨Z883,(R Z5337 u84 84),Z883,Z883⟩,⟨(R u44 (R u34 Z1832 34) 44),(R (R Z7269 u40 40) u104 104),(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,Z2788,Z4054⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4512,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u8 Z1207 8),Z5756,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u44 Z2224 44),(R (R Z7579 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3173⟩,⟨⟨(R Z509 u66 66),Z5039,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R Z1494 u85 85) u89 89),Z6920,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2404,Z3309⟩,⟨⟨Z754,(R Z5162 u78 78),Z754,Z754⟩,⟨Z1626,Z7077,Z1626,Z1626⟩,Z2626,Z3742⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R Z5401 u84 84),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨(R u101 Z1895 101),(R (R Z7335 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2853 u120 120),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4594,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1329 u25 25),Z5796,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u44 Z2242 44),(R (R Z7661 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3200⟩,⟨⟨(R u44 Z578 44),(R (R Z5082 u78 78) u84 84),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1511,(R (R Z6946 u21 21) u85 85),Z1511,Z1511⟩,(R u44 Z2436 44),Z3382⟩,⟨⟨Z776,(R (R (R Z5187 u56 56) u78 78) u120 120),Z776,Z776⟩,⟨Z1650,(R (R Z7148 u40 40) u104 104),Z1650,Z1650⟩,Z2657,Z3799⟩,⟨⟨(R Z1014 u4 4),Z5466,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1939 101),Z7408,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2948 57),Z4210⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4664,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1371 27),Z5840,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2313 101),(R (R Z7775 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3246⟩,⟨⟨(R Z668 u78 78),(R Z5105 u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1537,Z6978,Z1537,Z1537⟩,(R (R Z2486 u104 104) u108 108),Z3515⟩,⟨⟨Z810,Z5279,Z810,Z810⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R Z7194 u40 40) u104 104),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u37 Z2703 37),Z3864⟩,⟨⟨Z1135,(R (R Z5505 u56 56) u120 120),Z1135,Z1135⟩,⟨(R u101 Z2000 101),(R (R Z7463 u40 40) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2980 121),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4342,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1140,(R (R Z5568 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u121 Z2100 121),Z7474,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u8 Z367 8),(R (R Z4678 u56 56) u120 120),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1387 91),(R (R Z5848 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,(R (R Z7806 u40 40) u104 104),Z2329,Z2329⟩,(R Z3258 u123 123)⟩,⟨⟨Z674,(R Z5112 u78 78),Z674,Z674⟩,⟨(R Z1549 u78 78),Z6988,(R Z1549 u78 78),(R Z1549 u78 78)⟩,(R u121 Z2529 121),Z3579⟩,⟨⟨(R Z826 u78 78),(R (R Z5307 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1797,Z7209,Z1797,Z1797⟩,(R u101 Z2734 101),Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4456 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,Z5677,Z1194,Z1194⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z7542 u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z480,Z4732,Z480,Z480⟩,⟨(R u91 Z1427 91),Z6901,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2377 u78 78),(R Z3288 u56 56)⟩,⟨⟨Z690,(R (R (R Z5144 u56 56) u78 78) u120 120),Z690,Z690⟩,⟨(R u91 Z1586 91),Z7031,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2588 u98 98),Z3642⟩,⟨⟨Z898,(R Z5373 u84 84),Z898,Z898⟩,⟨(R u37 Z1879 37),Z7286,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2800 u120 120),Z4094⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4540 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1218 8),Z5765,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u44 Z2230 44),(R (R Z7587 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3186⟩,⟨⟨(R u91 Z541 91),(R Z5065 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,Z6931,Z1500,Z1500⟩,Z2417,(R Z3316 u120 120)⟩,⟨⟨Z760,(R Z5171 u78 78),Z760,Z760⟩,⟨Z1635,Z7091,Z1635,Z1635⟩,Z2639,Z3749⟩,⟨⟨(R u27 Z941 27),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R (R Z7372 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2858,(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z272,Z4614,Z272,Z272⟩,⟨Z1347,Z5805,Z1347,Z1347⟩,⟨(R u44 Z2249 44),Z7673,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3206⟩,⟨⟨(R u68 Z605 68),(R Z5090 u78 78),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1517,(R (R Z6960 u21 21) u85 85),Z1517,Z1517⟩,Z2445,Z3420⟩,⟨⟨(R u8 Z786 8),(R Z5192 u78 78),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1655,Z7162,Z1655,Z1655⟩,(R Z2668 u56 56),Z3816⟩,⟨⟨Z1108,Z5475,Z1108,Z1108⟩,⟨(R u37 Z1969 37),(R (R Z7418 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2953 57),Z4252⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4356 u56 56) u120 120),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1144 u85 85),(R (R Z5583 u56 56) u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2112,(R (R Z7489 u21 21) u85 85),Z2112,Z2112⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u65 Z434 65),(R (R Z4696 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1395 27),(R (R Z5857 u56 56) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,(R (R Z7810 u40 40) u104 104),Z2345,Z2345⟩,(R Z3263 u123 123)⟩,⟨⟨Z678,(R Z5120 u78 78),Z678,Z678⟩,⟨Z1553,(R (R Z7010 u40 40) u104 104),Z1553,Z1553⟩,(R u34 Z2553 34),Z3603⟩,⟨⟨Z830,(R Z5324 u84 84),Z830,Z830⟩,⟨Z1813,Z7232,Z1813,Z1813⟩,Z2771,Z3880⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4470,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1198 u85 85),(R (R Z5713 u56 56) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2211,Z7554,Z2211,Z2211⟩,(R u121 Z3144 121)⟩,⟨⟨Z484,Z5014,Z484,Z484⟩,⟨(R (R Z1469 u21 21) u25 25),Z6906,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R Z2381 u78 78),Z3294⟩,⟨⟨Z728,(R Z5151 u78 78),Z728,Z728⟩,⟨(R u91 Z1596 91),(R (R Z7045 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2592 u98 98),Z3661⟩,⟨⟨Z908,(R (R (R Z5386 u56 56) u84 84) u120 120),Z908,Z908⟩,⟨(R u37 (R Z1888 u33 33) 37),(R (R Z7299 u40 40) u104 104),(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,Z2804,Z4116⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4550,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5775 u56 56) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2234 44),(R (R (R (R Z7608 u21 21) u40 40) u85 85) u104 104),(R u44 Z2234 44),(R u44 Z2234 44)⟩,Z3193⟩,⟨⟨(R u91 Z550 91),(R Z5070 u78 78),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1504,Z6935,Z1504,Z1504⟩,Z2429,Z3339⟩,⟨⟨Z768,(R Z5176 u78 78),Z768,Z768⟩,⟨Z1642,(R (R Z7110 u40 40) u104 104),Z1642,Z1642⟩,(R Z2645 u123 123),Z3754⟩,⟨⟨(R u91 Z979 91),Z5429,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1905,(R (R Z7376 u40 40) u104 104),Z1905,Z1905⟩,(R u121 Z2933 121),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z4636 u56 56) u120 120),Z300,Z300⟩,⟨Z1353,(R (R Z5813 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u37 Z2287 37),Z7680,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3210⟩,⟨⟨Z621,(R Z5095 u78 78),Z621,Z621⟩,⟨Z1526,(R (R Z6967 u21 21) u85 85),Z1526,Z1526⟩,Z2464,Z3449⟩,⟨⟨(R u8 Z792 8),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7177,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2681,Z3833⟩,⟨⟨Z1112,Z5487,Z1112,Z1112⟩,⟨(R u37 Z1973 37),Z7428,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2973 121),(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4396,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R (R Z5621 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z7497 u21 21) u85 85),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z447 65),(R (R Z4716 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),(R (R Z5869 u56 56) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2353,(R (R Z7814 u40 40) u104 104),Z2353,Z2353⟩,Z3268⟩,⟨⟨Z682,(R Z5128 u78 78),Z682,Z682⟩,⟨(R u27 Z1560 27),(R (R Z7014 u40 40) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u34 Z2560 34),Z3619⟩,⟨⟨(R u65 Z866 65),(R Z5333 u84 84),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1818,(R (R Z7266 u40 40) u104 104),Z1818,Z1818⟩,Z2778,Z3888⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4498 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1202,(R (R Z5747 u56 56) u120 120),Z1202,Z1202⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7572 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3158⟩,⟨⟨Z501,Z5026,Z501,Z501⟩,⟨Z1477,Z6916,Z1477,Z1477⟩,Z2392,Z3302⟩,⟨⟨Z751,(R Z5158 u78 78),Z751,Z751⟩,⟨Z1620,(R (R Z7069 u21 21) u85 85),Z1620,Z1620⟩,(R Z2618 u59 59),Z3726⟩,⟨⟨Z918,(R Z5394 u84 84),Z918,Z918⟩,⟨(R u101 Z1892 101),(R (R Z7312 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2830 u56 56),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4578,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1307,(R (R Z5785 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u44 Z2239 44),(R (R Z7620 u21 21) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3197⟩,⟨⟨(R u91 Z558 91),(R (R Z5078 u78 78) u84 84),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1508,Z6942,Z1508,Z1508⟩,Z2433,Z3376⟩,⟨⟨Z773,(R Z5181 u78 78),Z773,Z773⟩,⟨Z1647,Z7144,Z1647,Z1647⟩,Z2651,Z3784⟩,⟨⟨Z1002,Z5457,Z1002,Z1002⟩,⟨(R u37 Z1913 37),(R (R Z7403 u40 40) u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R Z4658 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1357 u89 89),(R (R Z5824 u56 56) u120 120),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u101 Z2307 101),(R (R Z7772 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3234 u59 59)⟩,⟨⟨Z660,(R Z5100 u78 78),Z660,Z660⟩,⟨Z1531,(R (R Z6974 u40 40) u104 104),Z1531,Z1531⟩,(R (R Z2482 u104 104) u108 108),Z3495⟩,⟨⟨(R u8 Z797 8),(R (R Z5231 u56 56) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z7187,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R (R Z2698 u84 84) u120 120),Z3860⟩,⟨⟨Z1132,(R (R Z5495 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u101 Z1997 101),(R (R Z7453 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2977 121),(R (R (R Z4300 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4436,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R (R Z5659 u56 56) u120 120),Z1182,Z1182⟩,⟨(R (R Z2164 u98 98) u108 108),Z7509,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z471,Z4724,Z471,Z471⟩,⟨(R u91 Z1421 91),(R (R Z6888 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2358,Z7839,Z2358,Z2358⟩,Z3276⟩,⟨⟨Z686,(R (R (R Z5134 u56 56) u78 78) u120 120),Z686,Z686⟩,⟨(R u27 Z1572 27),Z7024,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2574,Z3635⟩,⟨⟨Z888,(R Z5338 u84 84),Z888,Z888⟩,⟨(R u68 Z1854 68),(R (R Z7270 u40 40) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2796,Z4072⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4520,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u8 Z1209 8),(R (R Z5757 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u44 Z2226 44),(R (R (R (R Z7580 u21 21) u40 40) u85 85) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3174⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R (R Z5053 u56 56) u120 120),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6921,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2406,(R Z3311 u120 120)⟩,⟨⟨Z755,(R Z5163 u78 78),Z755,Z755⟩,⟨Z1627,Z7078,Z1627,Z1627⟩,Z2627,Z3743⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R (R (R Z5404 u56 56) u84 84) u120 120),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨(R u101 Z1896 101),Z7347,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2854 u120 120),(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4596,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1330 u25 25),(R (R Z5798 u56 56) u120 120),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u44 Z2243 44),(R (R Z7662 u40 40) u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3201⟩,⟨⟨(R u68 Z593 68),(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1512,(R (R Z6951 u40 40) u104 104),Z1512,Z1512⟩,Z2438,Z3394⟩,⟨⟨Z777,(R (R (R Z5188 u56 56) u78 78) u120 120),Z777,Z777⟩,⟨Z1651,(R (R Z7149 u40 40) u104 104),Z1651,Z1651⟩,Z2661,Z3809⟩,⟨⟨(R Z1015 u4 4),Z5467,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1940 101),(R (R Z7411 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2949 57),Z4220⟩⟩,⟨⟨⟨Z352,Z4666,Z352,Z352⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5841,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2316 101),Z7793,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3247⟩,⟨⟨(R Z669 u78 78),(R Z5106 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1539,Z6979,Z1539,Z1539⟩,(R (R Z2487 u104 104) u108 108),Z3563⟩,⟨⟨Z813,(R (R Z5281 u56 56) u120 120),Z813,Z813⟩,⟨(R u34 (R Z1737 u33 33) 34),Z7196,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u37 Z2714 37),Z3866⟩,⟨⟨Z1136,Z5507,Z1136,Z1136⟩,⟨(R Z2009 u104 104),(R (R Z7464 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2981 121),Z4324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4344,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1141,(R (R Z5577 u56 56) u120 120),Z1141,Z1141⟩,⟨(R u121 Z2102 121),Z7475,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3074 u59 59)⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R Z4680 u56 56) u120 120),(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨(R u91 Z1388 91),(R (R Z5849 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R (R Z7807 u40 40) u104 104),Z2339,Z2339⟩,(R Z3259 u123 123)⟩,⟨⟨Z675,(R Z5113 u78 78),Z675,Z675⟩,⟨(R Z1550 u78 78),(R (R Z7001 u40 40) u104 104),(R Z1550 u78 78),(R Z1550 u78 78)⟩,Z2537,Z3589⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5308 u56 56) u120 120),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1799,(R (R Z7216 u21 21) u85 85),Z1799,Z1799⟩,(R u101 Z2738 101),Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4460,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1195 u85 85),(R (R Z5689 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2170,(R (R Z7543 u40 40) u104 104),Z2170,Z2170⟩,(R u121 Z3138 121)⟩,⟨⟨Z481,(R (R (R Z4917 u56 56) u78 78) u120 120),Z481,Z481⟩,⟨(R u91 Z1430 91),Z6902,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2378 u78 78),(R Z3290 u56 56)⟩,⟨⟨Z691,(R Z5146 u78 78),Z691,Z691⟩,⟨(R u91 Z1590 91),Z7033,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2589,Z3644⟩,⟨⟨Z901,(R (R (R Z5378 u56 56) u84 84) u120 120),Z901,Z901⟩,⟨(R u37 Z1880 37),(R (R Z7294 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2801 u120 120),Z4096⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4542,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1229,Z5768,Z1229,Z1229⟩,⟨(R u44 Z2231 44),(R (R (R (R Z7597 u21 21) u40 40) u85 85) u104 104),(R u44 Z2231 44),(R u44 Z2231 44)⟩,Z3187⟩,⟨⟨(R u91 Z544 91),(R Z5066 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1501,Z6932,Z1501,Z1501⟩,Z2418,Z3317⟩,⟨⟨Z761,(R Z5172 u78 78),Z761,Z761⟩,⟨Z1636,Z7092,Z1636,Z1636⟩,(R Z2641 u123 123),Z3750⟩,⟨⟨(R u27 Z945 27),Z5424,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1902 101),(R (R Z7373 u40 40) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4616,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z1350,(R (R Z5807 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2276,Z7674,Z2276,Z2276⟩,Z3207⟩,⟨⟨(R u68 Z608 68),(R Z5091 u78 78),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1518,(R (R Z6962 u21 21) u85 85),Z1518,Z1518⟩,(R u44 Z2447 44),Z3441⟩,⟨⟨Z787,(R Z5194 u84 84),Z787,Z787⟩,⟨Z1656,Z7167,Z1656,Z1656⟩,(R Z2673 u56 56),Z3823⟩,⟨⟨Z1109,Z5478,Z1109,Z1109⟩,⟨(R u37 Z1970 37),(R (R Z7419 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2954 57),(R Z4256 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u85 85),Z5587,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2117,(R (R Z7490 u21 21) u85 85),Z2117,Z2117⟩,(R Z3100 u123 123)⟩,⟨⟨(R u65 Z437 65),(R (R Z4710 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1396 27),(R (R Z5859 u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,(R (R Z7811 u40 40) u104 104),Z2348,Z2348⟩,Z3264⟩,⟨⟨Z679,(R Z5125 u78 78),Z679,Z679⟩,⟨(R u27 Z1554 27),(R (R Z7011 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2554,Z3613⟩,⟨⟨(R u1 Z833 1),(R Z5325 u84 84),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1814,Z7242,Z1814,Z1814⟩,(R Z2775 u56 56),Z3881⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4480,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1199,(R (R Z5721 u56 56) u120 120),Z1199,Z1199⟩,⟨Z2214,(R (R Z7567 u21 21) u85 85),Z2214,Z2214⟩,(R u121 Z3149 121)⟩,⟨⟨Z485,Z5018,Z485,Z485⟩,⟨(R Z1470 u25 25),(R (R Z6909 u40 40) u104 104),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2382,Z3296⟩,⟨⟨Z735,(R (R (R Z5153 u56 56) u78 78) u120 120),Z735,Z735⟩,⟨(R u91 Z1597 91),Z7047,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2593 u98 98),Z3663⟩,⟨⟨Z909,(R Z5387 u84 84),Z909,Z909⟩,⟨(R u101 Z1889 101),Z7301,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2805 u120 120),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z4552,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5779 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2235 44),(R (R (R (R Z7609 u21 21) u40 40) u85 85) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3194⟩,⟨⟨(R u91 Z554 91),(R Z5072 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1505,(R (R Z6938 u40 40) u104 104),Z1505,Z1505⟩,Z2430,Z3341⟩,⟨⟨Z770,(R Z5177 u78 78),Z770,Z770⟩,⟨Z1643,Z7114,Z1643,Z1643⟩,(R Z2646 u123 123),Z3756⟩,⟨⟨(R u91 Z980 91),Z5431,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u34 Z1910 34) 37),Z7384,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,(R u121 Z2939 121),(R (R (R Z4176 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4638,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1354 u89 89),Z5814,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u37 Z2290 37),Z7719,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3211⟩,⟨⟨Z640,(R Z5096 u78 78),Z640,Z640⟩,⟨Z1527,(R (R Z6968 u21 21) u85 85),Z1527,Z1527⟩,Z2465,Z3472⟩,⟨⟨(R u8 Z794 8),Z5214,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7179,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2687,Z3854⟩,⟨⟨Z1113,(R (R Z5490 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u37 Z1974 37),Z7430,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2974 121),(R Z4286 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4406 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R (R Z5634 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u34 Z2135 34),(R (R Z7498 u21 21) u85 85),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3105⟩,⟨⟨(R u65 Z450 65),(R (R Z4718 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),(R (R Z5870 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2354,(R (R Z7817 u40 40) u104 104),Z2354,Z2354⟩,Z3270⟩,⟨⟨Z683,(R Z5129 u78 78),Z683,Z683⟩,⟨(R u27 Z1564 27),(R (R Z7015 u40 40) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2563,Z3620⟩,⟨⟨(R u65 Z872 65),(R Z5334 u84 84),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u44 (R u34 Z1820 34) 44),(R (R Z7267 u40 40) u104 104),(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,(R Z2779 u56 56),Z3890⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4500 u56 56) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u8 Z1204 8),(R (R Z5748 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7575 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3160⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z5029,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨Z1483,Z6917,Z1483,Z1483⟩,Z2395,Z3303⟩,⟨⟨Z752,(R Z5159 u78 78),Z752,Z752⟩,⟨Z1621,(R (R Z7074 u40 40) u104 104),Z1621,Z1621⟩,Z2621,Z3727⟩,⟨⟨Z927,(R (R (R Z5399 u56 56) u84 84) u120 120),Z927,Z927⟩,⟨(R u101 Z1893 101),(R (R Z7321 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2845,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4584,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1318,Z5789,Z1318,Z1318⟩,⟨(R u44 Z2240 44),(R (R Z7629 u21 21) u85 85),(R u44 Z2240 44),(R u44 Z2240 44)⟩,Z3198⟩,⟨⟨Z560,(R (R Z5079 u78 78) u84 84),Z560,Z560⟩,⟨Z1509,Z6943,Z1509,Z1509⟩,Z2434,Z3378⟩,⟨⟨Z774,(R Z5182 u78 78),Z774,Z774⟩,⟨Z1648,(R (R Z7146 u40 40) u104 104),Z1648,Z1648⟩,Z2655,Z3793⟩,⟨⟨(R Z1012 u4 4),(R (R Z5460 u56 56) u120 120),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1914 37),Z7405,(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2946,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z4660 u56 56) u120 120),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1358 u89 89),(R (R Z5834 u56 56) u120 120),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u101 Z2310 101),(R (R Z7773 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3239⟩,⟨⟨(R Z665 u78 78),(R Z5101 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1533,Z6976,Z1533,Z1533⟩,(R (R Z2483 u104 104) u108 108),Z3510⟩,⟨⟨Z800,(R (R Z5243 u56 56) u120 120),Z800,Z800⟩,⟨(R u34 (R Z1734 u33 33) 34),Z7191,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R (R Z2699 u84 84) u120 120),Z3861⟩,⟨⟨Z1133,Z5496,Z1133,Z1133⟩,⟨(R u101 Z1998 101),Z7460,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2978 121),(R Z4302 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4444,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1183,Z5673,Z1183,Z1183⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z7531 u40 40) u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z472,Z4726,Z472,Z472⟩,⟨(R u91 Z1423 91),(R (R Z6893 u40 40) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,Z7847,Z2367,Z2367⟩,Z3277⟩,⟨⟨Z687,(R Z5135 u78 78),Z687,Z687⟩,⟨(R u91 Z1580 91),Z7025,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2578,Z3637⟩,⟨⟨Z892,(R Z5339 u84 84),Z892,Z892⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7271 u40 40) u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2797,Z4078⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4526,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1212,Z5758,Z1212,Z1212⟩,⟨(R u44 Z2227 44),(R (R Z7583 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3178⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R (R Z5057 u78 78) u84 84),(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨(R Z1496 u89 89),(R (R Z6924 u40 40) u104 104),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2409,(R Z3312 u120 120)⟩,⟨⟨Z757,(R Z5164 u78 78),Z757,Z757⟩,⟨Z1628,(R (R Z7082 u21 21) u85 85),Z1628,Z1628⟩,Z2630,Z3745⟩,⟨⟨(R Z934 u66 66),(R (R (R Z5408 u56 56) u84 84) u120 120),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1897 101),Z7349,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2855 u120 120),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4608 u56 56) u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1331 u25 25),Z5799,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u44 Z2244 44),(R (R Z7663 u40 40) u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3202⟩,⟨⟨(R u68 Z596 68),(R (R Z5086 u78 78) u84 84),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1513,Z6953,Z1513,Z1513⟩,Z2439,Z3412⟩,⟨⟨(R u8 Z779 8),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1652,(R (R Z7150 u40 40) u104 104),Z1652,Z1652⟩,Z2662,Z3810⟩,⟨⟨Z1095,(R (R Z5469 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u101 Z1941 101),(R (R Z7412 u21 21) u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2950 57),Z4226⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4668,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 Z1379 91),(R (R Z5843 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2317 101),(R (R Z7803 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3251⟩,⟨⟨Z670,(R Z5108 u78 78),Z670,Z670⟩,⟨Z1541,Z6980,Z1541,Z1541⟩,(R u57 Z2490 57),Z3564⟩,⟨⟨Z822,Z5282,Z822,Z822⟩,⟨Z1765,Z7198,Z1765,Z1765⟩,(R Z2722 u21 21),Z3868⟩,⟨⟨Z1137,(R (R Z5517 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u57 Z2067 57),(R (R Z7465 u40 40) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2982 121),Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24064 ok24064)
