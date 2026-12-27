import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s38896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 1071977664975962192) (lf 57349)) (node (lf 8265006124671490523280) (lf 1144024266716463128) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9445602264933327044768) (lf 990890335050367008) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915977) (lf 8781641047976964751372) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110512261177481) (lf 117660831580246) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034123428) (lf 900818892124225566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 135805658841156) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 7305649331493499338784) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519223940) (lf 125357748936804) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16443220149) (lf 9298113878533520130106) (lf 16443220149) (lf 16443220149)) (node (lf 68725987057693) (lf 720650712538939400) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619388) (lf 8191201135623248773156) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12684861581) (lf 963865987433283630) (lf 12684861581) (lf 12684861581)) (node (lf 4362575901) (lf 98415418146824) (lf 4362575901) (lf 4362575901)) (node (lf 70925010214945) (lf 7305604284502109274124) (lf 70925010214945) (lf 70925010214945)) (node (lf 1157564758855778496) (lf 9445777897618454413360) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1335443) (lf 3244383) (lf 9445804944504986124382) (lf 1335443)) (node (lf 125906229469349) (lf 8486258964412544385052) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 1044925280483172388) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007723) (lf 8781370839695903424538) (lf 1007723) (lf 1007723))) (node (node (lf 10671497351) (lf 109964250284060) (lf 10671497351) (lf 10671497351)) (node (lf 4094042125) (lf 8265006128515753967656) (lf 4094042125) (lf 4094042125)) (node (lf 134155184283858) (lf 135804584968272) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852564565) (lf 846764695439769632) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 1135030264486920288) (lf 10805780631) (lf 10805780631)) (node (lf 2023591) (lf 1135023667752697940) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811278492) (lf 6936768480020026228744) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980353213) (lf 9445624768634053771300) (lf 16980353213) (lf 16980353213))) (node (node (lf 122608365609119) (lf 1144016569598197818) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697948) (lf 1112485874379390988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 8781370831999322030092) (lf 15504007331) (lf 15504007331)) (node (lf 3490067) (lf 999902477678149692) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1351813) (lf 3506547) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 8412553052910864777244) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 990890336124108848) (lf 745551) (lf 745551)) (node (lf 8523735147) (lf 8560081968405024210970) (lf 8523735147) (lf 8523735147))) (node (node (lf 11879587985) (lf 1116999921246863400) (lf 11879587985) (lf 11879587985)) (node (lf 4362477609) (lf 8486529186987256873000) (lf 4362477609) (lf 4362477609)) (node (lf 8120885333) (lf 1153057309863182440) (lf 8120885333) (lf 8120885333)) (node (lf 2040055) (lf 8117459193125526880288) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 711654512695427100) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 9150548947436481200212) (lf 16711688377) (lf 16711688377)) (node (lf 123710025097375) (lf 891787497708224520) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445881521099734106302) (lf 846773492338098224) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 35736342732825) (lf 1135023663994601556) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 1112511163147206668) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8191147079233580695564) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 1044943972181000260) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188963496369373188) (lf 3539325) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 92919941079177) (lf 9298113862040845713436) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738445) (lf 1112511166368432188) (lf 14832738445) (lf 14832738445)) (node (lf 8657952817) (lf 891797393983979546) (lf 8657952817) (lf 8657952817))) (node (node (lf 14295441555) (lf 1035935129162006586) (lf 14295441555) (lf 14295441555)) (node (lf 483379) (lf 9297996781644673400884) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 5903651732698609958920) (lf 6241869851) (lf 6241869851)) (node (lf 8389615723) (lf 8781695102167609573408) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164998020239958042) (lf 783713206245113886) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9224227824150620029082) (lf 630578718045208584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 1152996279988125704) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658034753) (lf 8560181059691454447664) (lf 8658034753) (lf 8658034753))) (node (node (lf 123708011454623) (lf 7084252369413516525592) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744817) (lf 1112510064575086618) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870068535266164902) (lf 1044912086343778316) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 1153052355081388100) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286727) (lf 3293521) (lf 1153043558988234832) (lf 286727)) (node (lf 11208532131) (lf 8265105198911463276568) (lf 11208532131) (lf 11208532131)) (node (lf 811075) (lf 1112519960582537248) (lf 811075) (lf 811075)) (node (lf 128108474212521) (lf 9445732841830971326476) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454313395251101828) (lf 136352529252472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 9298113863140357341214) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698569875) (lf 135802974240838) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 8560027928508030550048) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 139651400097918) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 9298276008120105762874) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 8781370829800298774536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768189) (lf 891802890871013412) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8117414157133615939724) (lf 837768496401563700) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 1044933528968298504) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 8559982881516640485388) (lf 141302345474209) (lf 141302345474209)) (node (lf 3547567) (lf 990895278289092668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1026919682362613922) (lf 900815593455075356) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489772093634) (lf 1071955128611618852) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943843) (lf 738675005847797786) (lf 16040943843) (lf 16040943843))) (node (node (lf 13892968583) (lf 1116999920441557020) (lf 13892968583) (lf 13892968583)) (node (lf 11879702695) (lf 1035937876733116456) (lf 11879702695) (lf 11879702695)) (node (lf 6376054855) (lf 135805658841168) (lf 6376054855) (lf 6376054855)) (node (lf 16712114405) (lf 8191201133424225517600) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 1117018065000661092) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 1117010368754810966) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 8117360100739585015816) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 1071946878650286116) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14966579355) (lf 1116998270368809024) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 98415686483980) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 7305649320498383061004) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522845) (lf 8191345264005464424508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 15503515783) (lf 8265006121918684200988) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 1112516663121346608) (lf 1695949) (lf 1695949)) (node (lf 69826438291503) (lf 7305757414586021543962) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97317584773257) (lf 1035935128356700206) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751783081) (lf 9298275998224501112872) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885273) (lf 5903588682303826657288) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 9445624766435030515744) (lf 2039929) (lf 2039929))) (node (node (lf 981886983952621714) (lf 837755302262030364) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9150449853405299277976) (lf 9298276022413756923988) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699612319) (lf 1071931485487398920) (lf 140202699612319) (lf 140202699612319)) (node (lf 2105473) (lf 8781496952580097933360) (lf 2105473) (lf 2105473))) (node (node (lf 87046201075363972919820312) (lf 1144031962760986710) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325167) (lf 1112519959240359948) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 846753700323491852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 122052099571780) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188972293469052932) (lf 3473791) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128104447402121) (lf 9298167905236374257692) (lf 128104447402121) (lf 128104447402121)) (node (lf 6376005711) (lf 1153024870713393212) (lf 6376005711) (lf 6376005711)) (node (lf 7047094321) (lf 9445624763136495632410) (lf 7047094321) (lf 7047094321))) (node (node (lf 10537345157) (lf 954870336271843392) (lf 10537345157) (lf 10537345157)) (node (lf 1466531) (lf 1135017069340753972) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 693629113969360904) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 792723698934480932) (lf 17114833147) (lf 17114833147))) (node (node (lf 10537361549) (lf 1008893187614048286) (lf 10537361549) (lf 10537361549)) (node (lf 35738222026805) (lf 806229004821676040) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010329681) (lf 9445723832432693313544) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002337) (lf 999895880608383024) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 106113677893777) (lf 8264898033328603856920) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728441) (lf 1112519960179884058) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500755045) (lf 8117459182130410602508) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293509) (lf 1071965570347958342) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9518817198302440767492) (lf 3277145) (lf 8560289170271767347292) (lf 9518817198302440767492)) (node (lf 3557105701) (lf 8264852999531353325596) (lf 3557105701) (lf 3557105701)) (node (lf 55531042021381) (lf 846775147242684452) (lf 55531042021381) (lf 55531042021381)) (node (lf 1049465172316979368) (lf 6051252716781923729434) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 878307490654584856) (lf 1155085) (lf 1155085)) (node (lf 401445) (lf 7822203205952626606120) (lf 401445) (lf 401445)) (node (lf 5704933445) (lf 1112516664597741638) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056518695862450) (lf 792721499911225376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 1117009268907638868) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 1144024269400817728) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 738665110243147784) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050869) (lf 1044925280483311652) (lf 17249050869) (lf 17249050869))) (node (node (lf 88521357615255) (lf 1008905282241953844) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472891) (lf 1153057303420731400) (lf 139101174472891) (lf 139101174472891)) (node (lf 140752589668512) (lf 6493974566855176880140) (lf 140752589668512) (lf 140752589668512)) (node (lf 3260681) (lf 1153024867290349628) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682362613892) (lf 9297942725255005323292) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489704943750) (lf 846775148047990832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554170441932) (lf 8560027925209495666714) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 113261375783046) (lf 963877533244899358) (lf 113261375783046) (lf 113261375783046)) (node (lf 16040468655) (lf 9150539916047970631720) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 1044956071842349148) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 891800691847757856) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269787) (lf 1144050657881211000) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 1135030264822464608) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 846751501300236296) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985951) (lf 8781641061171104284708) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8191210140627843104918) (lf 123158725263456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 1112497969007476748) (lf 8523358271) (lf 8523358271)) (node (lf 15638241507) (lf 8560027917512914272268) (lf 15638241507) (lf 15638241507)) (node (lf 3244321) (lf 8560289152679581302844) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 1008916278163537948) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695939) (lf 1153057306105086000) (lf 1695939) (lf 1695939)) (node (lf 1144045712696983726) (lf 8560136011600552755226) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237139) (lf 878307492533633076) (lf 1237139) (lf 1237139)) (node (lf 864788446912512144) (lf 1144024268192858158) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8120967193) (lf 630578719186059272) (lf 8120967193) (lf 8120967193)) (node (lf 141303956185273) (lf 1071944679627030560) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129505521691) (lf 963856091828633628) (lf 51129505521691) (lf 51129505521691)) (node (lf 8254873627) (lf 9372081014206750490710) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918371161194654) (lf 8191246156226359771144) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 990888681219326000) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357631641) (lf 1135030261064368224) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862567473) (lf 806241100657721370) (lf 70922862567473) (lf 70922862567473)) (node (lf 131407277777095) (lf 8191201122429109239820) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 999920069864292420) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325703) (lf 107212988088350) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 9150620974244193681436) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 12013142084) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 1071941381092147226) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295441541) (lf 1026927930309902400) (lf 14295441541) (lf 14295441541)) (node (lf 93091568025198314593337380) (lf 900825491073138746) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 8559982879317617229832) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 8191147092427720228900) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506572230797) (lf 837761899331797032) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 1112479277041090568) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838173) (lf 8781695088973470040072) (lf 8657838173) (lf 8657838173)) (node (lf 141304358772929) (lf 8191345257408394657840) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123705863905425) (lf 7896017195049270280216) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115288670369) (lf 1112485875721568288) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 9445624755439914237964) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227975) (lf 9445723866517553774662) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 9445777921807710224476) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 900812294920142876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 98417297195044) (lf 1630279) (lf 1630279)) (node (lf 7449960547) (lf 7305631313796454940698) (lf 7449960547) (lf 7449960547))) (node (node (lf 918820095555379332) (lf 1008913529116033048) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 303117) (lf 7822257249148155150376) (lf 303117) (lf 303117)) (node (lf 7852433477) (lf 1153057307581481030) (lf 7852433477) (lf 7852433477)) (node (lf 8121131061) (lf 8191147090228696973344) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 1117010368419266646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 9298276011418640646208) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 8191093033839028895752) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224522429) (lf 8117459195324550135844) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805829783) (lf 954865385248292922) (lf 10805829783) (lf 10805829783)) (node (lf 139101174472861) (lf 1112477078286237708) (lf 139101174472861) (lf 139101174472861)) (node (lf 106993846205060452603936802) (lf 720652911562194956) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3244301) (lf 8560181066288524214332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 7084387479601361141788) (lf 11342766243) (lf 11342766243)) (node (lf 127556839325832) (lf 891811144321777712) (lf 127556839325832) (lf 127556839325832)) (node (lf 138554170441932) (lf 7305703371390492999706) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 10805715085) (lf 109964250382376) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8486511172588747358248) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 1153042462899437660) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 1044923081460056096) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426501156891) (lf 864774701003046936) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622745) (lf 1117019164847833190) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 8191201120230085984264) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204578824415) (lf 8781695104366632828964) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53328528793629) (lf 138551888052348) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 135799081926668) (lf 12953575611) (lf 12953575611)) (node (lf 15638241445) (lf 792710504794947596) (lf 15638241445) (lf 15638241445)) (node (lf 3375401) (lf 9445804925813288452156) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 1144024266984898588) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925315) (lf 135802303152188) (lf 1925315) (lf 1925315)) (node (lf 8657952873) (lf 990876586591420442) (lf 8657952873) (lf 8657952873))) (node (node (lf 14161207443) (lf 1144021519816441908) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912512144) (lf 9372080992216517935150) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1549304248956256280) (lf 8190984947447971807240) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1121531563521933496) (lf 8781641058972081029152) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537319477261) (lf 1116978479159509020) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 9150621013826612281444) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 990866690986868744) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 1153018270220582960) (lf 8658067577) (lf 8658067577))) (node (node (lf 106113677910169) (lf 1117019161089736806) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288241696) (lf 891811142845382682) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143297191) (lf 891789696731480076) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 1044957166320730180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370117) (lf 107214867136570) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521225897) (lf 9372080982320913285148) (lf 128105521225897) (lf 128105521225897)) (node (lf 16040845519) (lf 135804584968260) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 8781641055673546145818) (lf 2007251) (lf 2007251))) (node (node (lf 810733705035399300) (lf 1144021520621748288) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 103916265447589) (lf 1008916280176803898) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 6493974564656153624584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 846766894463025188) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832378013) (lf 1116985076229275688) (lf 14832378013) (lf 14832378013)) (node (lf 68723570860061) (lf 1112492471180820488) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 6051225687487578062860) (lf 70925010313249) (lf 70925010313249)) (node (lf 141303956119745) (lf 8560289146082511536176) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8264866511433774596240) (lf 9298023787849274884120) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7121298999747529801888) (lf 891811143248035872) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032745) (lf 1071933684510752780) (lf 8121032745) (lf 8121032745)) (node (lf 3195211) (lf 8781695123058330501190) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 1153042459476590672) (lf 155653)) (node (lf 1335331) (lf 7896161310237346398232) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 1112510064977739808) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608430249) (lf 9445723834631716569100) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110512261243017) (lf 123158389719136) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 963880282023968798) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14698586323) (lf 140749501890628) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 738678305187987488) (lf 2023603) (lf 2023603))) (node (node (lf 954862087519273092) (lf 126457260564582) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16443154597) (lf 9298167921729048674362) (lf 16443154597) (lf 16443154597)) (node (lf 68725718556701) (lf 8117288043145546956808) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 8560136017098110894116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832345229) (lf 1008901983707070510) (lf 14832345229) (lf 14832345229)) (node (lf 8389140541) (lf 135798813491208) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490653) (lf 693631313797922828) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157563659344150720) (lf 9445804919216218685488) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1597587) (lf 3277151) (lf 9445804950002544263272) (lf 1597587)) (node (lf 125905424130181) (lf 9150341751067296202780) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 1044933530847346724) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958123) (lf 9445453626350655242266) (lf 1958123) (lf 1958123))) (node (node (lf 11745239175) (lf 954870333855924252) (lf 11745239175) (lf 11745239175)) (node (lf 4093943821) (lf 963880282695057448) (lf 4093943821) (lf 4093943821)) (node (lf 1761367) (lf 127555362160720) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 7305757417884556427296) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893321) (lf 1144037459110920259) (lf 10268893321) (lf 10268893321)) (node (lf 2023575) (lf 1144030867007455316) (lf 2023575) (lf 2023575)) (node (lf 9298154428528259072156) (lf 792708305771692040) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345000124) (lf 990882084149657636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671579287) (lf 109964048859200) (lf 10671579287) (lf 10671579287)) (node (lf 1135012671898730652) (lf 846775145632071692) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15772442787) (lf 9445453618654073847820) (lf 15772442787) (lf 15772442787)) (node (lf 3162395) (lf 1044938474622943292) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 9150422815860589019164) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 1112510066051481648) (lf 876623) (lf 876623)) (node (lf 8523735143) (lf 8781442897289941483546) (lf 8523735143) (lf 8523735143))) (node (node (lf 88520417976457) (lf 1135014319756378152) (lf 88520417976457) (lf 88520417976457)) (node (lf 401449) (lf 9150611973642008690728) (lf 401449) (lf 401449)) (node (lf 5839167513) (lf 1153052358504087662) (lf 5839167513) (lf 5839167513)) (node (lf 2089207) (lf 8191246169420499304480) (lf 2089207) (lf 2089207))) (node (node (lf 837756402579759250) (lf 756690508969213980) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 9150593983432754987092) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 74772159954952) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099733975230) (lf 8117414165925346115632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293661) (lf 1144030863249358932) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325087) (lf 1044933529236733964) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 8560081960708442816524) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391797) (lf 1071965570347876420) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1188972292462395396) (lf 3359103) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104447402149) (lf 8265105201110486532124) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679501) (lf 1044938479656304700) (lf 1679501) (lf 1679501)) (node (lf 7449747505) (lf 8117459189826991996954) (lf 7449747505) (lf 7449747505))) (node (node (lf 12147990675) (lf 1116999922454822970) (lf 12147990675) (lf 12147990675)) (node (lf 417811) (lf 8265006135112823734324) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 6051225685288554807304) (lf 6376087579) (lf 6376087579)) (node (lf 8389615675) (lf 9445777888822361391136) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813403) (lf 810734804009386014) (lf 10805813403) (lf 10805813403)) (node (lf 1126003273486450842) (lf 806221308240166920) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510338129) (lf 8191345235418162102280) (lf 6510338129) (lf 6510338129)) (node (lf 70926620958785) (lf 8781541988576371720240) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88521223381137) (lf 900805697581842456) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197744801) (lf 1112511164086730778) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076870067985174806694) (lf 1071933684510654476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 990900775847329862) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3342673) (lf 1071984262045827152) (lf 548871)) (node (lf 15235063971) (lf 9150548914451132366872) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 1153057305031344160) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 8781695091172493295628) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7379454317793297612932) (lf 138551552508028) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 483375) (lf 9371954882630858309662) (lf 483375) (lf 483375)) (node (lf 8043744303020015894674) (lf 990900781685899334) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 8781388857392947822624) (lf 1859795) (lf 1859795))) (node (node (lf 10268893319) (lf 963886881576763476) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 9372080998813587701818) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441811996) (lf 9445453616455050592264) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599005) (lf 90165322743844) (lf 16980599005) (lf 16980599005))) (node (node (lf 1302559) (lf 864790094165835828) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 1112516660436992008) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668572) (lf 8781343810401557757964) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178761) (lf 999902477678051388) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 1026913085091496068) (lf 8264925057125391384604) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 1112519960850972708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846282987) (lf 7305649328194964455450) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892968607) (lf 1144021518205829148) (lf 13892968607) (lf 13892968607)) (node (lf 131403519221927) (lf 1117002670025932840) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641372183) (lf 140749501890640) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114389) (lf 8560136014899087638560) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393353) (lf 1117019164512288870) (lf 12416393353) (lf 12416393353)) (node (lf 4362543145) (lf 1026943873765376096) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 8191147077034557440008) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 1153011673150914596) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122608365592731) (lf 1144019868133081152) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 76973800456204) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 738667310071709708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 8560280145480326545468) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 9298023790048298139676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 1071955129416925232) (lf 1679555) (lf 1679555)) (node (lf 131407411994799) (lf 846761397710192666) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 792721505079361672) (lf 1116999921649516590) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318524493969) (lf 9372080988917983051816) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120967253) (lf 6051162634893771505672) (lf 8120967253) (lf 8120967253)) (node (lf 8658034793) (lf 990879885126402080) (lf 8658034793) (lf 8658034793))) (node (node (lf 1286173) (lf 864776900026302492) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9372062998708729348180) (lf 1531963) (lf 1531963)) (node (lf 140202699579551) (lf 1152996279988027400) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 9445579739234849751088) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225564) (lf 1026943870007279712) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 1153019920293822476) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 7305757406889440149516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 127550328799300) (lf 3408183) (lf 3408183)))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716705222821) (lf 9371954881531346681884) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449747535) (lf 1153057306910392380) (lf 7449747535) (lf 7449747535)) (node (lf 8657707057) (lf 990876586591518746) (lf 8657707057) (lf 8657707057))) (node (node (lf 12147990681) (lf 963877535526600768) (lf 12147990681) (lf 12147990681)) (node (lf 1466515) (lf 1144024268595511348) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 7305604282303086018568) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 7305703376888051138596) (lf 16980599019) (lf 16980599019))) (node (node (lf 12684861595) (lf 1116979578671136798) (lf 12684861595) (lf 12684861595)) (node (lf 4362575931) (lf 1112473779482869768) (lf 4362575931) (lf 4362575931)) (node (lf 53332689952801) (lf 8560289124092278980616) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002305) (lf 1044931877553176624) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 123705863938193) (lf 6862999526919656341528) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 806234503990509600) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498665) (lf 8191246158425383026700) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 1153030364848586822) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 8781650099156684619868) (lf 1106053)) (node (lf 6778331173) (lf 9371657643955939688476) (lf 6778331173) (lf 6778331173)) (node (lf 1459221260487139394) (lf 98417297096740) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117020816129196200) (lf 6493974574551758274586) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 147336437276676) (lf 109964250251288) (lf 147336437276676) (lf 147336437276676)) (node (lf 499761) (lf 9297942731852075089960) (lf 499761) (lf 499761)) (node (lf 51132995625029) (lf 1071965574978715718) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389599349) (lf 7305703374689027883040) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 9150593972437638709312) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 7305649318299359805448) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719037) (lf 1071946878650187812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805829787) (lf 1116991673299042356) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021045) (lf 806229005090111500) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589652128) (lf 6936696424625011425292) (lf 140752589652128) (lf 140752589652128)) (node (lf 3326217) (lf 891816085681651772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1112492473865175088) (lf 128106595147913) (lf 128106595147913)) (node (lf 16913350884) (lf 8781388854094412939290) (lf 16913350884) (lf 16913350884))) (node (node (lf 113261375897744) (lf 1008913529518686238) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040452263) (lf 9298113868637915480104) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 1112516666074136668) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 87966299488288) (lf 16980549813) (lf 16980549813))) (node (node (lf 32437673631771) (lf 1144052856904466556) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 1144037464077221984) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 7305757404690416893960) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985919) (lf 9445723847825856102436) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1318945) (lf 125357748519012) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 76971183071244) (lf 4228341791) (lf 4228341791)) (node (lf 128108474425509) (lf 8781388846397831544844) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277089) (lf 8781650081564498575420) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128485) (lf 1035937875927810076) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794255) (lf 103366106054716) (lf 1794255) (lf 1794255)) (node (lf 1076488969238724782) (lf 8781496940485470027802) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1269907) (lf 109964250480692) (lf 1269907) (lf 1269907)) (node (lf 105564995961000) (lf 9150539919346505515054) (lf 105564995961000) (lf 105564995961000)) (node (lf 1549304248956272724) (lf 7305541231908302716936) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1153058410315284712) (lf 1153009474127659040) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537051025421) (lf 1008892088102420508) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 9298276029010826690656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 8560181037701221892104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 999895880608284720) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521357631633) (lf 1144037460319125600) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862567457) (lf 1112485875318915098) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777063) (lf 8560136003903971360780) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 1044956066809086020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187370119) (lf 107213659177000) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160357) (lf 9298194926834138529820) (lf 128105521160357) (lf 128105521160357)) (node (lf 14966972615) (lf 16576544836) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 1153006175592775706) (lf 2023669) (lf 2023669))) (node (node (lf 14295670937) (lf 1035935129564659776) (lf 14295670937) (lf 14295670937)) (node (lf 11363716799950966136882) (lf 8265006138411358617658) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 8781343808202534502408) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 8560081973902582349860) (lf 17114816731) (lf 17114816731))) (node (node (lf 121508719730843) (lf 109962438246440) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 806241099449761800) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321697) (lf 9445777875628221857800) (lf 6510321697) (lf 6510321697)) (node (lf 141304224751841) (lf 8560280138883256778800) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 123708011454617) (lf 9150395792063801491480) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695665) (lf 1112492472791433248) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032805) (lf 990868890010124300) (lf 8121032805) (lf 8121032805)) (node (lf 3260743) (lf 8560289158177139441734) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 9445804943405474496604) (lf 1204359)) (node (lf 99517145063587) (lf 7822176177757792567324) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504854511682) (lf 135800692539428) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255299691) (lf 720660608143589402) (lf 8255299691) (lf 8255299691))) (node (node (lf 112159850864772) (lf 1035935126880305176) (lf 112159850864772) (lf 112159850864772)) (node (lf 499725) (lf 8412553059507934543912) (lf 499725) (lf 499725)) (node (lf 64327672045637) (lf 120958292295760) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566565) (lf 8560081971703559094304) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1144031966183538774) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 9372062987713613070400) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344076) (lf 8560027915313891016712) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980549853) (lf 8191246171619522560036) (lf 16980549853) (lf 16980549853))) (node (node (lf 122606352326807) (lf 1008908580776837178) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971869) (lf 806234502648332300) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 8117288045344570212364) (lf 15504023779) (lf 15504023779)) (node (lf 3260685) (lf 8781541995173441486908) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 11745435815) (lf 900822190524940316) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325832) (lf 1112497971423395888) (lf 127556839325832) (lf 127556839325832)) (node (lf 16913301708) (lf 792718202181648410) (lf 16913301708) (lf 16913301708))) (node (node (lf 11879456909) (lf 1008913530189774888) (lf 11879456909) (lf 11879456909)) (node (lf 3288719401) (lf 9150593959243499175976) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553853078) (lf 1071978769118249054) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 1071944679626932256) (lf 991351) (lf 991351))) (node (node (lf 10404369013426366930962) (lf 109961364504600) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622837) (lf 1135043458961997944) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 8560136001704948105224) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824383) (lf 9445777891021384646692) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 35736342749209) (lf 139651399680126) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 990890333708189708) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644005) (lf 7305703363693911605260) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408169) (lf 108857020432452) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678582308) (lf 8265096193911231774748) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925339) (lf 990895284127760444) (lf 1925339) (lf 1925339)) (node (lf 7449944145) (lf 999883785980379162) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161240211) (lf 878307492936286266) (lf 14161240211) (lf 14161240211)) (node (lf 105564995911824) (lf 7084387492795500675124) (lf 105564995911824) (lf 105564995911824)) (node (lf 1794139) (lf 8559919828922833928200) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 9445723845626832846880) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129505521677) (lf 1134992877669023772) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001528610971) (lf 9298276032309361573990) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510338141) (lf 999873890375827464) (lf 6510338141) (lf 6510338141)) (node (lf 8658067553) (lf 891809488611885104) (lf 8658067553) (lf 8658067553))) (node (node (lf 123705863954585) (lf 1135033559599251558) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 98416626106394) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394310) (lf 76971183210508) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440961) (lf 1071978764487606340) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261111941) (lf 107215269789760) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104984289417) (lf 7822176178857304195102) (lf 128104984289417) (lf 128104984289417)) (node (lf 1827023) (lf 127555362160708) (lf 1827023) (lf 1827023)) (node (lf 2007219) (lf 6493992592248802672672) (lf 2007219) (lf 2007219))) (node (node (lf 954848893111255172) (lf 116561655914580) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622757) (lf 1135017069743407162) (lf 12416622757) (lf 12416622757)) (node (lf 1810525) (lf 6936696422425988169736) (lf 1810525) (lf 1810525)) (node (lf 9372081034554964132026) (lf 7305757420083579682852) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914654638221) (lf 1134999474738790440) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362575925) (lf 98415418048520) (lf 4362575925) (lf 4362575925)) (node (lf 8657838161) (lf 6493947545257412608012) (lf 8657838161) (lf 8657838161)) (node (lf 1157564759124410592) (lf 8781650074967428808752) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8265006124671624773784) (lf 963880281621315608) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933595545776) (lf 1112497970349654048) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 1152998479011381260) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244363) (lf 9445777909713082318918) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 1044957166320730192) (lf 286725)) (node (lf 303139) (lf 8265096191712208519192) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1112516662047604768) (lf 565315) (lf 565315)) (node (lf 136904835899593) (lf 8560289126291302236172) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 6198790635083801870468) (lf 125357412974692) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 1144024267119116318) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14698602707) (lf 140754065293380) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 8117306070738196004896) (lf 2056419) (lf 2056419))) (node (node (lf 2080579607) (lf 136352865214584) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 9371954898024021098554) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861204) (lf 8191075019440519381000) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050875) (lf 8781496945983028166692) (lf 17249050875) (lf 17249050875))) (node (node (lf 14832607389) (lf 1116988374764159022) (lf 14832607389) (lf 14832607389)) (node (lf 4094074909) (lf 990890333439754248) (lf 4094074909) (lf 4094074909)) (node (lf 123710025212065) (lf 8117261023746805940236) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 891816085010546748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 9297915703657241051164) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 1044925281490239524) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925347) (lf 6493992588950267789338) (lf 1925347) (lf 1925347))) (node (node (lf 11745353873) (lf 963877533110681628) (lf 11745353873) (lf 11745353873)) (node (lf 1433647) (lf 1008916278968844328) (lf 1433647) (lf 1433647)) (node (lf 6376054867) (lf 135805256138832) (lf 6376054867) (lf 6376054867)) (node (lf 7852433461) (lf 846764696245076000) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954929289) (lf 1144037463741677664) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361316282518) (lf 1008923977697722454) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976408625308) (lf 7305703361494888349704) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089087) (lf 999889283538616356) (lf 2089087) (lf 2089087))) (node (node (lf 122606218076311) (lf 963875883037933632) (lf 122606218076311) (lf 122606218076311)) (node (lf 1135011022429913244) (lf 1112492471449255948) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8634112179769926238370) (lf 6493992581253686394892) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195163) (lf 1071960072789819452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 9297996768450533867548) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 999897535378866224) (lf 876635) (lf 876635)) (node (lf 7449927727) (lf 9445525683944693301274) (lf 7449927727) (lf 7449927727))) (node (node (lf 97316510998665) (lf 1144021519011135528) (lf 97316510998665) (lf 97316510998665)) (node (lf 532529) (lf 9150620980841263448104) (lf 532529) (lf 532529)) (node (lf 8120967255) (lf 1153057310265835630) (lf 8120967255) (lf 8120967255)) (node (lf 2023655) (lf 8560181050895361425440) (lf 2023655) (lf 2023655))) (node (node (lf 981871590655615122) (lf 783712106733486108) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 9150621005030519259220) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 990866690986770440) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881518900173848766) (lf 8191201142220318539824) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10625612834976808796184) (lf 1008923973939626070) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 1112516660705427468) (lf 17114325179) (lf 17114325179)) (node (lf 61029808365639) (lf 8781442889593360089100) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424565) (lf 1153030364848504900) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061028098481635332) (lf 3383707) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 9371909845535072895004) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 1112516663926652988) (lf 1695823) (lf 1695823)) (node (lf 8657903697) (lf 8560181047596826542106) (lf 8657903697) (lf 8657903697))) (node (node (lf 14295474323) (lf 1144021520219095098) (lf 14295474323) (lf 14295474323)) (node (lf 1482931) (lf 9298023803242437673012) (lf 1482931) (lf 1482931)) (node (lf 6107586587) (lf 6493947543058389352456) (lf 6107586587) (lf 6107586587)) (node (lf 8523833451) (lf 9445804910420125663264) (lf 8523833451) (lf 8523833451))) (node (node (lf 103914654638235) (lf 954849992085504030) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004372998078618) (lf 630578722608611336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 8560280116893024223240) (lf 8657838175) (lf 8657838175)) (node (lf 8657838145) (lf 9445624775231123537968) (lf 8657838145) (lf 8657838145))) (node (node (lf 106113677893785) (lf 8264843990133075312664) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557171377) (lf 1112516661644951578) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 1152998479011282956) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 999907975236288582) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3211609) (lf 1153049056546455632) (lf 286739)) (node (lf 1017911383462019235) (lf 9150593950447406153752) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1728707) (lf 806241101328810020) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 9445777877827245113356) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7379454317793767399558) (lf 139651064135806) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 876603) (lf 9298194927933650157598) (lf 876603) (lf 876603)) (node (lf 1744981) (lf 999907980940656710) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 9445471644047699640352) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 1008922877850550356) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 963880284305670208) (lf 1515687) (lf 1515687)) (node (lf 139103322218715) (lf 6493992579054663139336) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598973) (lf 990882084149559332) (lf 16980598973) (lf 16980598973))) (node (node (lf 52229017165851) (lf 109963243552820) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187765) (lf 1071955126732570632) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709958095008) (lf 9445426597056309575692) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211529) (lf 1044938474622844988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 8412499009715336232988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 1153019921904435236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980467941) (lf 738675006653104154) (lf 16980467941) (lf 16980467941))) (node (node (lf 95668115996806) (lf 878300893987373086) (lf 95668115996806) (lf 95668115996806)) (node (lf 12819243183) (lf 1135017068535447592) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 140754065293392) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 8781496943784004911136) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715631349897) (lf 1144040762276560998) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120705081) (lf 1035951073020133472) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 8781442887394336833544) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711701987074490430) (lf 8191345250811324891172) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14966579351) (lf 116561655496788) (lf 14966579351) (lf 14966579351)) (node (lf 4362592303) (lf 135799081828364) (lf 4362592303) (lf 4362592303)) (node (lf 64328208785445) (lf 8117306059743079727116) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178785) (lf 8781641074365243818044) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 954873082634993692) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 1112519961656279088) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 8117414153830718210074) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 1144021519413788718) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 9297996778346138517550) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510256153) (lf 6493884492663606050824) (lf 6510256153) (lf 6510256153)) (node (lf 113643749955258445950943288) (lf 999887084515360800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 18143888236557) (lf 109961632940060) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124059) (lf 9372081013107238862932) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194702) (lf 891787498379329544) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658083965) (lf 891809487940780080) (lf 8658083965) (lf 8658083965))) (node (node (lf 10625756967207516225560) (lf 1035951069262037088) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 1153057303689166860) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 846753701128798220) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522871) (lf 130849266335812) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92918464454791) (lf 107212585435160) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121808009) (lf 9150611967044938924060) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989319) (lf 108863664209988) (lf 6375989319) (lf 6375989319)) (node (lf 1657395038999347248) (lf 999883785980477466) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 14295474329) (lf 1008911876090257472) (lf 14295474329) (lf 14295474329)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 693629114774667272) (lf 14832853147) (lf 14832853147)) (node (lf 16980599003) (lf 792723699739787300) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345243) (lf 1134993977180651550) (lf 14832345243) (lf 14832345243)) (node (lf 68723839311931) (lf 806232303356608520) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329633) (lf 8781650052977196253192) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358969569) (lf 1071953475720052784) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 123708011454621) (lf 7084360455804573614104) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728433) (lf 1112479278651703328) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121032807) (lf 8560181039900245147660) (lf 8121032807) (lf 8121032807)) (node (lf 3162439) (lf 8560280150977884684358) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 9445732885811436437596) (lf 1204357)) (node (lf 55528894308389) (lf 6420223628153316507676) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459212463387459588) (lf 135800692441124) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1117020815994978472) (lf 6936696432321592819738) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 86321394720901) (lf 954870333587488792) (lf 86321394720901) (lf 86321394720901)) (node (lf 401421) (lf 900818892795314216) (lf 401421) (lf 401421)) (node (lf 6241820741) (lf 1112519963132674118) (lf 6241820741) (lf 6241820741)) (node (lf 8121131109) (lf 792721500716531744) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429708439) (lf 1008923977362178134) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 9298167925027583557696) (lf 1466535) (lf 1466535)) (node (lf 139103322218701) (lf 738665111048454152) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050845) (lf 1153011673150816292) (lf 17249050845) (lf 17249050845))) (node (node (lf 105014166282395) (lf 864793392700719162) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 1112473779751305228) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 720652910756888588) (lf 6913040483) (lf 6913040483)) (node (lf 3178765) (lf 8117459208518689669180) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 6912548903) (lf 7084360458003596869660) (lf 6912548903) (lf 6912548903)) (node (lf 15570903238) (lf 98418102403120) (lf 15570903238) (lf 15570903238)) (node (lf 15705342156) (lf 6936768489915630878746) (lf 15705342156) (lf 15705342156))) (node (node (lf 113261375897734) (lf 1144021518340046878) (lf 113261375897734) (lf 113261375897734)) (node (lf 16040583343) (lf 9371900844932887904296) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951430) (lf 1071977669606621276) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 990879885126303776) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404224882845128286226) (lf 702645114417414168) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526453) (lf 1035953272043389028) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 846751502105542664) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 8560289139485441769508) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18144022470681) (lf 126457260146790) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 98415686582284) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 9445471633052583362572) (lf 15369789605) (lf 15369789605)) (node (lf 3326241) (lf 9445732868219250393148) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 31338833158153) (lf 1117002669220626460) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925327) (lf 135802303053884) (lf 1925327) (lf 1925327)) (node (lf 1144045712696787118) (lf 9445579727140221845530) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1728659) (lf 954870335466537012) (lf 1728659) (lf 1728659)) (node (lf 97318457376912) (lf 9298194936729743179822) (lf 97318457376912) (lf 97318457376912)) (node (lf 1549291054145634328) (lf 630578719991365640) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9445854497302812360888) (lf 8191345248612301635616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 1026906486611935260) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 9372063005305799114848) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918370892693662) (lf 8781541966586139164680) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658083937) (lf 1044931877553078320) (lf 8658083937) (lf 8658083937))) (node (node (lf 106113677910173) (lf 1035953268285292644) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 1112492472388780058) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608413863) (lf 8781496932788888633356) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 1071977664975962180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 107214061830190) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 9298275991627431346204) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040714439) (lf 120958292295748) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 8191345245313766752282) (lf 2056437) (lf 2056437))) (node (node (lf 12147990661) (lf 1116999922857476160) (lf 12147990661) (lf 12147990661)) (node (lf 11363716797751741530148) (lf 9298023806540972556346) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 9445426594857286320136) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 8781442902787499622436) (lf 17114816699) (lf 17114816699))) (node (node (lf 10805813389) (lf 1008898685172187176) (lf 10805813389) (lf 10805813389)) (node (lf 4094124061) (lf 1112485874110955528) (lf 4094124061) (lf 4094124061)) (node (lf 70925010313297) (lf 9445804897225986129928) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751809) (lf 8781641067768174051376) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123708011454609) (lf 7084387477402337886232) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 98417028661280) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047258153) (lf 999876089399083020) (lf 7047258153) (lf 7047258153)) (node (lf 3342663) (lf 8781650087062056714310) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3162463) (lf 8781695136252470034526) (lf 1335431)) (node (lf 125905424130211) (lf 8264898035527627112476) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027664488512300269574) (lf 990890335318802468) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 909419) (lf 8117288053041151606810) (lf 909419) (lf 909419))) (node (node (lf 112160656195725) (lf 1116999920173121560) (lf 112160656195725) (lf 112160656195725)) (node (lf 4094042149) (lf 9297996775047603634216) (lf 4094042149) (lf 4094042149)) (node (lf 14832804051) (lf 135804450734160) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 8781442900588476366880) (lf 8389566549) (lf 8389566549))) (node (node (lf 31338296188937) (lf 1035951072684589152) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023615) (lf 9372081002112122585152) (lf 2023615) (lf 2023615)) (node (lf 8265136760400524181660) (lf 8781388844198808289288) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549821) (lf 8560181053094384680996) (lf 16980549821) (lf 16980549821))) (node (node (lf 12819112095) (lf 1116994971833925690) (lf 12819112095) (lf 12819112095)) (node (lf 864795044787683484) (lf 1112479277309526028) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15369789603) (lf 8191075021639542636556) (lf 15369789603) (lf 15369789603)) (node (lf 3293453) (lf 9445624781828193304636) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 11342766215) (lf 7822257242551085383708) (lf 11342766215) (lf 11342766215)) (node (lf 127556839325832) (lf 98418102501424) (lf 127556839325832) (lf 127556839325832)) (node (lf 1957999) (lf 8117360110635189665818) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 1026927928699289640) (lf 10805715081) (lf 10805715081)) (node (lf 401455) (lf 9298167911833444024360) (lf 401455) (lf 401455)) (node (lf 9076798001593970114710) (lf 1112519964743286878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 1153009474127560736) (lf 1040503) (lf 1040503))) (node (node (lf 87421711769747) (lf 1008889889079164952) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 1144050658216755320) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 8781496930589865377800) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 846773491532791856) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528793625) (lf 1008922874427998292) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 1112510063635562508) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 792710505600253964) (lf 16443547813) (lf 16443547813)) (node (lf 3457321) (lf 990900775847247940) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 8412670146501176623132) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398220994) (lf 1112510066856788028) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7449944113) (lf 1044919782925172762) (lf 7449944113) (lf 7449944113))) (node (node (lf 10537345171) (lf 109964250529850) (lf 10537345171) (lf 10537345171)) (node (lf 1466419) (lf 900822192135553076) (lf 1466419) (lf 1466419)) (node (lf 6376104027) (lf 8781280757807751200776) (lf 6376104027) (lf 6376104027)) (node (lf 2056315) (lf 8781650066171335786528) (lf 2056315) (lf 2056315))) (node (node (lf 51131384602653) (lf 1144000076923781148) (lf 51131384602653) (lf 51131384602653)) (node (lf 855787295844221082) (lf 9372081032898448162936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 1044909887320621064) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658067521) (lf 8117459201921619902512) (lf 8658067521) (lf 8658067521))) (node (node (lf 106113677910161) (lf 1135043455203901560) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197744829) (lf 135800021450778) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076870068535266394278) (lf 990868890010025996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 1071984262045827140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001391241) (lf 13423370384) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 8264898036627138740254) (lf 128105521160329) (lf 128105521160329)) (node (lf 1958095) (lf 135805256138820) (lf 1958095) (lf 1958095)) (node (lf 2056439) (lf 6936714450018637217824) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519273106) (lf 117661167542358) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12685058213) (lf 8486457139288823463994) (lf 12685058213) (lf 12685058213)) (node (lf 68725987057749) (lf 720650711733633032) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 846766895268331556) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 837765197866680366) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 135798813392904) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510223393) (lf 6936669403027247153164) (lf 6510223393) (lf 6510223393)) (node (lf 1157564759124410560) (lf 9445732861622180626480) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8265006124671624773776) (lf 1008916277895102488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545760) (lf 98417028759584) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608659657) (lf 8191345237617185357836) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260747) (lf 999920069864292432) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155655) (lf 3260753) (lf 1071978764487606352) (lf 155655)) (node (lf 811043) (lf 9150539907251877609496) (lf 811043) (lf 811043)) (node (lf 581699) (lf 1071955128343183392) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 8781650055176219508748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379382255801213173892) (lf 126456924602470) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 9150539910550412492830) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430134419) (lf 108863664291910) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8191093047033168429088) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 138551888470140) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 9298194943326812946490) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 8560009900915381501960) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768221) (lf 9445579732637779984420) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 121508719730829) (lf 1135002773273673774) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107765) (lf 999897532694511624) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490593) (lf 8191048000041778364428) (lf 141302345490593) (lf 141302345490593)) (node (lf 3318163) (lf 103359462277180) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 810740302977712260) (lf 9371702679952213475356) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023044231) (lf 1112516662316040228) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056427) (lf 6936714446720102334490) (lf 2056427) (lf 2056427))) (node (node (lf 13892837521) (lf 1008913529384468508) (lf 13892837521) (lf 13892837521)) (node (lf 7449485359) (lf 1026930677478359080) (lf 7449485359) (lf 7449485359)) (node (lf 5839151175) (lf 130853897093200) (lf 5839151175) (lf 5839151175)) (node (lf 16980582645) (lf 8117414157129253093408) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780617) (lf 1035953271707844708) (lf 10805780617) (lf 10805780617)) (node (lf 4362543157) (lf 1035945575461994582) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 792708306576998408) (lf 1826911) (lf 1826911)) (node (lf 70927023726687) (lf 1044925280483409956) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12819095707) (lf 1008911879311720512) (lf 12819095707) (lf 12819095707)) (node (lf 1135012671898681500) (lf 76970377764876) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1876069) (lf 738667309266403340) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 1153024867290447932) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 9371783744745506291740) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 1044933531652653104) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8523735087) (lf 846761396904886298) (lf 8523735087) (lf 8523735087))) (node (node (lf 97317584773261) (lf 109964250431534) (lf 97317584773261) (lf 97317584773261)) (node (lf 4362477609) (lf 9298194933431208296488) (lf 4362477609) (lf 4362477609)) (node (lf 6510272537) (lf 5682227753418909384712) (lf 6510272537) (lf 6510272537)) (node (lf 2023639) (lf 8781541979780278698016) (lf 2023639) (lf 2023639))) (node (node (lf 981886983818403986) (lf 810733704497758236) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711622809) (lf 9298194957620464107604) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 1044909887320522760) (lf 122610245099679) (lf 122610245099679)) (node (lf 9408965512754617893054) (lf 8560136023695180660784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625756950164884652056) (lf 1035945571703898198) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 1071955127001006092) (lf 12819226783) (lf 12819226783)) (node (lf 61029808136231) (lf 9445525676248111906828) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 120952453726276) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1188972293469052934) (lf 3408255) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128104984289447) (lf 9150593952646429409308) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465223) (lf 1071960077420576828) (lf 5436465223) (lf 5436465223)) (node (lf 8657903665) (lf 8781541976481743814682) (lf 8657903665) (lf 8657903665))) (node (node (lf 14295670931) (lf 109964250579008) (lf 14295670931) (lf 14295670931)) (node (lf 1532083) (lf 954873084245606452) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 6936669400828223897608) (lf 14967087323) (lf 14967087323)) (node (lf 8523833403) (lf 6936768495413189017636) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506840682651) (lf 963857191340261406) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548349) (lf 1112466082901360648) (lf 1548349) (lf 1548349)) (node (lf 6510338081) (lf 8781641045777941495816) (lf 6510338081) (lf 6510338081)) (node (lf 141304359002361) (lf 990888681219424304) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 123705863938201) (lf 6641539518842936737816) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557171361) (lf 1071955127940530202) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274597) (lf 891789697402585100) (lf 7047274597) (lf 7047274597)) (node (lf 3260741) (lf 1044943972181082182) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 1153052355081388112) (lf 548883)) (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 1112485875990003748) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 9445804899425009385484) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7379454317793767399556) (lf 878300893584719896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966965370914) (lf 9372080983420424912926) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241820755) (lf 1044943977214443590) (lf 6241820755) (lf 6241820755)) (node (lf 1728691) (lf 6936768493214165762080) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 1035944475614822484) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 1008916280579457088) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 6936714436824497684488) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067049149) (lf 999889283538518052) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10551960982613844549654) (lf 954862086713409588) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 106115557187741) (lf 1153019920025387016) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564941984) (lf 6051252709085342334988) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227913) (lf 1071960072789721148) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682161262724) (lf 9150368772665060474908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1153057305299779620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980418765) (lf 8117306067439661121562) (lf 16980418765) (lf 16980418765))) (node (node (lf 113260302041222) (lf 109964250300446) (lf 113260302041222) (lf 113260302041222)) (node (lf 131404458762415) (lf 8486457129393218813992) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976631447) (lf 999920075568562268) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 9445579730438756728864) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 1135043458626453624) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825541145) (lf 1117015866312949856) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 9445525674049088651272) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985967) (lf 8560280132286187012132) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14966841503) (lf 117661167124566) (lf 14966841503) (lf 14966841503)) (node (lf 4362592287) (lf 891811141905858572) (lf 4362592287) (lf 4362592287)) (node (lf 13134604255219359170596) (lf 8191093036038052151308) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3211553) (lf 9445723861019995635772) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 963880281889751068) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925325) (lf 1153019922709741616) (lf 1925325) (lf 1925325)) (node (lf 1144045712696983758) (lf 8191201130125690634266) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10109185075051814371347) (lf 878304193998700596) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 106114751733905) (lf 1008916279371497518) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120868889) (lf 6936606350433440595976) (lf 8120868889) (lf 8120868889)) (node (lf 141303956283625) (lf 1044923081460154400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537319477275) (lf 954848892573876252) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341787) (lf 9150593984532266614870) (lf 4228341787) (lf 4228341787)) (node (lf 8265145767599913156766) (lf 8117459179931387346952) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658083961) (lf 96762392510512) (lf 8658083961) (lf 8658083961))) (node (node (lf 10625756967207516209176) (lf 1117015862554853472) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221944865) (lf 806234503587856410) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108608643271) (lf 8117414146134136815628) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359035) (lf 140746078945348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110510650499207) (lf 107212853870620) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289445) (lf 9298185919634883772444) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731143) (lf 135802974158916) (lf 7449731143) (lf 7449731143)) (node (lf 1007733) (lf 1044919782925271066) (lf 1007733) (lf 1007733))) (node (node (lf 12147957893) (lf 1008913531800387648) (lf 12147957893) (lf 12147957893)) (node (lf 11363464596172608782372) (lf 9371954894725486215220) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14967070931) (lf 8117261021547782684680) (lf 14967070931) (lf 14967070931)) (node (lf 16980598971) (lf 8117360116132747804708) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 1144001176435408926) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124085) (lf 806234502379896840) (lf 4094124085) (lf 4094124085)) (node (lf 6510321745) (lf 9445732839631948070920) (lf 6510321745) (lf 6510321745)) (node (lf 141304358969537) (lf 1153018270220681264) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 106113677861009) (lf 7822230218754297856024) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197728417) (lf 806241101060374560) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274537) (lf 8781541968785162420236) (lf 7047274537) (lf 7047274537)) (node (lf 3211591) (lf 8781641079862801956934) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3244381) (lf 8781695135152958406748) (lf 1335429)) (node (lf 6778429477) (lf 6862945485923151052828) (lf 6778429477) (lf 6778429477)) (node (lf 1459221259480481796) (lf 891811143516471332) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 720660607338283034) (lf 1925227) (lf 1925227))) (node (node (lf 85771571798148) (lf 963877532842246168) (lf 85771571798148) (lf 85771571798148)) (node (lf 499749) (lf 900822191330246696) (lf 499749) (lf 499749)) (node (lf 7852499029) (lf 1153030368271532102) (lf 7852499029) (lf 7852499029)) (node (lf 8121131093) (lf 8117360113933724549152) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642887) (lf 1035945575126450262) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 9371954901322555981888) (lf 1466519) (lf 1466519)) (node (lf 139103322218653) (lf 8117306057544056471560) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050813) (lf 891802891542118436) (lf 17249050813) (lf 17249050813))) (node (node (lf 122606352326811) (lf 109963646206010) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 806232303625043980) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181475939) (lf 7305631306099873546252) (lf 7181475939) (lf 7181475939)) (node (lf 3195149) (lf 8191246184813662093372) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 6912598055) (lf 900818891990007836) (lf 6912598055) (lf 6912598055)) (node (lf 13490503816) (lf 135801497747504) (lf 13490503816) (lf 13490503816)) (node (lf 16913350860) (lf 792718201376342042) (lf 16913350860) (lf 16913350860))) (node (node (lf 9731940489) (lf 878307491728326696) (lf 9731940489) (lf 9731940489)) (node (lf 1071961176731410598) (lf 8412724196293774934056) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553951382) (lf 1112519964609069148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 999887084515262496) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404368998033204142098) (lf 756688309945958424) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622761) (lf 1117018065336205412) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 8117414143935113560072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887615) (lf 8781650068370359042084) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 35736342749213) (lf 136352864796792) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 76973800554508) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 6936768482219049484300) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 9445777904215524180028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 57727112224777) (lf 1135017067730141212) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 103366106153020) (lf 1794243) (lf 1794243)) (node (lf 1144045712428351662) (lf 84667764604954) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403111059) (lf 1035935128759353396) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 9298276001523035996206) (lf 105564995960976) (lf 105564995960976)) (node (lf 1549304248956272664) (lf 8117197971152999383048) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1153058410315284664) (lf 8560280130087163756576) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51131384569883) (lf 1035913685866692636) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001528627387) (lf 9372081019704308629600) (lf 138001528627387) (lf 138001528627387)) (node (lf 9371950412022486253726) (lf 9445624753240890982408) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8658083905) (lf 1071953475719954480) (lf 8658083905) (lf 8658083905))) (node (node (lf 123705863954589) (lf 1117018061578109028) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241712) (lf 98416626008090) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407143526599) (lf 9445579719443640451084) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375425) (lf 1153042459476590660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325701) (lf 107214464483380) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716705222793) (lf 9372062967922403770396) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695943) (lf 122057803939908) (lf 1695943) (lf 1695943)) (node (lf 2007267) (lf 8560280126788628873242) (lf 2007267) (lf 2007267))) (node (node (lf 14295670941) (lf 1135014321366990912) (lf 14295670941) (lf 14295670941)) (node (lf 11363716799950764785700) (lf 954873084648259642) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16846119067) (lf 6051252706886319079432) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 9445525689442251440164) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684894365) (lf 1035920282936459304) (lf 12684894365) (lf 12684894365)) (node (lf 8389107771) (lf 846775145363636232) (lf 8389107771) (lf 8389107771)) (node (lf 53332555735073) (lf 5903651734897633214476) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224555201) (lf 9445723854422925869104) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7084274890716363292816) (lf 8265006119719660945432) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197630113) (lf 135800424005664) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738601) (lf 1044912086343876620) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162443) (lf 9445732873716808532038) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3211615) (lf 9445777922907221852254) (lf 1597575)) (node (lf 125906229436579) (lf 8412471988117571960860) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 999897534573559844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 876643) (lf 8560009910810986151962) (lf 876643) (lf 876643))) (node (node (lf 112160656171140) (lf 878307490923020316) (lf 112160656171140) (lf 112160656171140)) (node (lf 3288637453) (lf 900825489865179176) (lf 3288637453) (lf 3288637453)) (node (lf 16443482325) (lf 122057803939920) (lf 16443482325) (lf 16443482325)) (node (lf 8389566517) (lf 9445525687243228184608) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797321) (lf 1117015865977405536) (lf 2214797321) (lf 2214797321)) (node (lf 1368215) (lf 1008922878186094676) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811344028) (lf 9445471630853560107016) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 8781541981979301953572) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966595743) (lf 1135009370343440442) (lf 14966595743) (lf 14966595743)) (node (lf 1135012671898730676) (lf 806241099718197260) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772475619) (lf 8560009903114404757516) (lf 15772475619) (lf 15772475619)) (node (lf 3326221) (lf 990895278289190972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 11074117765) (lf 11074117765)) (node (lf 15503532199) (lf 8264979100320919928860) (lf 15503532199) (lf 15503532199)) (node (lf 15570903176) (lf 135801497845808) (lf 15570903176) (lf 15570903176)) (node (lf 7449960551) (lf 8191147086930162090010) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879456905) (lf 1035935127954047016) (lf 11879456905) (lf 11879456905)) (node (lf 3288719401) (lf 9371954888128416448552) (lf 3288719401) (lf 3288719401)) (node (lf 6510272597) (lf 1112519965414375528) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 891800692518862880) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 1116976280136253464) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 8265105231896812109908) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 9445579717244617195528) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099734106334) (lf 7305757426680649449520) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53330676293663) (lf 1035944472192270420) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 999897532962947084) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004452) (lf 8117360102938608271372) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195179) (lf 999907975236206660) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 9150539909450900865052) (lf 97318121824421) (lf 97318121824421)) (node (lf 1810637) (lf 999902483382517820) (lf 1810637) (lf 1810637)) (node (lf 8657952849) (lf 1071941381092048922) (lf 8657952849) (lf 8657952849))) (node (node (lf 12147957907) (lf 954870335869190202) (lf 12147957907) (lf 12147957907)) (node (lf 434227) (lf 8264979113515059462196) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 9445363544462503018504) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 9445732852826087604256) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569869) (lf 756691608480841758) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004373065261234) (lf 98415686901772) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 1071931485487497224) (lf 70925010329693) (lf 70925010329693)) (node (lf 8658034785) (lf 8191246178216592326704) (lf 8658034785) (lf 8658034785))) (node (node (lf 123705863954577) (lf 1144050654458658936) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691323553) (lf 990890334647713818) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 999876089398984716) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 1153049056546455620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187435657) (lf 116561319952468) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 9297942726354516951070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 184724396580942) (lf 130853897093188) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023651) (lf 738678304382681120) (lf 2023651) (lf 2023651))) (node (node (lf 954862087250788484) (lf 123158725681248) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 134702859460773) (lf 9150539925943575281722) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555767837) (lf 7305631303900850290696) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889361469) (lf 8117414159328276348964) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719763613) (lf 109962840899630) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 891811141637423112) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838113) (lf 693631312992616460) (lf 8657838113) (lf 8657838113)) (node (lf 1157564759124213952) (lf 8781695110963702595632) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8265006124671624741008) (lf 1117002668952191000) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595480224) (lf 135800424103968) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608659625) (lf 8560280119092047478796) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342667) (lf 1044956066809086032) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d613e8324a2df46d40ac916ea36b36640a98e1a8f9b0c1c3ef87cca3670d344cd509fa13e14223d2c8550f4946c627991af81a605228d6d1ad02ae057470d51ad9d96053c73551ab804203fa8d4c33d07f1427e84f8814a34f1854309859b0bc5469621b8610a34700ec13a8230a3430a846fc519789e606a48cb519fa33a364c6be81511b9d46768ce814d02b639328cecea702aa38528cdc78d0f2f21543cb5199881a11728c5d18b012540de17390369033206441a87e6a32f05148cac01b015d39d673a8dfd02ae361a73ac15302be39d2565c19322452b263798742957b2b2455e87511595464e0269191807202128c7c737056a19528c6d1430a410d8617383c306c1462e3cb88550f1a462608f8060a30f461c0ac814f02ba36128c3d18702be055c6bb51879b36054c70e51859356269c3a889a8a307110437f91818af214228bfc2e706c145f617d8226a2f71204348517984e204ac042517784b2410a8bac03d02d2034c0805173803a08aa8b8c01d044d1eae41387aaa2df053c6c1516d8ae6141a8b5c11f00cd45a60c691678ace447e08f81c680d306a488f406780d20004033516582be458e24a90c6a0d7042483551618f361ecc0e7515f93da0dcc4fa515d84760ada1afc2e706bd1e8e3d188530f59456e1a38324a2b3013405b80b0a1c7139c8715157816e418a3dac7d50f69431636390c4a2ab18ac3148690a2a7067c3895151879e072a8a7c22d05f60c928a6cff51fd211c47f24ff588d611a47fa514b82f214728a4c11b01f51c4e2c38712a28f1cf42a951458e6a19528a1c6ef06bd45062078690a27f159c08f81cea27b0cfc1fc513b8abe142289cc12b064944de09380868f3f1f543cf5135824e03ea899c1cb0f6720d43d9513190aa205225cc6c7097144be05c911b002602ba896c4e70aa544ae05a9129809a032a893c4e70e6a160c2a95125809a02dc057512381a641fa890c04d017a02ba88fc0d3223b13cc0a2511b88c202e40be8098a2331b1c3618556a22f113422491158d8e1b0c2a65113835e0f2405a5111862a1a342ee510f8ba2194a886c2710115442e01580628f4f20d43d351098ade15f475a47138e6a154a384c7090e261a42883c3e307ea0c92882c44b22070bac1748026a20315bc2be8ed4a1ff04b404350fd8ade37f287dc7350ef543e60cf854ea1ef202c40d90f588fe110428350f3a1e643d42b1856f202943d687990030ab64022879c5650af615c47fe50f188c6027a877c27d0256022a876c199033a0c922aac2350b9515462aa84530aa143ae08884b6a11f1b0c1e2908e8e871b0c3a150e9868a0a1a873c6df0d7a1d34323872886bb0b9c1ae50e59b22055474b50e38b0a14823ffc7ff088d4386202803308fe105486fc7e31005437623f90db8f3e1f5440550d9867603e21aec3c306b942b61df83fa8daf1b0436b505f8d82417a3c7c8450f1d218e8568862a0831b048205091a1220bca86bc347208143560ad8e3c86a70b840998352a1a70b841a9486590ca218a868c6c1068a1b52867c31b080143360f683fea19707a41ff47e390aa1f8a864c0e90f29431e20290c38066430c049505f8c16417a862c4810971430e20a90c18f3e1f543f550bf903a214c40047c5909a1f123e7c8650f9d42f61c9907ca177055467050b9847e177a85bc5b10d2142d685182f2a11b1b041a2908ca1671b0430386d4a1631b0484647c98792194a3c4c7890f910bce16f82f2a15f1b0c374873ea15b219442350a5a14a09723dec8390f7942ae3ed884b909a212a854cef31e060a846d850a78d5e1c8a852c7bd1072213a851c7c3109142863cb909f90aa1eba84ec6b30e45426e35986e90e451f763c487dca1330efc20050979cee37fc0a68ed6a12b1b04356833b0da9424e2cd85dea1231f643e1c85b0f85423e37a874290632194418508d8d4e1b5241bc839106d422e3448324a1131ba4348508785ce1b0c37a8690860b0b941825085906221943dc50838dd21d02840c209049541fe2768144a0fb0b9c3778362a0f71b1c0868481096d41e636086a9140d41de173835c94131b0450444038d8a090c2d085dc87ff100c18583fea0eb034c0a250738ee20efc3a1507186860a1a837c17520db00f404c506b867e076409743e187e60f84192506988c6419e01f809a8fcb21143f2506586320fea831c461007a060c04c46db86821b6a406c7e310aa2032216c40b08594186360905f868a1b6a82ec6750d0e1282506c343141704340974289847e1782141c283061a0a22503c3450db128165028a07141612fc506505b868e1b6a504c3470db128165018a0909822812501c4c50996280a82cc2470b36177282bc6a90da5415605780b10112021c08a83c7068640e2829c33507f9414641a8818a09f090c12086528f8300b412b80628f0f1e1c3e0504d8c4611723dbc8250f6d412e27786908f7f21543df504989e61172823c035208b0944821c04900c5410635386d6a07f09ec044483b90b620ea3f6c8530fd940f61368088a077049419240e990a61e8a06ec0dd01d2009a81cc6c5047e0c9281bc3c50dea0d8281ac47d016940ce10e8223004d40c619f81ef025d40be12385e2958b179c2fa8ac4a05b08fc2ee502b8bce16542d75029821a12da813c27904ce0c92812c32706d20f5a2e5c5950b95) (ReplayFast.packedGroup 6 0x3e9481282b1237643b41f882d6a40f101c92980c1240e11bc2e182f70fde4a4630e87a0a50f3734081922701824a1c947c47700b2214c058842d0856454c0cf819905524a362ee868b096d4a1e69a802b1f2601247c38f930182117c7d192871f4a4a2e311847d056246ec9229289a126194a943c40708be494c23785c30c3a0bdc3f787e30f42105426d848d0a3a162432c8fa6a50b09340315283811e09348de528185ee17bc8de510f8c46443a93fc5b908be09bc31d861504521c6c38a927d86761b5a93dc0210455040e6e68437087e49dc91340fd8206005407e52798b6649ba8bfc4eb09da45fa93bc05908ee315c62c80c110a602c40ce81990552409c87683f105b549d60158257246a476c885527389ea1a42938c0c1204a0ac48dd819d033243b481383f105b149be22f863123331c6c38591b723321a42936c19323e949ae1e08838a4d3494c06092070c3a1e12933c47d224949962548aa2a4c702f402681d1033a066442a8084a4c31c44348525f88be497638a8630a4a705d4929525b8b820bda92cc7830f021ba43a352578162074c05a5255878a1bd43a35253a4a63e1a85bc5b7216d494e6e6814b22c605e47cf47f98b5e20b43fc52518ece1c8a927c44908aa18d2926d0ed015e02cc02a82ad0649492e05780550649492624084b6a48f169c31a52458c4618d2921c25900c6476c20a524188f6154a91fc26b05b5470e270813aa28700ec064826d05aa470c16d82ab2076450a91ec4dd0a0d40ee096903aa41f1374907523b8f3e024a91cc41d082a48de3f687e0a46b16ac20b5233806646f4918c213082d48be3f682f6a45b049c042522b8b7218d2914c53310461fca913c2951e8148963588722a4471c547d352218fda1e2a90fc02f0fca47a290ec03d0201486e01f8096a3f709d404247138e261cd48fd52198e6a153290bc0b920c548560878113004d10a62e88428a427030c8375211817241ba907c55b0a0d412623c9048a41b014c013520ba3b6105a904c78b0fda1072903c4e109ba392c4178fa0a40b204c2835203a37e0212900c26f05b547fe0ba8096a3fb47a47c351fb88b6193a8fcd1631f0d16ce10585b2a3ef17d403151f582c641d28f9c687097147c622986f9016647be156835ea3db11dc02c82a5016947ae01991e9892a10528f3c209004d21ae1fb82d88fa71f4c4354acb82c62b2a8f2c4f30e25478e39a877ea3bb01048ee519781d213848cb8136a38f03a4270813b232f003c3c251918b860bda8c7c03b04da02128c6c02b0125460e0939190a2a7030415880b0a29b00cc20a514783360c92887c475221d450e8e38084a24f0ac405950ef824204a4192505588ea10aa2d9c5b30b9a1692812c0c1056211f40594ff588ee016405a4acb81a603ea501c6f5078a0d7a42dc02101f121662e8842c90ab099413b832490a711dc02c80ae909b0b9c8c64845809a4152421c47d231d21060ae91828e5b00e4877471388f21c4a395c47d22a51afe23c91468aab1afc2aa46cd89a2280a2e5c6bf0b95172635f85c8882b101420a4413880a104a20bc405082d1aee35d86cc8d7b1af439547298d7a1cb220fc6bd0e51106e203841a85ef101c20f42df85be0bda177c2df05dd0bc616f82f085eb0b7c17a441d880e107241fc3ab204920f60b18aca90730b9c8a14835904e4532417c47b232d209e2338ff48fbf11e489347d38fbe1f4a3d4c7df0f511fee42687fa8f4321543d0401190aa0042067c827019d20b641c882e9053216c42c482590b620b23e8c85b0fa116664128598902320d4408480f908a203a3f8c8450fe11e164298784903b214c40e4671908619c23fec8410ce11fee41e86708ff320fc338459990521662223c7fd088d1fde3fd84468f431fe422347858fee111a067c7a1019d00463c28010a1af1b0486b50e7876e439a85cc6c5217143ae24390eaa1071b0c84150b3868a42ca849c6c5212541ce3619072a0b71b0482d50578d82415a36dc6c10db5281e3608a06a0b31b1482c42898d8a0a22218c40b086110a620584288e7f1b0c39f436585ce0d921b1c2e706c51d1e36187468e831b0c3a0448b881a122a36cc6c10db11b5636086d48da71b0436947458d861d122efc6c50bbd40be362902e8bc71b142f145db8d8a176a816c6c52059177636285dc8bc31b142f0442f881610ba215c40b0855169620785a4841b0ba410650298d8e40a225ac6c7096912f636384bc896f1b1c25b44bb8d8e12ea8ddc47d237544463419110a0f3181c83c51e1891a1472411c8351045477e2ec824aa3bb0c9409482fb01f1476e3f1878ca3b311d422e51b789d646da8e5c0c1024e464c13b826521da472c0fb51d78892114c28e51d5855242028e9c0c1032641fc0fe801b01ae0f7c1f880ad23a30aa419250f988f6139c2c290f8a39f11f48e6c2b10ca5472e87680c107be0b241928055015947260bc81270401471e1f891bea38b010411551bf809e46fa8e1c3df055e0b628e0c5c10c211f5606187d4a37f01441925085a10a096a3eac46102fa1e4e01b8098811f1f543c9408d811a004c04751bd8092442a41dc11f0ae6073a3e5c04923110c1e183867110761f2a118c273064908a61188017045146ee02b82b3016146e60d18324a36f13a4348514da29a11b42379006902b205442a87af0395)) (q (ReplayFast.packedGroup 6 0xb42994c5eb20854436095910ca64f160c29047ff8baa0c92081c7ff08c6040a7cfc02f23d13e1e3f184149dfb188c32a41038ffe040c69ac14b069d029e22980a720e9040e3ff803d1dfa040c69a80b7012d3a9606883249c9700f487841039f0e1ffc0818ea5264e1184725931b1f3d4c9e3ff8efd069d3e8600391889c971ffc2308f9f089a3bf427084dd1c963e840d49074a64b00d4991c49525e94c163c29304a64300b4904531d895214ca77ed31d0ffe02dc0c18f9f02d2392c27081031d4a3e1c8348efd263f00d498c531d8ffe060c7cf81691c9613840818ea51a6a3e1c98dc02f263312548b6881908294c5e2d39244a62b11bc9485313811e018a988cf93261f06b4057530da52a18d2985c59b0d214c26270916c98b34bd40018c58a60f1fc43fb5305902645b28a4c02f082a45240305303a0a245b28a4c48d22914c068b68813102e03a43f281370006105297fd13122d94bf639a864ea5f744941e39158a5f311ec0d79124a55b051c9568144a5ef09d411652f5a5e61052422c47700a610b4422842aa5e7206491e52f186521aea977c31f056d4bb6290851d0d621bac34852eb8786051a974c8290e014b9e062809aa24f02ec89352e5a0a2111a971c4bf083945b624a916ca5c3090c2d0820ca40b013405f8f9310aa481296bc6232525489e19292058256464a6e6c11509751ffe6e682990ffd203620a880d09a946d613491b498b31384965856101d2481262bc4e313c711c43c247ff9b9a316462b89e31dfa1ffc23b9227009a02fc96b8fa4a5bf0ab405651d1829a138c0c68533103e20843d287f1026e001c20e4f93815e47440584f4189161a423ffcefd0ffe278c81e8f408fff37347c38f9302063a943ff92db82b64b02967c2b3056a0c923ffcefd1b9a040c7528c5718b23e7c3ff814b029a392c276907501a606a40d3814708be4acc42684350b2216e438a85230c62463e24e92948fff3e7c6e68efd1f0e00cc7c9840713c600ec0818ea52186024c246879b0f66117c3ff84ed02da034c83a851d01f6062c2ac92ce9e833d0414a8dcc8fff3bf47c38dcd0066024c3cf8f93080e392c3ff89e31b9a315c62c843525b6489a7d2c04d017e463a3ffc46508f611f47d08fa509c618743ff52dd835a06bc19252db809a02fc8fd92d7815e02c4095812323a30f1c8e8503d8076013405f903ca5a3121c25c523d8ac248f2918c16d23f3034c0a349e382063a946e689e31f3e056c8fc49e39b9a34d401581031d4a117c4f1814b029a392c27680d320ea051c0d481a71f4248247c9840b08ee1bde37b845c93c737344f192311df9488e96b87ca93c74b446e68d350056040c75289e30296053472584ed01a641d40a381a90346069c7d092091f2611dc02c842b096e1a1c1af52098f96012423684a92411278e96881031d4a34d408f8dcd00563e1c8638093091a1e64020878f0f963e4c9118e4b09da05b4069907513c604040d19296a5a3040c7528dcd086e102c23b845f25a2052c0a68e4b09da034c83a81a725b311740a386f78dee0d7a968cdcd25a248c60818ea51a6a3e1c08f802b01261e643c787e52462019a96bc78d0f2e4632968cefd25a23e4c20584771f0e488c72584ed02da034c83a8147034e0d7c37b845f08b9488e0818ea51b9a34d408f802b029a024c3ca879901d21e3c3f2918900ce105c00392cb1f42117c27385a7049a373469a802b02063a940a680930f361ecc863848d08ee102c08f8c5718b2117496b92d90316071c2ac857f2446146a96cc04108160164013820908ee214c05a80cb055a08a417d8303064a4a54257848aa5af010401080d5045a0c0c94a52d581aa4b4e256848aa5a3106421b52cf8236071a966c21f004d4b2e0c684e3026d4b2623e80aea58f015402b8324a32311bc8c851b9834e46e2957c0d3255e41d2962d29508b94b0e5018556a583101c95352bf803a08b295ed19b0f954a1e2059286a577048c19252b980ba0c9295bc3c306bd4ad622f862308f24124207926ea567117c38d849f0a454ac63119048a55f148c0a392ad878620e2955c25720854a5e19c812e90b34a5c049435188ea2162081d2a902050d3e01e809e860f0d3c1a88306a553118c908529f88c64a6e01f809ea50f188c8ec525388c6031c04e41038206049c0819253009a02f4954527d8d5a49f2929c103024e040c05e804d250e494c62b8c5925364aac13e82690c1243b489080ad03ee07e4224929ea557040c05e9192a3f700ec8fd52878206049c9434b278952170c5935287820602f40269287255300e404352a7892a430a952c0f90d7203ea1b0c6ef06c14a1e08181271b9a4a6c7a08103017a315c62c9193250e02f4138826121da214c21a52a3833e11ec89052a1817a11f48dd90ed22414a7e22a83bb07f61ddc318529d8b12148294dc10324a6315c62c91caa53311f48a95297a182105a94ac6270c4a1a42949c45f0c6947f63f888169f4712a420e41039b9a34d408191fd1f454a1e14f8efca4f346dc348862708b947f68fe9226a4ef11f4934c6230b7249e28fed1fd24ee3e4a8fed2871f3e316462b92711f4a00ac203846f24d21f848fe5287a4fe0a6477e4fa3820634d46e692871f46489a947c5a7082d3e8e060928f1f45481e3d0881e9f4703047cf8fa318ae31647c98049240e) (q (ReplayFast.packedGroup 6 0x1c8431b549d8fca1fdaa4dc40b081a5032a4cc883004d525e3b39040a15b0d043b790aca92b1aac504549386860c9298ec4dd2639519601d82f904e2089a061c0370186519238fc71f0d215246277854ca91f0164013548d8a42147422e871f0e1e12748a0548b82d241b2a44c1a701a64b62a43c581149152161a1827ea21b00ec8865483841a009aa40c053011151fe158863aa38f0d3430e91c6a8fb046c0e7547b88b2009a9d1c2b1274547d606991f509ea41fca3cd2a5094203ea168d1bb05a145ce0099172a8ef0074201842ca55700b4955547588de510aa39c053085951c62cd85daa8df1b2c4db546da4420192a35c11b00cd410e024904324424642a34c34d02ae04eaa33c46102e21e4aa32c17b012d518e17e8226a8c305ac034545f82ee0fbc1d3545d84c20824113545b81a2048c07f54598b7a16d4348545788f602baa2ac1eb03ae214a412c46b08d23f6a3e6c44d10490b8617083b30f99514e23e80590bae10b2994c02f1006200440287e30fda1e3c9948416a8a3186c3fc544f8c46117c9c08ac908b951362dc944b88c64912914c049095248a420e544989c2054409b5447805e1052a22c57b08fd510e02482f6a883094403151e182964782911c15b244550fe20a88190a0950f605781ff00aa015c883543b82b64c6aa1cc115096d50de2dc8632a86b056c91dc5092476206aa19c15522c550c605c942f833e214aa16d0c9012550ae1f282d2a8531c5c319542787ca48fa99cc4e70b064ce2a12c8530a7e26c295cc05b2571508e084854ea843008400b80fea35701048d5822ea83f01fc097541d86be051aa0dc7b32833201c23f5417834e0d7aa0ac3bd03620c3c1fe51d988164762a09c14d274d504602c8477085510a623a8428a81f0cfc1fe540d821a12e2a05c31b061604baa04c959129e13044a85359a6b2018295fc013257d501e4ac84cb12a54ade0a392b70289501623394038afa11faa00c04101fe008411653ff8ad611fa078c36b1315038607880e1004d4ff625b86cca7f7082422b803b00a2009a5a7c381070a0dd456d4aa9969e2aac2f68aa8a7f311a49fbc56308fd4fd62e8805927e712dc2185303a60636ea9f8c02f24164fb2083c10b020e009a9f7c41721be11fa9f6c02f00c1487617282eb24394fae0bf93e98e32147a9f3c7a7100d4f962d891b690b300cc42c53e38222009a9f0c56309522c929efc5d7086127fe087802693f727ec9ef89fd098a27fa9efc4c9098e2cba4fdcb2513f61344594438987120dc457d53dda1be104a9edc45b27b3113431852f18d324bc23c4c78910c1490e3e78856969f17e42f78b3896871b14361864e9683010407c4b3f81a203e2502c02f24851b3650286cd167e131c2618b42967f2d042668b4e8d9b133c36684c9167d3a9602080fd01f60b9475253b1a37e022a9d7d3af0bea17e459b53af955617cc5535303895237028a9cf1122a63c9a953d3030f35454e9d784691e6a4ec422f80691e5e38c4953815122a63a2297fd2ff10054ec60a593b1254f101423192a71b61454e2338f1d00b211ac79c84691e6a1134224872b22a63cec3358ef2a75f4ec422693cd10061e5c9d78e8927b2118c6d893a926f638c29ecc14b02ea4e9c6d853afa79a200c3cb93c9275d4f5e40193cca7ab137423487a0a7a713840a8916ca7a300049d54525a1b64e9a28fc51f089a14929e7c3c7056d4f362b7847ea797044c0848086a79300cc9b152e7806e4b9a9e3c81d0fc14f161f582d6a78713cc0cb854ea78311f489053bf88da12a48e853bd82520fc410053bb892a4ee620a88190a0d4ede3938a6aa76b118c83653b38ac643829d8c45f1e5d4ebe2318db0a75b012420e53ab8ade125423f90df08294ea60aa93a78066024a9d2c0870112042442a53a388fa02c2973c46325cd18ee23e91588c6718cc227863aa0e71ba429e9072a743009c881824106491bae37586ed08b94e7e1db841ea73b004c00e822ea7370ad40ce80b2a73310cc0298350a72f1e043bf86a7140d4e5637390d2a72707b41ca83fca72306c40e9938f80b211dc058538d8dbe107a9c5c3af07b14e269c48aab155217a45535389a71217dc2f88b34a7132ce42f58b36a70f42fc29853858c4618da9c1c6e90e8544ee26e913aa703139c23c845ca663056c998933ca6ff0f2c3a3537d89164c329bdc19320e94de630b93778dfa18da975c48b25291eee975907484b7096c3dd85aea6eb03040cf81fea3a7059c8e9532f89ce4cba412c45b0c691eee41287baa6e7116c28e537180aa0f829b7c6bb21560f5a9b6c03d0306027a9b5c16920e94da62be935923114d9e9b290db26794d96015936382b6024a9b0c78f0f954d7e233935d8afa4d6e3e59359a67611fa9abc17d24a54d5605d9062a43311e490c535382aa1384283535182c64d3e0cb9074a69b1b04307534b88f6067c05752e5a41e13749725349833e07f29a3c7150b1214849a2c45b0c614d063cb93412687200c23f534180921e543cc87ed0f1e0184263841ca67f0fdc16d533d8aee11fa99dc08f10154ca699482f6a503119c94053398e2a146a99bc83902914cd62f382f6a6671fc44025331a1b6024a997c47b0a9d4a0602480930f2a1e643f6878f25014cb627087a0a657067c8125241833e4902168c0c1204a0ac487683f104d6) (ReplayFast.packedGroup 6 0x56c42c54d5a9aa2002a7fc41721bf437c8f454fd8dfa18caa7dc0bf01614fc608893f0a3eb058c8fa51c782ae471a177c36f05dd474623691d0a98342bca60536f858e4dba914c46d245153e6233933ca68f117c9a3528180564a02389c4790e2546260179188a1470ca4851546989c251a2a5cc75929714e4e19a93928b3300d491a4409805a48d2171c4090b31033e17180cea8bb118c04d4657877a195aa2dc03928b54fae01d945c8d7b0ed435e53df88ea4f7a9cdc58927d54e561da9394a3cb11f49cd512788fa449a0cbc19723c915562f58554a22711ec88954b5872e52d2a7bc77321ad18a608690c48b6718a42d950eb8d8e43aa859c6a9216553d622a8636a9e7117c31b54f185fa08a2a77c7210c6553b62ac8520a93f117ca4f54cf87d60b6aa3fc4ed23b151e686f8416a8c71c5422f85209f3b1c847ce543389ba14ca953d2a727914ffe85f8534a237010488d53f1821a12c4a3c4b298fc247aa3e4c7c90c9d1b2e25486cb16514fb621580390816034c276907f028e009c08a83c328ee090c3968324a3c3166c2ff902ca26f161428e51238082518a88dc2fd23ce43bc5a050f5a29a47849d34fb982da448a7dbc04927d93e9e23394429f3b13b40b985229f2305941aa81950285038610e80e09e97188c3294eaf8b56216272ac567095211b42994dd7807244da69fc4a30a9d0d461a88fa698d70d1c36b4c69833a46d21a8ce551d5e0d4469f8c69100602f4026934b21e931a672a8eaf1f3a375c3cb8f91274e31a47db8f4a98d3052c1a88d3f18d631a48e54faf80664eaa72ace551f5e3ee44018f9d1bae1e5c9e48f909cab3ee440187970fc6117c7c881b31f3a375c0198093229a052c0a6848d1caa13b403485910a393ee67db8f4b22363ee49a7c46b2805446e1a894b71a7d3ede7ce82951bad3e767d393ff06a234fc88d846708d63e747dc843328fe3edc3348f4aa23750cc88d90631f5d446e88d8803269e44c47c893f127a6395288dc3511a7e00dc23f9403223615bc7d7543386a202dc69f53ff86a234fc05b83511a7e4ffc3ea8faf020615bc4d892a30b154ffe75781030afa26c48318592a7e305a41a88d3f26f702dc934c4630f250d469348dd706a24d3e9548eaea56b125490752699e0e3e9a908c0df004d3ed6286845c9e0f3e440178f0710061f8c20b85a70f2e024c0a5944706a23abc3e6937b1caa484424a84691f5e3ed42c29268a4233e4401787970f9a1f8ca23848d0126052c1a88eaf080a4eac7d7845f0c6a147430b85850f42138c7da4f07a1ea3c1c02183511d5e4d2c0609210a4d3169c6358c690126052c22f92b30a3a12749864f0786a23abc783846908d63ed47dc819f204a484614a8f4a9e0f3e4478392111caa50cc7d785a718d631a422f9269093a127c98652699f220d449088e5528663ebc22f8eaf02f211fc2ac851d09ce158c7da521fa43e1e62908c3511d5e058c034883d1f6a3ebc8f4c4690aba11fa783cf0721eb4fe47da4f079f2200bc20b87eb0f3e21640a583511d5e3c1c7d793a924223954226934e9e0f3e449f8802f082e1fac0478063023621640a583511d5e31ac634858508f6067c0fc80c11e96198c12c829f1f723edc9348f068f2311a49ff43519f2200bc08f879121ea4fb43e5835108ee3e7287ac791020615f495a47919f2243d46eb8103005e15f420b88590fca052c0a688051caa533c23f4351823e3e4408190f51bae15f402f8351087e4ad4033824d0b4e01247ce8043005e06cc6358c690f221f94407944723d212347d794ed0ba2173c7dc846b08fe200c22f926f0f2e116c049814b029a147472a80690b2153b630784310d9253b23c8c5a71f22040c87a8dd7005e31ac63487990f214ad62d38f91020643d46eb802f18d631a43c6878f0f2e1e46402809326ca11fc0a68faf08d211ac72a8fb5256a3ee21a8c5a700923e7402181030afa047c21584a306a23edc2fa80670f2220442f984d686a301247ce8043020615f408f83511f7211ac23f88050f1e203c03384d7049a1b2430a54ed8946135aa75d27d0c2953a626e8508a9cf056c8b15141881a450287ad0f51f4d539697781b0a1eb43d47d7936d88c24db287ac57721ea052c0a88e5529ca533e23494cea9cb3e44a71c02f275543d67c8849521e953860219148a9bf02ec9d150f5a88e1f9c3f29051100a43d2a6ec44108fd536e0b48068a237446c75754d9927a13244e254d78d561b4aa6ac40709ba11b43c251ef89ee02cc8f794c4a42348446eb918d02aa39549a8c4f326a1534e3c78805279953460248fa2a833141c23490512831533e0348fb4a99b0304a1754cba31a4f5e3cb93d6a6274c4c3f554c9890212d2a63c4dd13c552de02680bf2745195e0ec940e8ca3195c22a8650a14752dc85192f0a98b034c0a151e7881601748f34fa388da3e8aa61c0c720d153063a2908f077e0e8a381c6e30e0552fe35182f2a33f461c8cf45f78d2a17dca5ec3310d7552ee17e822ea6df0cac2fc86990ec24dba177c7db0f8a0a6417754b98d2617e435d54b78d320bc2a5ac33529671acc18254b18eea0d0482054af8a2e164aa56c6a70da552ae1e48744a9530f041b254a787821952a52c58503f51af637386bc8d5b169c42c433b8d5a0ceaa51c3bd07f90cee19d86d8a9430cec3568304a93f)))) (q (q (ReplayFast.packedGroup 6 0x2d2b38c64d0c1d59be82e8364acdb11ac9d5566b8316214ab17d62f23d159a617d80fcaccf12e42ab5291a522200ab32d3331f4547fe05c803723fd54ee02684352a75598e36386c30aa10676246851e811b11dc21688530baa06740cc91b520760232b30d3ab1b7d1f7e0cf87deacbf1dac841565da1d610c2b2dc03b025a5502b2cc3bb07f5595e1dd82b69a7f34fc9d6565581a2009ab29c3d11da558d60c58fb8abbb120481480f88f47053cb1a87a32bb9594635a84a0ac9f12b421585fd0861593617e91232c9700845a0564982a2138498d4745877e1d12b23c06100c6046c1269400ac8b04bc1a389b6ac874eac7b856418f223dc2842c555046a0474842563f823e2032b1ed3ab1eb958ee21584310ba210fa9adc57d005e119c9ad56398bb210c2b1bc14f2c6b0d34aa7563390061f8ca2388050f1e20043f68467275a130c7db563181a606c2b17c8032c5b1f8c7cf562b805e58a623393aaac4f00bc3e54a0ba1d6040407d8339141558969698690ac47082c2d25601823e5802b10c4a31019093e12785caac3f053c0e7532789ce4c9ab0ec40b08ee5222b0dc7390df558662d38412ac2f193421856158202584e010822eac23106c02585caa3f305a48fc560f8afa0732b06c6631bdd4d863da81ca90574d8440245cba056172c418882aac172d0c227809aabc304acaf0560989c6481cadd5607a0a24c22b02c00301d25122b01c29302053166246814b18b14bbe25080fe86370c6c9775601892a2032affc801103a56eaafec2e505d208b2afdc46708d23d7aafcc2eb05ca03faafbc5771ee157d601a93aaabe7060404b55f18072048c06880faabdf09c41308324abdb1e446e055eb893e1a42af4c16b028d576605295cf22f25762af3c4a92b75579600082f6abc7042419255e185f62d02aefc12301a20462aeec18d2b99576e8dc8fb8a6031254270815126015766a8281b0abaf15ac88055d5891a104a3ffc4330e5a1ffc21655d387820adaae7c03b009a06b405295cea2f300ec02680a522f246e28bec03b04e245f28f6c18b23d957460108226ab9f45e419255cd829e4542ae5c1af2b930ad47fa559388ee564a8cac47b035246540a455c7a1d6009aae1c4e12b85571617e839eab87054428355c1856a06bc81a55bf87aa15b40e5423184c608c2adec4ed0a4542062e99080ab7706342718532ab73034c0b480faab6f034c0b58b40a5db4bb422e53cf90a64f3c9c755b582d25312a3fc46128fd56ce0ac81caaa1f188ca87548989da5222918c4ed246156c61e981caab5f013401d9102ab5b0ab405995ab877a0b5a966c225259949ee00a927aab530b94174822ea9f709ac17d8228a33b010c9429172a30f0134a7d49d78122461c8ce49d593aa17b44eb55a782b2057c76551afa35e0622987c055261d569627081550a11568e0d4903500360522ad0c6c30d8e067c2ab559d85fa5672acfc29b1a7956760bb9598ab37102c21c887cab330fac1d35597889a116c31b524da49a0c7c02b8f92a49b030492655958182016442981991f25564e36286c700b210c2ac8d59102a6057c73c55919ca605547d6557d8b7209bc9a6822905ca55f2ac7c14b02b246740348fa8ab1b3ab40af8ed8ab1712042504f0585320a6c782558981820ab40ce80acab0f196c32f9018ab0b11ac2338d54ab070fac1fb8350ab030a64614557d8182493cabe82a9055a492cabfc3f104f20b6aabec0c1016202cc16a8055033a409aabdc127232555e623384691aa1044e06082b12a5e4794311847d0caa044c16b868907ee1d0aabbce8b0cbe3a32abacd0b0aea340aa9cc45f0e4254e2ab9cee50ad23b7276fc55d0aea3b7aab8c07b017e4e3c15682a910a611dc205804d007254148c9910302564814a8f89ff8d8a10c203dc0bf271e0ab44298477296e013413d827713fe01ec216842b2222045481c49ff84ee09ec05f938f055a0aa44298477081652dc0269103108a547c21886c5080627faab7c04d007255b621a8088a4f3117c93c556b82b648f2ab4c45f0c62116c28d54f5889253d2ab3c46f27594ca60249328aacb11ec15886232289558e14d8d3aaac3034c9565479a8f21e42aafc2991d11557614c8f26aab711a4aacc4e30f09278e26e861d13c5555e3cc878f0f2a1fb423691bd0bd6510aaaac0492321554e1359528aaa3138426e8e6ca62311ec02680bf2621553e271818d027140fe02680bf007240faaa6d4dd0a11552e17282e70749552617582e7028d551e08781091681551674281551c2140562b585812029550e2d3926eaa8309c4042553f81a605ac02082fd020149ce27b9272aa7b0134a9dc0bd1bad54e6a4f845b0a4154de0d48fb8aa6b11a49d555338542040aa44cfb902da5222a98c43f085954be23d819f016554b623d80b4aa570074891552985f208a222ac44908aa18e2a93c6b7060954961cf816506c9492e876924a82270ac423e8623239e4e8c32a82d505ae02cc08983cb067a40e2a91d24f015d54862c88520aa3f1b1c08a8324aa3b0c941049122aa3719d434285beaa330e7c09f83a6aa2f1c5c9c1534d8d8a4d32a8ac17721de07daa89c3352945544614d8350aa1f17448e7550d8b7253c2a85d2bb2405542622f872102fe438a4ffc04d10aa01ec4ff55078d5e16faa82c1232325540e14d8102aa03) (q (ReplayFast.packedGroup 6 0x1994707550b9ba6053c6cf42d9809a02fc15680ad077a0b629dfc567277d40f60ad954492ff144c07f407b80f602fcabd9571207a25fa9f9d03d2af5489e14c829b1e054446347911127e540fe1fb85890401275ea82922680f740fcabb807a839305340ad96f0838b00cc3f1971e80f701ec81f82ad12fe00cc02680bf2b1e11ec057818b03525cdcab8843504f6464c16d811b02560f340e2950b0b4e105c3f387b313ae5b84b9985730391275e01984170fce1eccb0741c593ae5adc0e25737ab1e013405f847b015e06a4987903f055a0aa44bf845f09ce55c421a827b23260b6c095908b06ca5cdc3908185074a03cc2915737a81e575e2c1971aab1f01ec81f82ad12fe00cc05f94b72b1e55c421a883504f6464cb6a82db02561644b9a950b0b4e105c3f387e520a22014aeb95b72dc21254ab555d7abae11fab9ac1852a71563e03d903f055a0aa44bf804d017e540cab88039086a09ec042950505b604aca07908b06be5cd42c6958f2bae169c441924f269a440c7c957358e2a48c4a7a81b1015d5cce0a6815b1cd501ee81f807b2aef09b47d2407b92fe01ec73e80bf296e5b8cb6a82992aed01ee03d903cae070614b81565588a2493ca7a86af0b7e19fc2ce965506495cc6a9394b30c653e9601d96cf1f4a0ab415480bf2ade541409585b9269a0c92b64d6c929f140fe05f938f12fe40f481f55b785323c92ac7c03310b251e40ad958ea07f02fc16a503d84f610d24d9c149028a05941af497fa07e40f402680bf296e25fc15695b700f60a24b9889b50bce17b44d99079136d5cc601c887d010e440c09188550532309a4d7c123010d25fe81f903d009a02fca5b80b1271e02b423d973112fe5ccc14c8039279612ec4d7865b1e6e12a478f5733a07a013405f82990516309c611899700720f0c9d25731a96e02fc81e903f009a02c423d80ad271e5cccab7828900724f2c25d82992e615cce81e955cae633ca478b8b271e4956de81f956e8e3f1c84adb470f8e1e1c7a80ac57720295cbe2bc8ffca11719f4845572d82ee0bf41ce572b853633eab94c49d01aa03eab0ac2fd2c2942ee85d815b029a33bab82c14b02b605346ac8ced05fa1c847dc970505c5452e22f914aac2b0104b0a53898bca4e2420191c4819b04c4a348189019a001c8a4572784d6097c19245eb928617ac4ab5615882e10542d3848d2c295c9693d9148ae4726dc2f989b2ae430e3c0a4571f882e5c762d386329cfb0a6c73e571b8e2a5c4ab8cc46708fd5c5e0038fa2ae2b4e8412283249a1f0a6c6874393845249ec3e68392ae27117c31995972e0e1482b88c2d303ea0b529bed30d01aa4df2a85c039269a18cc38e94b529620e6430782472be21284347950aabe300e4af8810105d60c9289bc4e702f244da89dc6ff22755c3e22f92311f720f0cb8741a5834a0c92b87d4ef06be20e43138630ae1b1c542c4877ea683119c9a0570b936e133c49d570988b6148a8e0c5a723815c1e0a586acae0b41ac1d357038e4253bca4f95970c4a4acc2df5701a9de1c84a4f85b72a96565c291849d252a0a645b856ff842645aab7ec0d302c603e2b7dc29919ed4df63e6937cadf3169ca3c56f78f9a4ab431956f5907218cab79d4ef0e42117ca4f85b10b6e552cacb94f508b2148c24e92790532306ab78c2991c5d5bbe219842aaddb1c5c3be56eb85323a12aa6d4fd2a995ba638a8350ad7b00ccb5e94ee9cfb0a6473e4d0f8532343ab73c26f299d5b96390845f0c715b8e14c8e82adc30a6479146818d021282b6fc4af0a9d42ee85d8d02adbb15d43cd90512b495b6eb6782d505b60eec1f0940ead970efc32a42ab85565b2a988d31108f60c3c1859204adb305ac83a56d78d8a1b0430956d587da0b6ab69d5192da30d941cf556f817e55c4ab756cf85ca0ba411356cd88f606a405756cb855e0c92b64d0db27915b1e20b84150b4e1234b62c04105fa0614b0a56c382b2056c69b56c1a04e0b528a7c0412bfa007402a914e9c333b0c0348e18ad7f052c034568185ca5a02b5ec5a7082e1fac0479188ad774b748eac05904be17648ea56b9a3ce46e2b5bd0a10125420602b9080ad6b1dcc93e56b386820ff2b58c3ed05ad5abe08d82e2ad5b315c400567982be054c7355397a4b24e5c50386750e8d2fa627c845c97cf278cb3c4b8b97ce2fa41924b8997162e2419256aba57212cc21856a98d861942b53c4dd0a090e4e1c98146ad4b008400b8100ad473ee473856a185ca0b9c1ce569f85f64ae2565c48d15955a7636086c30f01465e8cb8794ad3749cc0a45481886652022ddc5bb0d6608a27c3c803091a3e1a87ac7970fc643d2b4cc24527415a5e02c842aad2b05340c695beab6f13b40b9852085c70bf4adb4207840e0b8a957c16d09da4abaadec16d2b795a4e28883a0ad23182421f54e180365382b47d5df096a19e424095f128b605dc18255e78ace579a8aac45b09164552a74c56129d11c4e0cf8712ad1b013405e965b2541568e27995a2a7d306149f4563181a258c21c8c3b9072220e2b45c1790a3d50b68dc8ff4a5970534a1692caad13103c1058026a597053496556878c8214c2b42c863083d5a0e2e08fa6a8a31864a285681866a0c92b3fd5ff0f2159f602c8477085a59ee9c78247279d59e63f08f9eacef0354250567582ea03e2b39c47b033e) (ReplayFast.packedGroup 6 0x194a38955d1a1e117c0c29700aabb01ec5b38b6319964f2cb9c55078cbe337a9f2c5b727c951c622f804104de48ac9ddc5b90c4a08ac2f1c2090bc646928d8c065083218f403d8cd52e8601048d884391aba170c144829b02060614b828a5285130a24a388403045546c603d8b8117064f2ca814065a74a01928c0c0bb28b920ae069818880cb4604032846f10565cf495e482b80ca4604237973d08de2eb45d491b124fe4f2c6d38ddd005a20aa8d8c46f2776377499e880310021fb4ab384a31b9211bc20389e3262a471c6ef84db1afe11ec0d492c323614eee6e493bb29db0a5c6d353bba86e1c549c4c65f1bc94af632d8de0a337053472c518180ca4eec6ed829b020649fc7e595550fde1fd43cb808f26ca216c0c28fc690b700ac17e8041009246f4030824d0236033642d912280cb019406690c181761e9e01e95f2819b4d6c0664447805e061422f87212e3e1f843f28785100a136ca76847e819b019422387a72182539c06650c180ca111c3d381850e4207143f795552de655723d3cbb9230236aa223c61d088e49fc024919b257a4d9486087a6a57b00bc23784071bee55543f787e30f425854270816b1b0549fe137950ca33701246f987a70fc21fac3f6808f2aaa442c7ff824d2a191e9e17e802f082e1054b0a85a7091a052cb23919b274d111e01796c70fd6023cb134065a74a0192066cf23193a472a032c06526b6540c93f4065a6b601940248103019a569c95e40cd82060104032861d08de101c6f9815d271237d4a838d8309c2471c223878b0fc21e9c066550788f606a427991b11406155c25193ad2c5a1fba9c4c40709ba02fc98a86fd0fde50dcaaa8df680cb4d6c024810300ca49fc0ac92bda74e1e643c79188a4ff59546d54065820600bca83916f257a106403d8437023e49fc01780490c7a37dcaaa87ef0fea1f8c047841700ca169c126822906764e22a83c103053600bca9b9506ae8f169c2e091a4ae8b169ca14482b90564cf29ddd3bb1e155d0e03d8d151706472aba0c1a901695cfe37e850aae7b00ac9ae573b8ab255a638a9568ae730a5c667571788be1c7ab71d7132d6f0714b47c5592685582638a8632aae302d416580aeaa0f48246fa54b78ad6003a9f9c46f0952534439387f3104614c28e5d181017600f4af99654a3034eeca5b93f32a0e59546f98d99006a11bc203861d239613840a887850fc2204c20b85a7285218cc8c08dfaa39718746f9846f1b0605ac03491cb1be955be8d78068aa0f5b8ca7396e0aa0b15840c68534a96f59540c287212a964f2cb81546d849a184295ed2bd274d4fce03d829919a94f2e390818508be53bca4f959729ea16c42db84590a46127493c51818dfa46029ddd307274b02ec2319311807a026a987c24d079a0b6a983c2991bb54b9e1a59263835246c2821c02d2085481606995e8a087095c82151cb880e13748c8d30729a13e9691b9554801b00341474e658092095ca369190817f278c40994e880f701ec13680bf1f4a0b524e3c65b1b3d26be94a96e4834f00047d1407b834e01ec4d792e7175926be0d3807b053230524c0c797100650120d3c1a700f652dc789829925ce378a0d3c1a700f6013405f8039220a14dc04d8ba88a6f0a6460941a7a5ce069a13bd1c71001069e13b81a72ae201ec6ec8277034e14da320c65b1cc9003e271818d029a11c49658093001e1e5440e955b0c8214d242ac65b1d8914deab8807b05b30a647844277a62200e4ab8804d017e5624abd91cb10aa09dc931968e834f14dc0d3807b1bb6260432d82d91bc1069e05f804d135e02b40d381a310aa0b5229bc0bf009a26bc058847b08de101c03d85370c3a0a6473f8f0b1e1e582471442d984f60b624c0c0bf009a26bc058847b015a00e4ab893a5036210d413d95048a6f55c405f804d135e02c423d80ad1b9a062c228846f007201ec06981a70346009c42a89d704860a6473f8f0b1e1e15ac25494031302271c4008649103a14da4d7c0392ae2013405f82a9055a275c13d8855086a26ba31fc63f083512ee08684baa30f0a6c14c8ef8973b157426e93ba904312a40c695bb09c6053c40f88210f4a1fc4b8b8136972b11ec98741458b4e493a03dc04d00f602fcab893f31bad02ae5ca8b93064901ee5ce92e700f652dc055826d04f636cc6d5865b1b6102ae5ce80ab230e4b9c03d80bf2a0a3e940a24b9daae202ac973920504ee09ec21a8b9c9f27103c22584590c6e541c31a4b9d8072013405f80af00f64f2c5ce96b70cb63e4a902d2e70156461c154807b017e54145ce96b72ade481432f8bcca40b02fca8296b7230e0ab4902865f17955cde01d96ceae670a5c6e5556fadaa0b6cab795ab07c1595614b8102ab570a5c5d1556f852e2e92055c0ab2ade09b4ab7826504ee01342288039220602fcb2a82ad2b5602b2055c0bf04f602ac16a4f93809a02fc5e18bc51f255ade8c382ad296e2f245e39204973b461c1568bb9176a48120a2d187055a2e745cd92048157013401c8451220611ec22984652ae24b9c03d80bf296e0aa415680ab2e66464c7d289d70cfe5adc10680d301ba0512b99c03908a2440c136827704f65952b5bc40517622e645dc8bc917825adc5ca56098afa5822b78cd9d09ba366ab5bc56b0c3a58262549608ac1f15dc2ae8d9cab1f11ac2348e06aaef))) (q (ReplayFast.packedGroup 6 0x30e446f88e92d920da45cf8181186120fe03a82e700d601cc4d689a3132e1a941938369212220fa456c1c10d0719ec34784a0874307042c982de83830b7c189830905ca0bac2c18401189e07041d0811b007225fc07c43a180ea0b7c2ac8bef05ce48c45e8868318620f4c0a783a10f8a060c447cb9f039e1ebc3cb93a718691f16525837314711a0e18a831306121a0c17382e5030a5a4caf843a1862a0c4c184868305ca145c28895f083830c2416f85830cf61b5c6278313080201d45f7831716e604bc08f83a11862070449c8761127d0e8617382e507a6457c4fa89f906e2145c4f041c1aea6032a03acbef0cf60c4c184831705ca01d42008c4f03822dcc36b812f023e27cc3b089ec85df05ccba641c1931e0c4c184807508020b7c2ac8bef05ca0bbc037807f081623444478c39186a0704233847f10061e5c9d380b7173d0bbe03a8c4f06260c2420082e513160b9433d83090dae1d844c9407585be0e8403a82ef16e631145f78313062e0b94456858d023e23545e881b1031a279a177c07516e60bbc06583a117de1f1445689ee93e300f4afc49ef988a19ec184868f062e0b9425b811f13e227bc25484c1187227cc02c84770db2180421848ad86120c5c09747c585ca45d43e2407585de22b403a898fae720b94469407580fe01d4afc48ad8742311417782df17de0c4c18b82e5091a263c62088d517a206c40c688ad00de2a024c7c2df0ab22fbc573814b02a2263c5e84ae7988a13745f7850710361e7c05b8b9f279230d24c7d54908ae02dcad78b9f12c70a6460648d58a265d323e2cc4517de0c4c18b82e517a206c40c68a8087430bbc16f858318822fbc33d83090d1e0c5c1728c350942125457388d500de2dcc097811f13dd01be037807522050bbe16f867b0d1e0b941778c41186a128424a898e85df0b9c2c19231188a2fbc189831705ca2f440d8818d12c50b7e5f7921d23660bbc2be8313061210043a483f906ce2e7c5f782e705ca266c4c883a113a21b8c34f870110ba1f1414c82de87431c641cc8c4102b6254a177cbef23662e7c90e82e705ca5d2c1d08c410aee266c4c883272e9e5d54177883eaeab199462382990b723032ba7cbef074231042bb921d05ca264417489cb042e3034ba1c041045d0e865f7921d2e8630c417382e50afa5d3c37e818507415d3e39089d0ae9715f44d35743a43a0b9c1729743132a0dbc4c5574397de48742be82e705ca266c1b48990a36748745f782e72e8630c48318c410aee4ed40b491b317a15d0e3d3921dae865d2c90e974eaea70c2418b82e505d6060401e9751825e03e290ec67b0d1e0604250921cae9f5d2c6208bef05d20bac5cf80cb009a30d4b648c39081600e4013574bae862fbc18a831306121a0c172974b173e032c61a840508be1c7c5e8814d218612340c295f0ae975d2cba1574d89da5522ba5c1872e931c84aa5574397de15f4618831306120fe417382e52e862b8c1b78af2ae870b9c172836b06f62b7ab9cc04d2e0b00e4881570396e6198c5c6570181d251a2b7dc26f0b7250dc1cd8228a61b117c986871b0c655a5e2da85bd24f1520e02c847708165a5c21690eb0baa520ab78c721286d5b8e2db92789cc7053473155c780b211dc20595c6ad8f095c0335683808258b602c8477081610fcae3d69728ee571aaf9d029086157a63ca93c8aae3016423b959304be09acab8435981a60d64af45571a5ba55c2aeac3e50dad51c69248522a797167c2ee51cb8ace40128d2c6b70d21402680185612011341e8dc8325055a02d22f1d3a500ca01ec2f18d01234a01ec32d8d06a34b01ec03285e31992469403d927f2df5469603d80650bc634eeb958cc88bc701942378d3b0bc6271c015865b1d7246949d58ed6a34b196c75c846f080e187414d84471d55178e69d80652396178c8d293cb053249fc73f53cb805611bc93f93ab2dd546966ca802f234a366cb7884e128c235da8d2c61d08de101c3c287e10cbe105cba28da28bc7019420c863d0bc6469273ec7950d42124ca2887848bc701ec73e804104de178a8d2c0651b2634ec0328d952396366c03d82971b1e16e4137962d08321fbc8d251cb9a76019423791cb28e2061439096e32a962fdc9e55471972e2e649e551cb80ca01ec20c863d239651c473e51cb9b2651c414b8d8ea34b5a0c8d24d3b80ca101c6cc8eb3005634ec8e58ecf2aaa1fbc14d87e3262a040cb0a96c702d63b2c2708e1aa39734ec0328d9924fe540a69dc06517fe472c7414065a74a0192687c1850a45019669d8d0f00ca01ecaea95f32c4e5b2432d8d64abab106403d8d3b0872343c032846f080e18f466a8d592e86350c6ae815b0082170c144861d14a60a6c081816b19da1384aaec785165134ee687806508de01ec69d91652aba33446888d4500624cc2aaec0651a1e34ec8b2807b2aba5b2414c8d16aabb01946878d3b00f6335c8b28ccb006a11bc9d5550d853634c28b2c41922c946c62d395d4a2cb01ec13780410c7a178e2dc822b0416178a69dc07b19aa3564ba18d4304de54348b281029a1f019403d91b11a1e34ecaae865b2e06558a69dcd0f23620194af9806500f65c0469d81850e420bf41d383ed0cb6197c6b94d3b8cb634eab80c3670cb6558ab79c7e32c29589e32d8d46abe701ecaaec65b19b5343e03d863d0832) (q (ReplayFast.packedGroup 6 0xb9c17289e692f327642f7897892ef17b42fc897693e327c461c439d87d60e720a1c16502852db617382e50e4205fc1d24963852a258a5afc47d206a44a40594ae78c46527a541c4952b85292e3478317149524f608f893c9497174497e93f4837b0a541498ba280df06f40378a4b05222e6c0de806f05d20b94020822f0b7219a45e14a8188824ee2525c29500dd27e622f81850e42139c29149f78b72468a0dec1bd13eb00dc05b945c93e70c2418b82e505d65d424f0c2e705d6050caa480a108ae440a0dec06f037a00f487889e10526060460849e1852201ba0dec03f05d201bc15c831506120b941178227037316e414341b5837206f40da8a48837327dc0dc89e093e32dfc1288c1693df00dc03a49ed830a5d224f3c717073d24fe263847e838309b4b9b406f80de070449f89ef172e27b44f349ef80f62db45fa802f01764e8c603846b2756418c60049ed853201045f549e780f62db45fa868d062a440c882840b08b22fe42f18c07239e17042ef8fa724561fbc3fa8beb131f1f8c0479232927f01bc03d81c116da2fd41758013008601645fc85e3180e0ac423e893f172e188c32985c11f4e1fbc3fa87970fc6023c8c6814b229124fe0378013230114de23f83a1a6665342183c787101211fa16ec4672e7907064c781c100de01ec17389e724620b745bd8c7717522f5c273814d231a1e543cb87ed10060c1c636805908160ba41758027008214da183c07b16f601942338049083a31fc23f84a30ab2160490c8c8285bb0b9c4f3923100f60b74183893f16c50c1e03d8307170e4d6c646430788be1014273830726b62f640a6918d10b2430c3cb85a7091a200c1d0847f08d6491464943a188be15642c0851b0e2a325a183c07b0742188ca4f829b16ed0b7617389e724620c4c18b82dd060e0ac47fa81b113d7139c2d4c45f250d0c1e20582e905d6016401380412b02102c17482eb00b2009c02083070b520a6460f45a988160ba41758059004e010423b85a885bf15f416f45a989ce11ac202845f08ba185c22384e585320a6c608430780f60a645b742dd88160ba41758059004e010417389e724620c541898309062e2efc0558b9b09ce01ec5b18b5f08160ba41758059004e00a423b840506120b7418b82e705ca117c943845d178e185c235812f0afa047c23f8803100a1f8c3d0878f288e105c272918900ce12642d48215008e011412a830713d5279e03d831506260c2418b82e713ce2eec5df8b631752498cb2480aa93cf01ec17389e716f631dc63a92630aee056c9b28bd70f3613843d990510a12141c37e848d18ea2dec184831705ce0b9409780fd107606241e6839e93cf01ec17389e7170e2e14931815b27922da4b03879a93cf539c1738caf24c62f7c0a6918d0f2a1e5c3f6880313ce4d3c65a49e7aaca188c65c91cf0b823e9c3328c8b2a1e32c24c7d3a500dd23569d1801328b907060378313062e149c0e081b111aa263c05d912710a6418c65a80651915263e46a8313062e149c0d8846900f60ba4175898f13da2d8c4f783a113ce102c02c8029004d27be0a684e3031a15ac234807b056211f47fa8b7f080e188c32a87250a6a207c3d287a1051b0a34aa749ed89c606342b58993177627b49148bae93db149c34483130d1e0c5c23b805910a63fd415882cd0e8e2f1c32f8bcb0e2a12dc88886330efa1814a08499380564b2c0a680072315263e03d8b69172600ac18a831306120c5c4c78b8b05623fd49ae8bd8931f2e4c17482eb00ca2f642058059004e010414c8bce91ab0c4c18b8527036211a403d93a5131e264c7fa82b113da102c17482eb00b2009c014807b13ce2354234936693cf15ac5c6800f16c5263e23484dd274a01ec4f6818d131e2d8c4f3881f1ca9279e3cb89e6931f106423491e926ce20043f6898e93db2e4c9b38b68932711a45bf9367175d0e8603d8b8d00ca2dfa0e0c06f074207048f488030f2e01ec4c989e7274a2d8a4f3d3c916f5264e03783a1038247a440087ed08d24d9c46a898f017605a49da498f975e01947d38bc7131717044bfc2b108fa3d2a49fd35b175d235623482e905d6102c02c8027005200f49d58ba887430b9c91842dfa1ba46320e0c06f03822eec05d816920da1134aa441c180f62e142b5846905ce0b94175802b08fe200c40587970f6a024c0a58159298a316c0c596a1079a073414c811b1682307203ac2e905d6102c906406f8382311403a8bef00de102c16f9103005201046068c35042e51e216fc05900df30e40e082df07422dcc2c6868f062e12f461c8c4517de0c4c173923117a206c40c684a91506259c458806e8743070462282df0ab22fbc17383a1188248c45e8818d09c648a21d0c05f03823114234807517de0b948f4936710062e7c89887a52ea630c40ae94e9247a0dcc246954f22ea2f420e0c07505be15645f781c118820e845b988d51872119c9b3933d173e200c40591310f6a5d4ca6d8c3117a2057427085070a1212341bf947d13e1235602c840b22062fbc0e08c41007a2e7ca738c3487430e8461c88ad8816014cb8243a1874207046208bef186a5b249bd8b9e911f02dc836483f89e646521d0c14b0382310416f855917de0c4c184803907421d2445695f9023620fc1e683f90302223a41fc0392bf22fbc03a82e7107e440c61a840b092a) (ReplayFast.packedGroup 6 0xd3e1a78db126c62f3c049434f869e3a2405c8b6e869f0d3c0c08f0316de2fd405d8ef297eb2e24793857716de0f3c05b8d1b10762e14a0d434fa2a60d3a5c4d1531a692dbe7888f2717ea36c40198b891e722e146108c25180e3cbc5b78c00980f2fd46d884e7244e06145c29153244e1c840e2968f0a413006718935126623a225fcc033080a13845fc4b6f89c22dba5fcc7850f2a258a5fad15326212fbe0a98bee979f2fd47444b899e4e2e246d89063179e3cba5c4c62322a6309c6119245270a1bf43578bf91e76489c390870d1e5e45048248b891c612fe638b922697eb05545f7d3511c612e262b88b8897d7161c8f14bdf89de13c422d84790e6a4e1431a864f0e224c2a5ebc40b086a21f25eac2951b612f3e5c2915301363c445e3c02927552ebe38b93849753164c4d84b87806e51725c2cb8517523c725c2cb85175e3cd25c2cbc7179e2e1c6d8846522a6188c9438bdf1fea0ac45c24bcf970e36c402c8f2708d63ce49d18b84970f3c9c02c840b179e3a242329153184e308c2358f390c464a1c5c3904909e213bc7978e310aee05445eb80bb016e3bcc5f5853927be1a445ea82931e052fae02c8bdf1fea0acc5f585452c2d2fae68d840b1d12154432784230bae083408f8a5101ba27f25efc0a50a9219525ebc40b22a6188c8248e31250e13bc27895cb00b2309c61188530a76151c1b293df13361a441a68f0317ab1c749c24bcf9e4e119c2348bcf1e3a3cd4a188db0979f454c233846908d63c7479a8f390816188c5c390491e5e38c40aa91631e212f1e79c846b1e4d2ebe2348f269753119c7934b9f8b2e1b843fc4b9382aa46325c7c46b27992e26ad2881b0f3e258c0158d1b00f62e1614a8ef282df05bc94d4b7f88be4ce25bbc04d2a59168612185a10bbd2dbe0aa84052752430c73e885896db17e49784079821a108c09792d10bbe01cc03c8243004d2d8e3bc86d6969f53d432a4a3981a65784340868320ba00ec8df8a3901e6048c19295ef041208b401386b5228128e6069905d254a0b8c250848328391a063398680946b05545ea4a33969e28e4519836b146928e61bd836f14712aae5558b6316261d5c5aa4b638eaa1d9458d4aab8ec21d7c3a78b1682170104a5d41098212042c05745a58c4a1692553c7c123b61662551c0b1078e02ba525c45f0e2a4e124ecc4772b29258e0aa809289cb119c9b343718d561b5a0dcc05908ee10b20b2c37100de05949548ba8812b0c541848bd1037202520b2c37100de0b9c172829505360a6461a8c53182607045b683eb13ce2dec63a839f13b2052c0b2802b0dfa320c04996dd17ad0e7633d868f05ca0bac250810086e30dc42728963073a0ba41728a4b05325d0c6084a4b86e20a6c1ce496380de05dc4f344e586e21394b83839c89cb01bc1b889e712c60fdc52585b906e213941ce4a4b873a1a3433d85bf03820a6c5bb8c630cca3c1a4b1c06f06e2279c2d3839d05ce0b944b1842910b22d3c631865b0226319a4b1c06f06e203041b8868d0cf616fc2f285a7073a0b6c303860905ce0b9442c89b7131a268c5a782990ec2428a1cec06f05ce0b94551839d12c6292cad58b9a9547258c5258b9b00de05dcad54a9588f24512525c06f13e305d4929496380de0b94a6184291786258c32d8bc692c7044c037442984de16e4114437197260dc4214866b0cc619a44b189f1152a16e40178095178e2f2c311925f17764eac232846714962eba04ac2e905ca025254ac31506120a1c5e88bc293e30c541898309062e5c0c5c4944d16c5258e14a8429972610a204ad069253e0254117442986e20ba417284290b725d0a214c2e706e201bc18a830905ca0a1c6238bd10cca2e7c627829b18621c5c1f7839e86e31a3433d8315061209fc5b789f106e210a44b185bf087e1b649d78c4692c7312c5e7806f12c650c45cf4429805e01bc235865f2756313c620845f0e2a16242148c450d1305e49934429805e4eac620806f0ac611fc7c3968a86e32dbc4f8802f06120c5413f806f0cd6198c1b8843f0852330c3448cbb08d2158c9d5847f196a200c0bc87e3251e4d1a344d43112c62f1a214c06f0d120c4c31184750ba2193c5ef874312c650c45e543718cd2198c335806f0d1e0c5c1b88291185a30a4311842908ea174497e84b686e31a3433d830905ce0b942df86d91846094454a8a9712e62a9c55585ad06521aec42487c3297e0da41b88a9f03d228624f8c309062a09fc346867b0d1e0c5c21b84b913e216fc36c93af188e308c647825108ce58cc5518aab098a11fa4f8c309062a09fc037896313e22e7c61c8b7f170a3eda5c3c623270127c64b18309062a09fc03789f116fe411c7db8b9b170b046c5f74b7f805e1e343c587e30fda105c8e08fa693e30c2418a827f13e22ebc05c897296df2dccb81866b0cd22e3c5f58b7f08ce2dbc01a806f0d1e0c5c21b84b927562e1422f81790e2a162487193e1170d2fbe17282eb007a59d25f5c309062e0c4c18a8b8917bf188c23a8a4a97b30ba4172804104592f4617482e5007e089a0bdc17b27692f3e23a868f062e4fd25dfc2e905d6102ca474b9380722e4a5d1c1672e992e5e311845f27012e4e037867b0d1e0b94175812701f257e40bc84a0971b0ba417285b925ed2e2e140808493cf0b9c172839c82870b9c175814293b3))))) (q (q (q (ReplayFast.packedGroup 6 0x11c420292910f21003e2b58033001d3c766e888028a6f14dc4018f6f1e3a371c3c88f2fa5523a7a29bcf1d1b8e11b49548e9f1e5e02dc7b78d2f0ad614da797cf1d1b8e4aa474f87a5276a06040b483512c6e3912793d23722993c7678e8f6e959700cc8f488030f2e1f8c9d484151596391278ecc4f18a23c9c6338d2f1e3a54f469a8f830cb63e04304827d04d243b492791209e4f158c254846d0a4e3a7c2c891d108fe391440188010f2e1fb420e800126c6024c7bb81592e2e0d4278ecc4f18a25a3414c8ef6981b01246064f11856a40d2783c38107160e145724f038dc61c04780d24321a50cde19b94b29de70b9419b832495b70e1c1bb8ada9dbf1a6485a92f09d530f5c85592f095c30dac1c1837b15c13a26186831f025d39f632d8f489ccb01649c796730195395601690449c9f094412c834e96df117c5b7406583660192131c263210138c62bb8ede93b3564c4ec4dd1880e4c52422cbbf108916962da85a48f77034c3dd4b8d80762e326d8c463175d34e627792d4840f187c103404f809e577a69ac0bd2af5346e355958a998711ecad04cbb866252e2088c11125a12ff60378bfc99735d349f64cb588ea4fd2658c185291921368bf884c995f05dc88d4c938ae61254270916d277258144094c8f81a61eec51c449188da1242646d0a1274d322e0168e6498eb064c060885298db00ac9a0918c98cf11b40248bef8ac62fba631c56509c64fca630c44d0a9d317e8dd91e524951ffe02987fe98b74d447234c21809a4a8405e90fe839b073403d8f4518420a546e84c47816e41a2612ca4b06a130864fa81cc982300dc05b809a839b07347c54819805a51020e6c10310323e5c0e68c211ba202e4754935b1a7120660e68c211ba202ec7a28103182230846e88c25007a2062612c40b08ee30846e88463184a11740e680bb1e8a040c6308c5f09d219ac1a8925f187316c4b714c259842374408181cd01763d1431186631f65206669c8c211ba23e2c017810308c63ea440c92872cda3eca40cc103039a30846e880b91d523ea42bb8d391f1600bc231845b09b618dc3e690f10dfa169c0a5841710321422610cd39005607346108c251f524d8c75480c1187130960e68d391842463422f8c25248a3ecc14a8f4501823aa42f1814d1f2e58747274c25984a200c3f18d390056169c20b8f8a984b117c6238c5b1f66188c31b847d0c46117c6308c5f0d5e1c2c8a0845d09d25a5c6124c5b820611ac32f847f06a2156438a97131f15311e22f8103248a3ecc32f960906a130860818d3900561e643cb87e51006311c7d4845f1f16105420b848d0b4e3084625c46b0cbe11fcb9d8350988f1e643f28d391f3e3e2a2d2c20b0bae1692622c5a70f2e200c3cd9051188315dc0ad954c984f1c54acb8b6e97f305d494f41cd9a7207345fc8fb308be118c7d48dd1184e30e614a8f44984f040c9d180591f2e044c2728ea8982f4e8c02a82b12b5a5b025fcc10308d6113422f84631f5237447c593671d5249b4727861d17f107360e68c171e8a040c7d88c2718534e8c02c928a984f196c7d941cd9a72305c7a28f8b039a3ecc922897f056217fc16a4c2585323c020e6c10308d6309475485e30afa047c7cb847f10a62014405818b0f1e1ed40e6930f00cd3096081846b005e4eac7d4957d26ae3c0414c8dd098474e8c8dd9370984349147d94c1fa08e1e343c5878f0fc61fb44028415183b4eb425f847e982f305c7d881030cc63ecc3118c1d1ba241a41488f00983b18d42dc829f1e01305e3348102982319a47d84c0d88ce4d62603c64f0f922b22600c3d506a12fd625b842a81af016c06b842b022a41fa5ead351032649b4a6284f7279a119c2358f971f663fd415a835e979f1c942984b89803a005c0444b8595460ada58cc6810d0657ba372c7610dc91fe63a787570e9a2c62372c75d16b91a3e18b868f096d192e01c91f48a3b1e643f291ea869f0d3c79344a589da05b428e44998c96091c9e544918952156c8f593c728650d3e1a78f1086b313dc1ac434f89223cbc1a78f35170a4eac9e684950066200c6d891311712483a248c34f1e6a158c5c28c21184a2f3c71884e31e22101423f880310021f8c3d087ed103a12447d18f1d00b211dc5ea85350a661b9425184a5282210fc24c803322ae36c224cc415082e12642cb87f897ab0d3c79a818b031a02bc74480c1017236c401990a90e425c7a248cf11080a0d3c79a8bcf1c62138c5c2856308fe200c3d087e3184230940218001082a105c24c849128a23ce423e8bf50316063405a80af1d120ac405c8bd51de52fd66108f11069e3cd42b18b8508fe200c3f18001082a124420b8405179e38c427187a1184a12642cb8801103a14d437287f897df599423f4bcf869e3cd42b18b85179e346c788802f08fe200c3f1928f2e1d2f3e5e78f3b00f63bcc3318a4b1e712f3e335807b1de52dbe38a929c90d71c54acb85208e3f0304158886a8d1313ccb6c45418182178a1a7cf27069e1e5c4018b8508fe0d3c3cb8803170a454c2b794450afa3cbc79d8e890e2a1a221a7c34f1e222dbc019802f1b6202dc68d434f869e3cbc2a0936d1b6115061a78f2f09ce454c6138c230126052c5e78e8902b205347818e3125661c84b6c83590e3e4504ade8541093a4b125e7c14b22a62fbc87187211e05) (ReplayFast.packedGroup 6 0x5745d24a6594ca31740ac8c0294cb056c0af8bf294c707640f2851d8772147483a90768a3b114c22b851c94270ee41af4a0f941e284c531852f14d5284e296852b14c9283e5088a0f0a52284a73ec057055202b271ac0df01de03cc618949910fe526c25f88809b6f34844a984fd129d34864ad89c109fe2742625d2cd2a4d30ce19c82e5064a08f411c8c3181de4842394c23d0e512f5637183b5271a4ba443349eba56a47f47d1417d9e7a30cc0e68c311a4200bc0be8f432a6a040a0becbd51c6a30c4690802f186607344f58e8f020605f42348f38986730c479e89eb1d1e2f540be942f1e7d30c661889eb1a6a3a3a618c103189609d47a389eb1d1e30cc618968d1cf9312e6258db705323b9a625c9eb23fe3a3a325c1270c9527ae79e8c4b1e862f544f58e35a0c636da4f5cc4b1e8606cc5ea810313d615f422f847f100607143cb8f350e2a504c28b8591105e38d2625cc4b020518ae315845c98973cf42bb8bd5189634840178ef71b6e4ed40a58a8098973cf42bb8c4b1b6e00cc7974c4b9e7a15dc5ea803708c641a404c8ee7029600d45404bd597aa3d140818f3d0066312c7a18bd5017a3a3c7a4c5771e5f056c5404bd59e5e032c0818d211b6e00ac6258f431e7a458c7cf93ab029605543f284691c6a20145ea4f2f9e7a05f479f8d211e92312c7a180b91e5e3a3a7a4cf3d1a42312c7a1802f1f3e12543f28805020610dc9e6856f08ca11ac7a480b900b258ec74784a32c7d3d1605b8db69897312c9b68db69897312c690802b0122040c0658f3d02fa27ac79ccf391e7d312e62581028a3b113428e4f39986630c422f8f39039a3d141a885690cbe11fc7a488030fc63d2e98b84169e8b162438a968b091a4eca79cc45f02f211dc20584e721f24acc22e84ad252927ae235846708d23d2479f89eb0399312e05e8e8f186630c479e8f391c6a0534625885908a2103c22c95429e7354dc2768f3d08be3a3c0e68791100605b491887bb1e72213279dc7150b213ce62c8871503893cd63cb90f5282613b471a4f2f805e047c2b984951e4f203425194109def3bdc79f94e71e86040c205847708be312c0a694891c69312e9d38859218e1e5c2d3848d1006312c3c881cd172e3d2277bc05f02f93a7eaab885882fb3a7c08184671a423bdc7938db702fa3cbc23f94450ac60d440e684e716dd3cbe690963302053c9e08196330206119c23f85591dee00bc6198c311e4e1e343c587e30fda453420b93ad091a169c251968b08be1c6c9be4f278206119c23f802f0092018426384cd1e4e4eb277bc10308ce00bc9d58f429d3f3484747935b0205392e3e4938296db1b4c82b86a70c6125469b2815b22c124d623e804d2376021c0448aa30212524a070c95901c2218c4aa47298472009a070c95901c2250c65d8b6d0bf2256c4a386bb0d661a5c74f40e192b221bc394894725e217942f6894d12ae08fc849859b084610944a8940909921ad449a80e10b7d1ca635b82210e52392c35d86930d2e256c74fc94f01e624d426884c912a62544288958a9c9717b44ab859b0b7d218e34a85f30d751ca62f286bb0d2a2554304894c876f191c3a783b70d76218c394473f8de21cfa540c49515024eaa722c40513c5371e23e904c9a5f162465cc7150a3d324e2279372904311b4410443b881610ea628c34d1cb92fa62ce820c95db2bb41b48b14951f1a2c34284f894ff29fc3238a8e8b470094106868b0d0a168c5f44c4f8d1619dc2504ac38bde2b0a560c5f90bda17cc5604acb8c7a40ba434c83710d1260610a834e8def0604725451da0ee0d7c06984f725b1080ea268e8c8357080c7b7416f89e64dac8fc81ab02de1bda101cf5915963d9428e82031efa536c72289811eee13849548e9f02a24bfca7c4acb8a3a080c7be94db1c8a26047bb84e125523a7c0a88c93263634ba4c0d36d0a3b371c4c0851d1eed260622f8981189e3d924c0c2031efa2b2c89b8e9f1ede371c7ac82031efa54dc72289812825313e7b78dc704063df456591371d3e139c7ac95371c8a4a1ca098f830afa1e5c23593429597127c24e82031efa139c6278c51252a2b2c23d845c9597127c6288c4f093a4a548a0870b0c6d14767ac851d1b8e2b2c9d38f589597080c7be815b1d3e05549a88e448a6f05448b442039eb22b2c6e38f6f0a6e3d941018f77192658bc6974c93a5523a7c23b80b7224a4ed40c5814b02d23d646498e449597080c7bb8acb1d3e3bdc3cd90512ad612547ac4acb997234bc01c8f6f04063ddc0938acb1eb13bde9e48f5899733d640158f6f040654d47bb4b2d8f3e258a101cf590406371c7b793f9100607143909510888f1f24a2742039e5e3dbc7ac84690ad6111c722879110022074add84a3100a1e3c40187e30f2e14dc7b282031f0611d4a098dc7007a060c5968f812732174469794e108612cb63c888030f2e1f8ca0985991b8e4a7c77b44478a6e3d941018f83060f13b42d442038a6e3d942388f351c8a080c2238d2e84073ce479a8e450a6e3d940d985272462423c7b7856b08e2164459983070816034c0298039004e080c918834b02da18f4628861d051e1924596847719713ce679a8e451ede11c429b8f65088e34bc2198f38888f3d6420284ed1ede102c23b845f08ba522430b84469e6b3cd47ac4f398cb63e0279ac4e31ede)) (q (ReplayFast.packedGroup 6 0x3ac59c80a9002e025c4a2807f1451025e00b80eb1672147414580ef012e01fc51d4b3986720b94055831d220e04ba534ca3f06ee29a259ac5610aba3a524a0c953128214b44ae401781560ef428e814b298a005a4b2cb391669005e4b2828503e60ffc3bb814b01e62d8c5f08459089e027c009801718612f86079828512ca07cc1ff877717c22d8a5f1c4630c612f86231863696c7052c8cf8f8b29e525960a580ab077a0a1428e80f312ca0ffca628b631972467a598c56322012c8659084ff0a062cc2590cb1f0a022c825d2c30301be03bc1728c312d12115c22c949b1d1d2d8e5b18965130a0a140a583ff253e52843bd4b6382960ce494f94b294c7052c5318d2094cb054c6df49dd99de335c0a98d36939305f40af81571af5259628e8985015202ac1de81ef07c6272493e80f32a5e25924b7c4cb13b925ae224844d0aa525960a594c512ca4ed45324965914640a433c86870e4625944cd89bd12d22744099850306f239324b2c9650a5a277c26589c292cb25944b3c4cb12d5228e7c088a312de14a44b34a659cea07324e4c14b01e6475c05948a38a5614b44e440ab86720a141fc96810a3a07640f294c503e607bc1fd898501e6228c65c80aa9147598c36086c7114502a64c282850a3a03cc19c83bb18060fe4b4081f303de07640f286c70d82598ca628a65056e02a45b188a301574ed40554b639926193a532c339050a0eec1fc81d903de294e96482b691530ce41828c310cee0832453c1d9077a06c2452c3bb048a5a02451c8a9141e3bdc1a68be2850b0ce445282848caf017423a9638850b312c5f98339050a0c1433986572d020f7c03d940a8caf195c73e433796b22612142c28501d6229c93e8a5311460cda529cc4b17e603ac14280f3129d228e14280eb1146312c2658a5311460a14075903112a5294e03f8952915328f452184cb147d228e453927d067203cc14280eb0606228c62581f3157e3b9c03f8083186203bc07982092db61b1ca0448a7867222961fb8f3e9147228ca4d88a5098212fc4548b63114d0cde625833703de256219bc339025e01fc4ac428594a60a1419b814b1896147419c82e501be5314918814703b2114c22b84f309ea299403d91b920522d6402b84310871294e0a580bb14690a1619b814b050a2e9451a81ef26da294a5d2c33718960a1475583df03de03bc06f812708762e946328be502a62f125d2c3392d0230ccb4c82d4966f36246e981571bfd28d6077809687c3082411540ab81560f8451a8c5c87c3057c0a98be0866f0cdc19c83e10b72549a055c321063a2ef4055815717490cde0a5851d01e60ce417282cf04de0cdc13d8305157e03bc339851f012e2cdc81343e185ca4d347d9860f2942471493e820907c13ece6258c0317e60b527d8c5e319fd3ea66d085e31b2d39de0a9815f1ced3e5e1a68af89f17113cb844f87947a0ddc530438b87160dd44cf4f83a2de040a625cc4b0d6e1acc3194f4382063ffc0ab8e6e98970ce41828f4303de0fdc93e8f8301d6486c0f9812703b20f7c06f80ef050a147407982e518965a2c8a5870b09d21f34a2c8bc505363192625c3051f06531490d8f870412566c12f822b1896091416a4f87930a5a048458cc119662f945e2872302aa3d927c1c26f0c26300c16a4f8193a6271429789689d573aaca858d889d573aac72881591c3d3aae0a9814d1d553df672e8f8d02a637827bbc6c10d861dea7b7c5b90c293d967b2875b0e9a29aa7b2ca750ebe29a27acd1550ca913f65268a5709fa2942529ca531d5639440a88faa94a7294c70f81571dad3d1e6cf829b1d553d0e19c8f3f80f604ba529c15d029e39da142c5e506760a124eaca19114217bc5ac8a5292ef295c1bb8a3a850b25dc4ea83391e7e4ebc55482850b6a03bc18180df059a179407982e51e863d148f385dc9e8b17643118475130a19527a1c6c50b6a0b340f782892126188c18c940f152a40c425d93fb09161a44382872f169d3cfe0f7941e9e733ce42fc85ed14413ce651185ef14e13cd631b959725d53bde2a88a0f03993b9e0398abe9d1f122c37d8690930b1b0c1df968092ef25dc4ea82d492f3037cb448c310816177a4bbc97913aa300c4bb497993aa261460189791581300e1dd86c5048e5a024bcc98513aa179419c82e512f21b141559058930b14744c2899c966f0ef41ef94c5233d26161458984957f07cc09749d5850a09b494b828504420b3c55f833905ca0f7c81c89d4957f0a1419c82e5157e09b459b83df20722ce42f2843e966f2afc59b82849673179c2f98b38966f09b494b4abf957e2cdc5f9c07f20612b0e2d385f315852cde1428041050a169c1158209166e2fcca07831d2db52fce2d382e507c21b145604abf8b4e4eba3a5c74b157d2cde2d393af0bca1096093843e850b0ce418286772942549c2f28bf3084a0ce418286772942549c2f282cf050a300c0418e8f166b2cdc2f68b349d1f179c4da4c0386720a1403885df0816300a212cac10bbe102c9d7842518074b846184bf381de0ce4a9394a101be52d4562872916b22b02537ca6f06ee29025acc24317e52b1622c844b0c612b0e46085f512512b065608ac515862d625f9c2491861298e28185011379192634d86490b9514761dc8a6301d6147419c83f900f641aa1dbc331076d29965328b99177a) (q (ReplayFast.packedGroup 6 0x5821d4c6c52d0209241d447bd858617e41988941109e1ef441b88a7159a300c583823504ba017c55f48a78bf20b0c323866c8d7b0a2c56c4305802e0e5c1b383b50dce0c149ca86bd083e04c429388a714fe300c3218a8c92831a5c4a049458dce1f3c4328305272a1af44a28a8892a7020c55f49458262149c45348df802e03cc1ca839711533e2ca4f4649a9361922450c8a10ef249f2450c01705fa03cc12c8b63072a0e5c28f927d07da1bdc210c42102c3058414a886185323bba3d4cec11cc637a2122c2451bb91c0e1df87428d3b0eec45293a08c93112c79a45dd9e520a646fc451d877e1dbc20044fd8c462d3a21dc47b012d0afe01d82be88432c8427e43b783de28b21d9c3bd077602b21d4c0170602037c077838d072e0b94362968104860ddca3d86fb22822d621bbc457004d0d4e0f99296857f09841f042bb85fa0834618428580d602d211ed097047a36240ad8e1e847b08f484b4259802e0e5c3194245a3363ad211ec15102aa367a11ccccd1b86095c6d241d994c636da0b0cdbf052236b204bc057015d01e622a896b268a154a00bc2850672005c18c83f903e607bc03c8239047a38d203cc339050a005c18c83f903ca07640f781f307f6147407982e500f2025ca59876b041203bc06f94c502c205f4122825911460afca4d805d004d096671f815702a63dc48318dc0848b05f4a62896b20da44dc4e48a6504b1058618c83f9024e07640f294c504120fec3ba876b03de07cc1908161048a009c95c82490ca20afc15d896b20da44dc21b8f6f15523d0c59b86632b210aee15d837503990afe29384bb1145091643a82bf10e5058618c8321048a52649d0887f0157132c444409780f20ce4142801706320fe40f281d903de07cc28e80f30a3e025ca5090ad298a02ac0b0837714c60d4a1bbc209064209145d2435385760de4726813312c20afc4af42bb92e20afc4be416186720a1400b831907f208240f281f301e6147c0f783210a3a05f41bc8ba5114a09243288a63134225f43238f7481570ce4142801706320fe428e81d903ca07cc079851f00f207bc4cf80ab1a420582055c339050a005c18c83f9012e528410481ef015625ea0b0c259026625b2055c0df01de0ce4142801706320fe40f783211116009c15f88a5130d025e04b80ab06720a1400b831907f207bc28e899d06720a1400b831907f207bc0f9851d0996266a055c09706720a1400b831907f207cc03c83fb0e9207640f782bb0a061a741bc80ab10c21ea40b0430587660d4a0b0c1b302c204cc4b3896885770ce4142801706320fe40f781f313a2025c1428339002e0c641fc81ef12dd0966a628e3c812f0ce4142801706320fe40f780f313820ce4142801706320fe40f281f301e6147c0f789bd00f20ce4142801706320fe40f281d90a3a03cc2808097150e2bfc0998379298a393204bc0790a020ce4142801706320fec3a483f903b214740798693012e0aec2f8830506f205f412c81271a6d0c1607988df16b22bf215dc1ef0e92140434994bd109220a44cc80ab86f21c0a04bca7b15320ecc09983790dc63c04381407980f20a1400b833906320fe40f781e503e603cc533895280f301e419c8285002e0c641fd83f903ca07bc11983210a3a03cca5090ad0eea083c1048097174a229415d8b6312b625144ae89550c92255a04bc209064209245d2407986720a1400b831907f2079409385e50676275479c843b16b1005e04b85e50676025c07580df002e0a140558078857728644bb8a29057605f2055c5e506720a04838807700e2020c10d80a99142009a03cc09701d6005c054833900f20ea4a934079802e03ac04b8f3906ee17944c2828506724ebc03c8305076e19dc77385df081622a203cc01701d6025c9d78f3906ee025c2f280df01560c740548985050a14740798339076e07cc773830301de0ce41728ba52d1200942d0840300f210847ac43b78ef610941ff4377850a005c0758097067252cc05483a906ee03bc2f2821b20e201c4041897912c90dde05480ab002e03ac04b833929660a145f083a9275e0ddc1de898517e60edc4ac43a98bca088479c90930b363d142ee4377867252cc04b80eb002e02a428e80f314d229bc34b8a5d0bf2088450d409786720ddc35980970eea1b5a04bc28506ee2f8404b80eb002e02ac1de83a9063a02a44c2851d05ca2ce46198749220e2f945158ff5148128ae19c812f01e601fc035807d14562ddc5af8ff5016a469c8eb910120092f960798be4815b01340564c4b8c8e4e7a515ca3f145629aa619c28506ee2f8459c80eb002e03cc1ff81ef17cb254c265894e97c307cc3bb83fe9673005c075851d015229be521828b145d29a634a86a114bd299e59c894e9483149c25d8a0e90d321a43364377ae3a0dda516c07d025d0dde04b80eb002e02a4142851d06ee05f419c8a6714820a2c5164a67aa4e16e414a8dd286ef03ac00b80ab0a3a03cc5378f8714ce07cc1f18a6924fa132c1bb4a678672549c10f8a6696c7181419d4a6781e6147400b80eb01560c744c28339025e2e94039897686ef290c1bb8a7494b71a5c34e8a7494571b9c5358a2b14b6299c50e86970c8e5a144a0c5f929790ede4a2895d1282250c4aa85f3076d025e00b828501e6025c1ff81f303de07944a7927d280d2ce62658958812f) (ReplayFast.packedGroup 6 0x3a6241bc7710b7620be14a8e908ee31f4c2358469005615bc76e877115023aea3b8c14b02aa01a471045bb905e188c3e9846708d2119427d82b12a1e195476195650e721dc4a1b826f24fe16ec391482f8c461f4c2328b4300be15bc27d806f0ee210fc15887290caa2b3c1458af914061bd41e28365105e0b4c1f694610e8520be158825f04d65c9c8dc805520691dc602f87d308ca11a423584670ee20a647438e8b1d02188c158865500b23fd42a5963a8fa700ac9d587d3053239fa3e9c02b275615bc23f88030f2e46340af8ea100564eac2b7847f10061e5c8c68b931c2e052c402880f0f1e017c17182fd10b654fc08d848d09aa019c251824d045216e475887d1887e50423dec70d0d211dc602f877100561ef414f87cf9d3254d474847bd853e3a448b1814b02aa1ee60348e128ee302440658e7f005613ec8b193ab02965514234882f1d0d1ca6311858d152a164a373c0b100aa0b54ad697268d7b250c163894a8a2b14547da469d8ece4e0a347c3410da919fe1e395e285e31a7c1bf82f08cdb1aac6354395872a544a328c76b072e0fea08bc11727c5192639f90af0c6d18fe05d90668c27061c9da459d81f603fc17e8188888712a422284430ac6167441196868b3b12a422187f30c7d15962b293f28a3f1bf491d450387ba13f60b28c708843144425043dd82ca0ea41ee93a517690f760b283a90536040c1ee916313da326a1eec14b13ce552c5fe872102b6326a1dbc26f04510ed603d83a982ca30f21c6d3c902b61e6442c90c70f1e169c246964686731fe43728b1c866f1bdc0be43058dee040a142c05908ee54c2132c165190d097623d8585033e44b212cc2b72a5d07661948ede825f1a3c21840df8aea15e4759406b80d640c40358339025e005e00b8395146a005c1f588df04ba0e541cb80f305fa037a035c127002e0bf4035407785863dca039ca550bf22862038ce99166a3a5a035c071002e01ac1f6825d072a0e5c07993e901de01dc039842081df1164182407780ee03cc12e801700d64fa403883ed072a0e5c06fc1d902c101de12c833901be03bc013859d00d61adc1db807f0b7e09744508017072e1dec19b861280e31bdc00b406b802e0bf400b838d072a0ce412c80df05ca0e5c35b88a104ba01c407980ef00f6147c200831d06320ef41df83bb0c92531403b86f704ca01cc035805321262aa411e8f6503b24062132c319076901de18c831d00ee01cc1d44077a9ea13f48d38285290101c612c86b7002e0e5c19c82e5044201dc038826501e6037c1ee863717d251ea1eec26500e201dc2258027076a1674200827b0b7d0ed618e864907532fa4013426586320994200435389e6481212ec017072e0e540f980f3115209742c94305889618da15dc3bb059a100212ec1f301e6228400b874907da1dc4453866d04ba0aec1828503071a0e5c1b383a90ca2565c9028bd2860b0aec453866d04ba140c3b8801707ba0fb43a481f301e622841c683672d0208cc1a9805f075219441828a9915fe32ec19885f921490c161da869316960c149ca8b450fa2300c43390e715a50ed637187011e0621741da884b169632ec55a465182a2055437b8d9087530b0c15e8ab1156a2a64548869318062f543218aae857707cc19c812f0672005c1ee82e52072229c336825d0a0603cc03e89bf002e0e5403e825901be03bc19c895307ba0b94453866d04ba1dc43a481f301e61adc1c6839706ce0aecb4086490e510aee93485030576270c57b8305876a190c9ca87d327190aee0a881551731097600b83dd07da03cc12c839706720c14489825d1566088407780df0e525a0413f867f00e20aea12ec01706ce0e5c0f980f30e9219b4182838d16021dc45a689450f7222845a483dd06720b0c19885f9025e017c12e8233046a5a043628b46860b1dc400b874911420e341cb8339060a2c2458583a90f7a2a721d4c017072e0e34182833912a62bea182c771002e0f744508397060a2d741d496810d8e13045a843a98642005c1cb8933067203bc06f869d0d790c1633688a70ee2005c1ee83ed0e9207cc1b383b50dce0c1442387cf083e219c3e8939502a205541d488370ca25a0241bc6f717311946190801701be03bc3b881f301e6096435b839706720b9432486f70d3a19446d043a98ee2005c1ee83a88f9f228400b83970c8e190c3e7894115ae300c5ad47cf84b2005c1cb83390f9e2b545638221047609fc03e89da8f9f0b94601903915250c163e78865060919b63368339002e0d9c1cb838d072a228407987490ee2257c41b8a7910ae211c4ae8a2512a6295a42bc6e7076a2194145841f1462190c6018a72906f1b8c3808a5b0d26297a336c339002e0d9c1cb838d072a228407987490ee2257c42e885f109620dc42b824d12ba32ec1458a2f18063ce4336495d802e1d2407988a1072a0e5c53a894114c119b61618cbb14e229dc321866c90af215c43282e50672005c1b38397071a0e5445080f30e920f743b8895f12ba289453c9039076a1b9c20f864314e5257642b88650672005c1b38397071a0e5445080f30e921dc44af8961144e25741da938d1806190c51049618672005c1ca81f312a604bc03e894c92bf29145238a3d14861b7c52d870110ba212c65d8a1712a628ea4aec28b1429229e00b83ed072a03bc17e88df21e2)))) (q (q (ReplayFast.packedGroup 6 0x213e21b887c8b5f2f5c43e8459089616bc42788890c0a435c318484f90fa2f5c2d7808310e604942f2829f05420b04851887b002e21da2d7c87d0bca006400f808510da18243058603110a222444385950d2a0ccc35d884f105a0a7c2d74a798cd2198c8114a77a01a19748074a7591fe12fc2668a7391fa526c4494a71811e216a488c90d122229be206840b09a2131444a940d121529a624a8770815702aca4c462b88f613c43154a67861e433a522c0532ddd1f163e2836906fe2912532c7e5100a5c62531c72f0df5298606d92b69043159c410484181fa59dc07c40cd80820bf40bb80cc8fbf16e46f08df7178a2f0c2da85bd0b4e21046ff91b714c2336c01784170fca20143ef8dc314c6299c6cf935b08fe37b42358a6494cf05e40898b6f1c16197c7064a6388be15ec2be8e0d1b3e05e461347df94ce198c2bd85630afa382c7068e050fbe367a530c5b9178a16d42de8bc30b4e21046ff91b71bee01ec6e18a6114c6367c2be8a6694c316e46f0807b178a16d42de8bc30b4e21046ff91b7100620043f187ed082e104c0008a690b72370c5308df694d3013422f8df70b52371c6f6843508ce443420e86d909822412533d7190cc637b4532c5a91c1521066f08df709f612542b784130fce1f9482888051082336c03d8dc314c6367c8f4933d1c0a1104283814b00d208f2531cbc517865a34530c6631c1521066f08df7092a104c3f390510fca20144208e0d0ade13ec02f802f087e29846cf89bd128a2a047029351166d2986017856f092a53e408f8f271bd9210624a865f1c1621046cf866b0226370a420c56f09f606cc8f494451c0a110442085071ba6518411e4a5f8cd6383252ec15d2275251601794fe85d7251440140db85d6036ca2c49c389ba270a52dc6650355296651090930c9d291e36286c11551290e7d2841694831dd43474a3d8ade2c7a51ac4ef28b128c62789458945b25cc2fc89b6935b5c2c4d64a2b86a20a840d545e18632177c3e4459f8bbe17842cf873d08f219524c3c343130d218e1968863215628aa500c3bb059a21ae0f7913c8fb345f401095e08cff0cfc1dd867f064a04342ab476387760b242004699859221aa1ecc1791ecd0eb63ae82c707ad0df6903853483872cf40e18aeb166628b459984cb01e62c8a0e1cb3d1666070c2658b2283872cf45888b3309a228041be8699065a0bcc3e187d9075a070c0768a58875b2c441be8763065a4e2c1ec8a85075a2b4405289ba86fb0df452c84d1099628040768b22945f551c1184a2d89a228020f2c1e52279085e2f98217214528ae1d683d68a43139c2904a29a57210c2513d2c70169289636282470649288632782470ca9286e2d085df081e009a50ac6230c9d279e38286309227157426e8469056211f44898535031602d402182f7266647a2489c8231225276e311845f08fa2d0c8a091b71b8d27564b78dc686030c0467649c38abe26fe24a943e937b1c5c17e945e930f08ec33f48a98e4222a2180c3010b7642ec0ac898719cd22a6a4f87cf1151261e4c38cf10e42117c9c289c09333198c67249878e420a64a1b8ce28b6f13ac2914301930e33bc0af8ce702962664180868713aa0fac06083a329ea56b41b243018296261c677815f19ce26644de8b6b16d20c042d885b70d2226fc67283eb01820e8cabf94f505b60d5c133924a937f261c677815f19ce26f42dc829f19c50c064e189db060216f4acc89bf19c5276e2df959d13ab0a5467249c38b6a0a6467149c18cb633ca4dfc29f19c926f64cc86329343067c0fd499f891a267617e96a50215266638b8cf513321c5c0898cf30cbe33d24c3c14b130e117c4ce8c2719e926763328cf0930f2dac5b4814b12f633d44c389998cd633924c3c14b16d22dac4bd8cf524e2197c679497b92f62dba4bec3ef17d525ee9f2934692f3197c0d54977833231a24b8d1b725d918b6316862f08b925be2748453187125a622c844b12d125b622584590c6906060c0929a92d3257c31b49678d6212824b0c7050e2245024afc70d0e3a45020bdc0b902f5257618c830b050d151e2a3943892a71f9c3f29051100a53742824945a2621e849bc8508928700b49af4941805e012403185ef1f4d24ce2ae84dd2831244e40391e891bf014c219808a914f10fca2948a1a4da064c0b180c108a647ba2a2c4850a8a13e2435c33d047609fa42bc0d510ad219e256843090bf564c5fd48578082061417e849d02011f3e22d92b3231d1a6e34d8b9e8b7716ec709829505261f3c6bb442d954606c202ec05d0bb210b2299c4670952158c29945bb8b7601ec67047d388fa305a2ddc5bb274a35da3e7c6f71c2916ee01585bb0fc6217c70b971f0e420a6c70a45bb9c36024440185bb231a052c3e98e1b10ae3884235845f0cbe11fc711855910d516ee3e78e1f1c3600ac3cc87e51c2e105c2d385bb1c3a117c4508e11286e491438a886691431e643f2802b082e169ca7782a31c29219e711865f1c41217e2dd8e1c8f9f386c3e7865b1c411f3e70d87cf10af0a6c5738e148b7716ec70d4837880a2f9a3e9ce170fa6384c6bb8e1d0b7601ec85d47d39aee387415c87b88f9f16ec70e47b980661ee414a87ce8f7315bc24a877100662a040a582950f711dc6019815509c24ee22ddc7d30ee216ec234883722c60a540a581550f72) (q (ReplayFast.packedGroup 6 0x26c13d88c30eb21d343ad88c1118a22ec1a089310a390bc613d85e10daa0bc41a0833d1242230a178c27b0b5e0bc445bc8b70eba230a36ac5e10daa1adc04d8f5518f631f413d84590896103c00c8451004646644af8f8d07a219847ee864f0dd2427491288eb116e0d0c07f48eb8032008c19f80fe8bc31b54077827b0d6e026c7aa8c7b18fa257c7c683d108a2112c2078459233242c451588f50cc21c3c3af8fdd0dd223bc2f08743244a14f447484c111d528ae35b809b1eaa09ec22c84512cb2194c3308fdc926307d44394927803e11441dd88e3877a02d236ac40f081642e42ef830d11c6230c13d86d512431d6446048e38b821adc04d8f5518f631f413d895f12423e341e888e29243103c20586c50bbe257c186906491c7103c20588f3217222da465c53d096922ae49585f3124d178622c840f08a2102c2f046b784f6026c33386651e9d0bc61a286d483e71b0c374914083db0c9c1784149881631bc2e18c80813f102c7c285c31f1d026e15c850308b2112c31a8459089609ec04d81ed0c6e3e4c0f9809f081a5164497814883e731f432c8c808293026c7c98149004a006484a90b3044d052622c844b04f6026c0f686370dde102c20785db013e115c011870f0d6e07cc49888e50ebe17b44928f8d1fba0dd41b78c510c8a22ac46c8149119a0f1c9c941f38e9e07cc47182c90516232a35bc92b0e9e24b20f9c74f0c8623042f78fdc83db027c04d827b08b211442058b43148628ac63d8a8712da29644978a7f124216bc35b86b5077e0ff40f681f301f92a1e04d845108b2103c205830d0bbe473253fc459089645043748636948711642258b6c8dab116422590b10daa1aa43184a2b8136103c205807b12fe10e485c89050bf222e2497c4590896103c22891990dd2429a04fc09b04f61164228809f18fa24bc4b4cb43190124be2058c6f0d861b0436285c3125624b43a988f307d6178a04fc2b9125d026e15c827b08b2112c915809b013e24be2818968813f116422586370d821b0c60a870f089600641cc809f05322eb204dc27b08b2114404d8c731686197c640409b88b2112c915809b2caa3c2a04dc92f013609ea47bc27b11ee427204dc2b90a0628ac22c844b0c6e103431a90b70dd248ac00c84510cbe290c32a8a150bf61c3c166809b29d9290e22c844b24560a5c7894a2b803246046e4492f88b2112c915918681bf037c7e385811d692486497891f0eb22482497c75b0ebe24ba47bd4a10dd21c3e387886d8eae1d84498470f91f21d3c47a45af8b5e23dc3ac88f48b5f1d843ae892e84f71164225840f08a209ec53f870f153216bc6418ebd190a37946a5863723323f5c2728fce8b5f2a242d781ab1486116422586350b7218dc14f8c2d185e257c51545af88b2112c31a85a70c6e2a240198a9904f60ae41ee8a9d10b2105c3f085e30fda16bc543895f10d92a765218459089618d42dc8a890e1e2abc54e82991a3d2abe13d8ed2953b2a240198459089618d42d384170fd6023c3e58a989513290c53f845908962f2c5e686350c6e16e44af8db5150b0a5c1a84a438e1e29fc5428cdf005e38345e68bcb08162a6422c844b081a114431a86371f26169ca2c86e914b2290c7074a85950a0ae41ee8a9d0e1e00cc54c8459089618d42d384170fc21fb454495550cb6358254eca990e1e09ec22c844b081e11448068ee31ae63304272863723324062544c5af15112a662058fc514fe37c4019827b1d92326464b84590896103c22880ef12be46641a88ff102b24d8c42c8c451fd51c3e205870f14fe37c403d8a849527128c961470f8e1e01ec0d5470f852a1c3a3b1c33d0ec5227e44984d1120921b60ac8350909b1034205888909a21314436940d11011c3e53f884d1b1a379413d8da31bf650142be88030fc601ec3878e03092a2a4a387ca7f1bca2f345e5845908ae112c207840d1532227c38781852dca46c4291489f835629fc13d8da308b2112c1a883ff079e053c44f85170c6d2a660d58a7f179a2f2c13d8da308b2115c225845119620d441ff83cf11dd213654c8a7f179a2f2c13d845908ae112c22892312a6e3ee40b683c30b2232c44264a9994fe09ec6d18de51c0612542b98a9384f610342c9890d09421ac435a8ac4952317b42f788c0951b221c321888c950f09ec2058ec908b2114403d85e31a163b947d385c1239929fe53f80bb03561bdc149835094ff112c00c809a917b22f42fc892894f70dac1b788d084073b8c1018ee48b5f11642288a7e84f709ec05c85af150e06ac6fd86691c1a2a342dc8019004a29ec126822a94f72a1c53d840b04f637c46fd80bd19be0124017846700c61e343c5878f0fc61fb44028c1d288d2a3653d8a8704f6102c05e8cdf005e16bc6f881ab08b2112c6da90470f1a1f8c923841695130a6c4b48350950f09ec0608a85852a06aa53dc5af035629ec14a8de494f72fe413d8a7b0172379253dcf150b5e213e14f81aa8b5f030413dc27b0b5e06ac03d959a84f716bc0d58019003e29ec13d922c8b5f112c2d7884f20de37ea427c44b20de16bc4278a8517ae11642078019081a007c228840b179a2f2c66f81271bae02143048a871c1212d42b184a9122a49bc2c54a878b5e213c9518cde950b112c2058df12426355a427c40b00be213a53fcb43198916be2d78a7b8816) (ReplayFast.packedGroup 6 0x1f6c42584bd07621d4419682170e921aec3378643083d2136055888b0ed2223425e82c510ee12f41d88751065a085c3a485ed06f63aa23a8c0ab11161dcc44442178156222c3b9821711110eae17286b30d21085e4268751110e0eac10b84bd0156222c3b4888d10ee21cc1d8837b26dd085e1d584bd0e9217fc43b888506f6085a36ec2c509790eae055888b0ed212f436286b3081e103417286910dde0eac36e8749081621bc4238865111a312c20f8acb10e921be44586c50d66103c20682e50d221c1c25e832d0e921aec34b905d10fd1d46055888b0ed21d42426c0ab11161da42f287518b5e221a387c6e90d4e4942305c4b91182131a055c88b0c160ae446486c1015609ec28189608c17026443d8099015609ecb4e888b058a0ea44b043ab87620eac47240ab8156220a301c70f112223ba28cc36b10f1132e26689112936132c45b44bd813221ea055c0990eca21ea04cc88b015621fc358844b003211642078025003e114401188bd0a22526425e8099063a0c4c8cc40998a32222c055887f0d62026413d83fb06120d040f988890ea2223228cc88b015621fc3588721117912f64458019004a007c011860a828f0c4418e83f88133112c00c8519013202ac445845908ae103c012840d003e114401182b9109a1dac3bb83f707da140c43f9499111a21bc35884bd028e1a443628b43222a180a0a3c45700461bbc3838147233d213615c888b01360f7443e86b103e62132210c40d084121f6055887e90e31ac40f94519911602ac206887f0d62146425042c1881e103445582c10d8a16bc35790888b5f103c205889d0bb502ae2d7888b081e009400c840d003e008c055827b10e21b0c3748881293221f43af86910d4e2222440c88b10e241cc44080ab0dd21b0c2d7840f081a21f434886a70982222243ec09b05860f72438c0ab109b09ec445888d0e9e52c444440ab9116009400c801f00461ddc3ba80aa8c072a3465e44bd897a21c22d7c88b004a006400f802310e616bc493888d0c06182e3bb87751099180e445827b0e9e2224846860b10f916be439845908a216bc44e86030c9d16be2d788bf067a222c00f876b27064d2c20048bf88b2103c228840b0592194c85c86038c0621f2322c6470c8920c614d817c86430c8418a89608b873dac7ad85c31ed912f62938529097a22022aac8310c86155235cc40d0d721282445c921111522ae54888bf0bf224aa438c52d10e1227622c8019003e1144011840b1442286c3274899881e103417291a4912f1b04361877c8bcf22ac2f385ed12512256187831f050d13364888895099e133448f48959132279c44e44c7898e225c48d8894898f242c48d84c71219242e48a84cd1215290625c8a2b948228ac48a84d11231290644c889d098a225a25cc457081a114420584b5097204542a944bd881a102c08a84bc94571324263891e9237130c25f88989193009400c801f0046213642694988a5714ac48d46458c8a24b21d6c64311910cae19583ab06da0eb2471c31711c51c3e2ac870e93cf132c53746a58c4e279a179c6a505e519461df865087070e0c56d46e58eae1b924b3c46d2bcd257e0198416872b07541ca451d8682147200bc1ef002d24c601e95b884c70acc131492f8d4e29022a3c4850a8d017623a805c924f0efcb2f43b5876a2dca490c6fd01dd23e669a95d891ef06bcae748f189d25482475c44d17bd015e02b914e91c70c3cb5548d1a84a5042465d6d7234d230e22f8c268d6f13ec81e41c18382450a289cba323a50dc600c80230cda0dc486c840d0a261ada387c8910e1d230635888bd881a1282448c7650eae2492436c4cf11211c3e3aa88f88dab103420588ca8d6f1aac2504607872e414a2d7c45908a20bc61dd96ca85832b0c45e409b81360b0c178421582060d3472b409b88b2112c2d786310b5e026c61b8c3505820bc4126827b08b2112c2078025003211448cc895f0c0e23c410a8ee9045a4274374927d0e1d0856107821511ee2342303c09b186a30dc4af83ff08a2112c2078459233209ec3038341066a2302303c01f08a20fecb2c88e28b5f026c61b8c350d6e3d542dc8ee901de257c14b8f3c85831adc04d827b079a0b043038f550b5e0b0456245af8b5e18143ae89068c0f0b1c17845e18032008c07f42c185e2026c13d85e10c0e0b9435982c10daa4504374886c8dab30dc1e88c5485830b944af82c1186d181e2f0827b0c0e0f3427e895f0d861c3a303c2f1013609ec30386d5058e3cf236ac5e1013609ec22c844b081e114436a83d1186e4664460cf51081a15c44b38019081a008c20580ff020250340f3891f122222de26089148c0f30d41e88c5285e3181c17885e18d4e1b0422c844b081e006420684510046410493e90d70612466497742f188b2112c31a85e104f61c3c30382f1081a1b0c37484fd216d108635884208c0f1784178827b0c0e178445b827a8c0f16bc22c844b0c0e18c245dc66b02051b561e883d31d21178607785e1067a0bc404d892707f60e6439084590896006431a85b90daa0e744af46d5986e0a4460a45e18daa23142f0827b0e9e52c446046d58daa178404d80190d860efc1fd895f186a5b3c1488c128dab1784178809b04f6006400f840b06220c241a0833f12be23041ff874f0ebe231445d892f03ea185404284368bc3))) (q (ReplayFast.packedGroup 6 0x1c4422b845112c207cc3639115125a245c2948c78828f0064012892b003e026c21084fd121e258436384c1122d009600f809b0d8a13f44b04023803e026c07787770e2a008c36281488047007c04d80ef0ed61c543bb8099028e0b340998025004625820a3c01f013603bc3b58019125a1c5c38a8777028e05260128960828f007c04c845708a21b1c88a814718f2077419440a9803e026c20686b103b21282012c6830151008e00f845908a225a200cc96d08b2112c31b8023049a007c04d8019081a1c140128a912d9e16e463e9458804b027c00f809b0e2e1c1422c840d08a23e4c0a490b7004a0c445a18c81182a52cc108864311b1008e01180ab003e026c22c844b0c6e0c843048c7b18fa2582190c459089618dc04f801906425b3c0a443218b82007c04d845908a200944b0864f075623120a4c01f052e304a04fc01f01361c5c6298c5512c1008e2f2801f01361164225840f081a114454886371f261abc38b822100462d0c44e89610ed6421c2888c528047007c04d87170642179405580990292027c4b082e70612008c28841338c8a0eb446640ab826623ec055813311f629d400f809b0e921de43b6877311ce242448383b1073641e445c82c706e217ec2d7439b803e026c3b98ac4815702ac48241d98e0e4502099c1330d6a0762099c01f013604cc25e839b22821c1c07744bd803e116422886c50d862d0c48189090757190c640439b803e13f20ecc133003e026c22c925e8267007c04d8749081a230409984a10d721aac48389051202234c2f9838703b10c76233971926660bda160d1e904f739144004143877e0d043b783fc81f708ec329401f803e03ba054c40d0816132c48884cd123e12fca068918804702041678286803f0eac0548023003e180c13d401f81520eac00f8099097a01fc38a860a8047008c1cc809903d2050c15c83ff028e0c7407d89608287008c1cc809903d20f740a183ff028e25820a1c40b0a32007a07dc30907ba0ae41fc4023803e006401180fb083e0b0436080f902861c1c93e42c18152007c20f83ab148103ee00f809908160f5c05483ab0c1503167d48df900ca379a054c0230152007c20f8019084203ea054c4d1003e107c07b80a90eee1dcc29580a90ee6134404c81eb0736052c172801f01321164225840b12c218d418885a72a4e21642dc822108720b046028c650fbe0f3c0628c4889a3134428b801f083e006401188c101fd14ae474886d11e9146603d8436815302a404c451194f6236c1bd88ce89a3007c00c8023083e03e21d5c01f08160eac43883170612431420f94970d06144451544bd881610da20fc09908160f5a1d5c01f0132102c1d583d780fe10da1d5c6c30dd2050c2f0439182ca3062199c5b90d4907b634f81ed0f121c02198d1ad02050c7618e831312c10cb618e840086570ca4492852b11690ca619488b30a5222c2194c52d0a5e2452179c45708a212e42a64143881e10341d5407d80fa5212099c40d2ca102a60f594ae804b1abc0f9401f81de009400f88e705e623fc3b2827b2d3a2582012c01f11ce0b141ee401f85e623fc04c80250032007c011833106560cb41df876b04f60ca4173830907ba237420083fb0cd607740f4814317b622bc09980a8865b2424195833105e623fc04c875504f61dd44828717065a0c4c43584d111250cb6484832d06660af4463433386620bcc47f875504f61c5c3ba8332865b0cc448482f311fe0cac1968391081e102c31e8643205e240a1c8c75504f61dd422c840f081a1144199870916863132199c0991402227a196c33112120bcc47f875504f611441958459118e19543238c4d12c10cae1988099059a231c1c8828b11b90ca63b581f304f61a9c3af890485e70bcc20f8905097a0cac19683330652239c44988d301e601ac47d810d098223f2195c90512121d3c13d851901320cac47382cf03ea1ddc19e89070d261b7c35d88471092219441490e7118e0eec1fc83670e010cae48289090e9e09ec28c840f081a0f343be832b10a21f741eb836706d6237417386ef06f6234c3598691063a20e21ebc3b10e9e0b141eb4519881e102c2f285ed2172240a25ec41f120a0bcc25e876901dd12f604c827b0ec2239c16781f5067a426220fc2f3068a2484483877320810dc648186430bde21a49c642f385e60cc6490890685e70bcc4828019004653dc3b983712d6a03fa179c8b90132009400c86c90bf20bcc30a89011242241c198827b0ec21d3c473890903ea0efc30388d3045a2602198c7490ed217dc48485af108e155448142f385e6026413d89210ec21d3c48388e712121abc0fa83bf03e60c241ee82b908010bce17988e70eee03ba179c8b90bf20b1c1ee82f3120e1da4484896108b211443628b432dae32fc321890286571aec34b842111f50bce1e683310d92103c20686fd1976225c3be884910a21f0c3ee832b11ba1bd484388990d6a234c47d837f05e5085e1b5817c815713042678a72813302ac13d8099111621ec10b876111121a9c0f98309292d085e055827b013221ec3ab888c815702ac04c888b08b2103c20684510e921dcc3b484bd042e17043278751065a213417286b30dba179c4468a8d0762107c1eb83670cde1a4437785188cdf0c446268cbf240252ca2f3c5c1081e179454885e7044216fa20fc7d710ca) (q (ReplayFast.packedGroup 6 0x50600c926708c6371c0a08792899712f40308cf920d20a4467b44bd80c202dc67c86f70979131e01e816921e112f603080b7052633ea25cc6f906c5116624a856f2771114632d8e9a87371224a2c43218032188c2318dc708fa2e5c190896f0b9a2f8c92f8e4b142907ce36296a883bb537c009847d0176582c3e9406180c20e6c0ee41d98fde263c3fa406180c207cc03781d90623188c23e897f1686173419041d983e60e6c0ec831080c30e6c03081dd88a20c4410781f303ba01244bf85c11f4e1fd404787c12abe367a228c31103e6076614c8fa880c307cc1cd831103ba0764016820f0c46012423382b108fa25fc77e8b430b82174c7d387ef0fea1fc43f1808f100a018c030847f049a046c16984510c66169c20b910888a30efc23e82b100de1dac37494b50e8610841f286e9244a03f40c4840f9406498a0ecc311005a07cc0ee846703b23b649d58eba87374e940f943298ed64e0a188c1dd08ce017c188840f08720ca473f8eb91b2a4a040a5865b1d760a6c7508623293e3ad40aa885b0b761e2c3c782e32a7e1fb440294951f4e11fc33285ed0a023af438b8b3a8653103c18881f303ba0ca42f1839b00de114422f8459094349149c285bd0b6a1c2c4ed445988ce3b846d0866526523b9423f84578ab25c6a228c45108ae262c0248fa7063a1fbc3fa87970fc6023c8c6895f082a47dc27f8ed688af119c6cd8d9f0cca4ca46d1847f2aca583a228c4671dc23b646d092810cca4ca40aa91e90296563477285bb1dba0fb438b82fd01a6546488e432983ba103c1a7865b0cca3a2c7468a4b0651112e39a8a58881f0c442078e7f03e60774a1b845108961c5432f8ebc88a339fc0dd85e31d75108696e8a26881f1084188839b03e6077420785e3089716e422f92452de23684223c29b1d59103e0dd85e3081d06ee0dd943688430c441cd81f303ba01240378bed1b1e0764745897f0b8217347d3831d06421fbc74287970fc6463427f8414883f00bc02f880310021f8c3f684172e8e3e9a207c46727563b62188d36d08c607cc0ee863f0651080e01f8463245609bca2693ba83e707cc0ee820306223a449b68d91081e3a7432f81ab2bae319c74c440f9b22188ca4f840d854605f2205c93f27590c4610181dd03e639543c587ed1f4e17043c788050f1a1f8c01684670cc611fc335840b0622292c75e440b8032156420b84150b4e1234ab48ee50c4611f42238a14840707cc101840d0cb61994205440d9cf63a6c2dc840d1d3a197cb0481aa881b39ec74d8bf100de49da205ce9d06d3292c0d5420383e6080c3348369052a367a1b4c36900de16e433583d70c46497c605927687af198c14a8da086d30a546c7420383e619a4331866b04061c541eb8a4b286e0da21ebc06f17da0d3c745862317c616c419043ab938e36820f9c1f307ae0eac0f983d703ba119c9e6839b009220143c782c300c50f5e6cd83b1852a3a5a1d5cd910f723a421cdc02b005e36521b8c6631d7507ce0f981dd073600b423383ab06e24eac748437187360eac2338370875700b42338eb5183e3a5a1cdc39b075600bc1d6ce910cd23ae21d5c39b07560eb4b148e90875b19a4b148eb887573a5c3348ed68737119ca268e8529c639fa1b8d4d31ca90da674e86691dc10cae32d8eb886533a14b158e7e83e707cc0178e910dee0a4c75041f386220774b1481f286233aec3318e9085e73a2c3318e7a83e73b643318e9683bb07cc74081dd0532365a0eec1dd1d61090e99d91e883bb0774762831105e607cc74084090fd6537c04780430f8107761218d9703e60772190c0190c4611f422f89d524dd090e18882f317f601bc12143119d8e0764179c1f31d023a4c179829f1b2d0bce10881f31d023a4c3358ec91b620a7475142e78ade12544a98f9e849319e427c41f39d6200bc0f98d970492188c14d8ea3293e3b049d5856f092a458c234877102963862124c2491d8a196c763424b821605248914249849209bca1b84290b72493c0ec8ec705623bf416983bf0ed6181a124c1f31b2e3ac45fd806f1d26198c76386691d8a1ee493b8ec083e701bc12481d903e63b1a124c2491d8a5134108c2111d8d09263348e92848702ec3e942118cc63a4a0f9c47d0562217c05d86e683b318f49d28fa903b2178c42a41d98bc607640eec2991d01076693f829b1d4506fe03d8fb11a1106ee23e862308520ac4137865505a61ba493f876b213906de05e91fa836b058ca624149847e17fc8494147836a06fc0dd81b713c904ce35a917a81df142437e938481571d242c840a7803205b427680d30f76418c23080a725b102a622f8f9d255d027e1a888bb02f9026e3b08862813300641218249004d01469d790931551009639a93028047008c0a690d4804743942dd401f80a2092a00cc0ef003202ac00f809b0132116422887670ee60bcc25c80230c02193c0128c7f18ee04cc052832a804b0064055801f01361dcc3b384b90d82026420580a907ae131a011c01f013600643b9876709721a9c36080230db2131c18480a8804702ac04c807f087d006605584590896102c01280190c6217f421a4019804a008c00f809b0f060064055841f113624ac0118025003e026c3be86d50992245a012c0230032027c01288f3028e0b9417388d706d223820a3c019004a051c48e801f0136) (ReplayFast.packedGroup 6 0x211c426c84b1bc6178c6dc484b8cc6378a423c78926b6501401a88030fc6105424684e708be211c03d8291052e05f43908d0e908f33742f187068f1336cc2f18788905f1c0468848298c464972404c34d132d0c8e05b83228ff7188c19087f188fa2d0a3eed36d039d1f6e3318d228faf3d547ec8f8d0f4639723c9c77503560f4c0be47778cbe352a3b2d12522b24beca724751861a1aaa290c4e708f61172230c5810ad640820c3c4610e42061c290470180f63ba2370d1b513ad188615881f2879f0f3cb0f45978c421e8213bc049005e30347d38063210a105a0e7c1cf00f6018413b81cf0b2e1b8466d94f910021fb47d385c10bc625fc70546e1839e09dc2cb80610dc21c0466894f910021fb44c58fa68e031c042f18cdc8e03250c2f18db28dc3073c13b859708ce0184a7c8437063a57d4665459780de077403085970bc635244a18f12863b20143c78049005e4a1418e459788ce02ec5e3945c84ef073c03d8276863b200c40087e30fda105c8e082f684ef073c03093a51b5a335c01687cb0f161fb47d385c10bc625fc700420788f217f43b341dd88c602ec0ee8c28839f018418e82770ea2073c233933d100220743f685771b4e36e423e84c31bbe0a7410344c389ba12a4298841b0e4a170450a42079b92081ca308d7e840f119c99e847d174e2eac6dc8803226220242bb840702a2138499695c30cd6142424784971bca1b84380873510ba28543fd85c10b2e081a0e7c9f500c21e4c26d81cf0eee3ba20e7c467267a202c3da88050f1e20043f688030f4a44c42bb87651caa1bdc698815d079e141c0e7848d0236130c498841d19d2001ca34475184ee0c743a88ddc8fa7382c3dcc6631b8509de18e841104ee378c20fc6631b7109de03087b908ce4cf420f82911eae0cdc13b8e3708c602dca4547b980c2107c37587779286348a20fc6eb1dd110467ea86631ea10c762338061083e188c3bb857729f2200c40091310fda10449d58495000200d4ae1831d1f4635e42e08daf08f228543e4873924c651841af469380c215dc3118467086e032c4d8858d0b2611e439a864f0b824f4418e44118dee118c03094f910021fb440187e3226215dc31184672756125400080350826570c7d1841102ba07343498e268f27118c34b4777883e05842318061280a4d6c40187e30eee00d47a5477793ea345a20fc467083e0d3c01a93ab202e198c7b9441f883e119c3bb89f52bea36cc3c4c6631b491de654992628eef27d425e4773a6b6335a20fc46700c21dcc20f95f526b6343220fc0610ee653e4233841f2bea198c68e441f900a1e3c024802f250a107a3bac3cf18011dce3b9829126b634a23b9d35b1a2d1d9e23c8b43209611723b2c6f705263be23a8cf511e1a0a747c48db10cd63f5a384ccdd0e0f198c66646eb85221b7e3318f128dbb19ac80c44118b4e1044b9f8be28dab359c3318d28897b36fc3318e00837f36fc6d6904719ad01860df806119fe01ec108c1bf1d2619a40df8ec5037e2fec037821109fe12f40df8d971d621ee47604211837e0842364c70d27091b061f683e50842423a315c655014a25aa00cc0190c5518b600c862c8d7700644b845158032145235cc01924291aae00c9714822f006408b416f803205ba083c019020d1a9600c8c308d3f00645ac46978032371a349c01925611a0e00c8b968cdf006461c464780324b32322c0192b5d185600c94888c17006493c46038032513a300c019220517f600c86ea8bef00649c045ef803241222f6c0192065117600c845c81bb006406e40278032009a2f3c1550b75178639a858c8a33367c3348d9086e3448c21a8b8880d70c7c03593ea837f0dc403081bf0a310f5e279972122390bce3908528837f0f5c1b882f300f606fa295ce311db506fe03081bf0c46527c681803312fe0ac423e85c10caa1c944898d052aca5184aba85bb2e32436c4b1437185e60f5c00c806f0762117c390852917ee3a441b886230cd218c44ea8eb88a53071440197190ab25c4a1d8c82f0f720ec21ebc2f30a5212f46c8806107ae363c66482fd13ee14aa2e6c0d928b116c617e89f687af00642d886231b222e6403786691b3e0f5c22f872113aa18c21ebc3d71b2916c66d085af8cc63642179c4bd00c20bcc67e807b105e3652179c2f30aaa01ec2d741bf80c206fa2d7c0612e55155614a88308a5b1ee476b4511891a02a42dd440f8cc60f462888e9685e70bcc2948019097a364c6c8840f0cc63684311845f173201bc93b847d1b8e522427484eb0b760d8ca2c834d24be12f46c88d931b460ffc1e8843515e1103e25e8d9b097a364425e8663081e3682295c6691b3d103e23e86231b26119c9d593cd0ade0004001880310020c743d287ed0b8251a47d1864f0b76103c6ce44ff8032117c6e3896f0f990bce179806109fe0bcc294c4bd00c201ec664451980f633f2280c5c1245d13fe27f807b00c20a8c67d44ff80f633da1ebc5011b350bce25e82f309fe0a5c0be866b184a0f5a288c7b91b2113fe25e82f3052e13fa280c4672be913fe6c98ea70f723a82179ce7b1b1e39fc33582f31d1a292c3dc8e8489a3164c2a744cd8e2a06aa25ec061097a02ec46a81be899719a41a743238032519c23e92fb009a00dc93391bb20d22e5c0d8830f064604241908b8a897b132c01b84bd28b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c36f488382f22dba43ac7050ef91b7e43a86de910321d4077884a90ff162438a89c5299212d4274851a90f3110c233856f08fe200420394c690eb21d443c887d85323ba243dc41905ba319c5c980611de24d447124879852a21d243bc62324bd21d60778419039e37846d38db908fa21d44398ddc90eb03bc233856f08fe2004402881d0f1e395466892a32242377c0c5931c90e70594423487188ce395491093ac90df128c5e7486d8cd63792434c73d0ca9218e2d5947890bf0364af7485d8aee018242ac43912e521362338bee81df4db407746178cb63bc43418ef4888b1c547bb897a85d719ac6ba40efa74a03bc426861681df03bc22288550cd2119c203841908c64a7c954814b02d2018471b8577267a13841754855888a03bc42a448989120dda42ac46308ce106442e817500c24cf4402878f1822215242ec463111e4ed423384190172018499e88050f1e21563348ee92556348a222c09108321112426c0ef0cd23d4230bc0ef0c2e3f4a077c9f501dd09deb348ea481df00f495480ef230209da3c4c479089509de0488419000a01840b2846308ce09dc99486690cb619943c88f7518863dc40d588eb0d2d09de3348d2881df00f48c0809108324aa4002806108ce4cf440187e30b3244c499485770f1205a40778277138103be0a584630d2e136c0774789a53e19a468641a7a3d220043f68467034d1dce22684490e7a06842ab476da54209f613e8d348e132d0c93846d5a9aa47a2349c4f108b9185e04884190bca11169548004840700149b682030e110cb639096c52dca0614a7882fd2c120e9c3e782730659080e002936d00c20e84331820287434d6c6f1424f88f65d020a3c6630cd63f82002c24f00c211140e780050742051c6f094f910021fb440191310aee119c23e84952756570c0008d89083a3e8c2518e050a3b518493184f303524b0a252c6c301a65a6c50190872a7e120cb6c414788ce051c99e449b87963bf20a3c07b0fbe126c2d8858d10021fb42bb846700de129400081470b82106cb1484a91bbd051e131847d04ea4d3431186110c1e194c50a87c90d3a147450189d711f218c403f844d235e41d40a3919f1421129613a847d0c46119c17b85c10c1e28543e4869d286d126e2d888010fda119c24d8001275636e41498dc8893709d41318479269a188c233806f083a0bdc25185c10c1e194c50a870f11ee1cd4318859318c1093e22281cf000a0e8431e820f00c2126c66d824f1bc1126e030844508ce4cf40e780050376073c00283a1088a126c3498cd0893700140e783a10fbe032c23e88010fda018422285771f4e170450a8437136218343b68ba8888b073c00283a1088a37fc03d8dbf0b620a4c6e74445839e00141d0806108231dcc6ee427788ce4cf440191310aee2a0a127d4f9100a1e3c40087ed10061f8c2bb804904ee00bca238fa7082e018c24d824e874301841d0806108ce4cf440191310aee118c3118697253e136c0a593770a110e862318c11289a1b52101d35b1b71001603083a1039e001410184450bc6129420f8467082112963318dc0888b119c7038de3082353e440087ed034f069c9d543a1839e00143c48203840601841d08411088a217462394f904f635aa222c3a10bc615dc834929f0b7202dca7c8803226211140b484a48823018420394f9100210444f186168f7300bca3c4617a6b63f62208c46700c253e440191310aee101c94f85b90296185c3dc841129d11ee69ad81691cb50e861d090690f7202dc6b847b98aee119c2039069253e16e405b94f9100605a430b8cf287431ee41d094f88f734d6c7ed46d59aca4d6c7e94203840601843dc85e320d202dc36a47b98bc64a7c42a86f702d221343dc4855a6b63d42426c57d26b63f443d18f888f734d6c72c420380c241a405b8d6726b63f52002c061039e080c42a800510991de6ae9969a800b073c1018789000a0a9e70585e30f71001603087790bc60184a7c88030ef200148988041054e0134431885f0352498c0698b77004e219610495d290c70574984485f8cc635ea153c0610e0e1de2002c467080e0014a3082fd13ee1f7466340058f7e119c203817d0c3a0a9c9d5932d000a35f4973828e8ef353e440087ed100644c42bb847b08ce12549d595c30002362c20e81a909e651843bc4855a6b621323eec61d26591e2670085e30979080e03087890406118c42a42038f12080c3ee44118dfa50da101c061023e017c21b85b904061044a7c8801100a1fb43c78fa700ce1704a36485d988e351a42ac47b1fba3f4ca7c88031ba213840b78e5c8fbb41a405b80bb0fb71f6c6a44617a2624a7c0a5932d09c2185c28486fd17c51e260308c470f1215f49ad94051aca200c24a91312b86536c6784789988e11ec030857d26b650144018463040616e4898844502de1292222d29f0296111430b8be30dfa142430e8d66894b119c20386d5265a266467941cf80c2073c3ee8789094a21546f044a5a80a200c3f18801103a21541a78035082a123434184a51c0a259c6c4485580de211e23e8623168613fa3c4c7dd0f122132252c45f09491e2603081cf0fba1e2401a884708ce117c2be9405100620043f1881d082a123442a85e305224c0c6e095bb094a35ea42ac45f1c0e259c2528d8a90a316042b58e08894b56f479d84a4908f) (ReplayFast.packedGroup 6 0x225c03d832e89bf137c2cb4617a9b2273a197c1bf0c2e15bc43d83dd01de0cbc6dc4897837e185c2b7887b07ba03bc668487f8cd23332414c6691b71185e30b81bf07ba03bc66b88290d0633642b18cd110f729942cc48298c2e06fc1ee86df81de1b5632d8cdc8c2f01ec1ee81bf0bca03bc23384190cb619a43328dbf1b8a06ac22f862308fa20a434b85f714b2136c6e093030e4a158c29890bf2e31144e32d86691b890f7e03d8cdc87bb06fc1ee9281029600ac334865b053210641ef84e502aa018430b8c672682144c995887a8c2f38cc63380691e6d0f7e1ee81bf0cd24a04281814b0832196c14c83df05ba018430b932b0d063bba30bc41907ba06fc14c86692502140c32d814b07be0b740308c670a27044c77843df88323cc477a8c2b05ba319c0308f370b0a03040cf847b101239f41ef83f124950f7614c83dd0572144c233856f08fe200c3f191eb105d144e1ee82991132185c44d84e708be14cc34b85128c2f0f7414c81bf08ce4fe4254865b1002144c3f6898b083514ce32d81be8a2701ec68e43dd87ba0cbc14c84670ade11fc40187e323d63ba221dc19327810f7614c81bf065e3434777861708be0a640df84190cb64fe477a880108fa1a5c40e84db09da14cc712818b12ce4484030432f8cd206fa18ec07b1a7909e66b495651ac5073e7ba96c91ead06fe0778467083206fc13c81cf063a0cbc1ee8dff279a4d446c484e11e3a10ea1eec32f063a106413c81cf037e03bc1ee843ba656382a1eec4e701de05e432f8b6f1c190cbe18e832f04f203bc6338e04863b0f7418e81bf083209e40e780ef08ce101c9958db30c3a10ec6d693cd10061e8499684db24da35e221dd32b0daa36ca1eec0ef04f20c7444e8dae863b0cbc20c8279039e06fc01686df0a2610ec0778467063a4eac455431d80be03bc2338419086e0f7418e887e887718f402f82b90a06119c20c8437063a03040cf952f08f610ec5ca9719055a1564b31924b204e0fc4465834726e90f762c283dc90ff511443f480981824d22289c1bf083209e40e780ef113e1b7c197805f037e106413c81cf01de144c21b8ddd018215bc4d8865f0b0e3792289c6df065e017c20c8279039e06fc07795090b0a2eb421b8dc9018209742899037101235fa449c4eb08b91b7e19782790dbe224c01680ef08ce319c44b48938dbe0cbc0df82b9083209e40e7850301de119c44e8bc12c665114449489d98ce0cba36fc32f083209e40e781bf01de119c20386df18ce37f444e861d279a200c6e8932d09b649b46c348ab8572140c5de92711c01227e15c8503113d1b7e0df82b904f2140c07786df0622378a36fc41904f2073c0df86df01de4e2236fc0c10dbd227e5d692711bc5227615c8503178249c4703487f8572140c7078bcd24e10cbe13c81bf01de0cbc03d8cca8dab16141ee865f1b690f7615c8503070b05e4222432f84f206fc19780ef00f6336a197c385083209e40e781bf07ba03bc20c8467006a0cbc5b382b90a060304938819f2a5e11ec21d8b95086e0ab492590272756232c1f8834719ae16149ba432f81de33645b382b90a0649c466e832f10f2335a197c0ef0572140c5b392710182117c19743dd80f606fa1c2c1bf04f203bc03d8cd0865f03bc66e841919b212a42b1887f2a0d09e613c83dd26b609e40df82b905320f7411a93a7029600cc1a7807b08ce106403080c12afe4eacb198c67086e5c64a228559065e0a6c796958326910cbe0a582f311865cc41a88385131908d623387950f321fb43c787e5288646f47db914d12be08d4197859504b71a8412d43dd85320d3c0df827900f60ae41ee84190daa01842f196c91a3a0c4468b46d585320d3c0df827900f62dc401982b907ba119c9388d1d2756345c294865f0e2a347a13cc1bf05321b5413c46899dfe3cb43448e2e913701ec68c489980f6345a36ac2b905ba20ba13cc299069e06fc60a82b90a061064030927101823c4c13c8f0d230e18741f586d505ae0b6c7878873855a2e54813427985721064030882f009221cc4268f0e84cf11ec13382790841224632f901c90e754248c346df87ee1c542c49609267e41e43c1427d88ce101c2b184432d5a11fa0dfc6df037e09f40778da5006a370c20c81cf08ce21ccb30488581a2015408c487381de2e841d488731b8a197c438c88d035509f60df827d069e1b7c019846710e24eac77748718a5221cc38a89791de909f60df86df01de09f40b0840d806658a213ec5290e4210320dfc6df01de119c44281bf069e09f4665802f0cc636cc5cd8847275636b213ec419039e03bc13e8dad01de4a8c0d38dae84fb0d3c077866310e636ca0dfc8850dbe03bc233803504fa06fc60f8cda837f1b7c44286630cd609f420c81cf112200d423381bf0f1a1e3c3f18805082a5c649d580ef19ae12fc43841bf806a03bc23381be91230594077889084fb19ac33186df083222140e780ef08ce09f47058e0d006a292c9d58dfe84fb19ac13e4897a75637f2449c88d1c1109f60b2803501de119c44888890c4602f423e91bb23ca2d0c13e924a912321cc5e48e0f111b05e44bd41bfa75606fa445c7251df922269d58e00910b1b7c23380332756221436f82a10cd614a439096e8910f3ccca148efe910b03bc0b04881a85205f236fc6df01de21f46dc46df9102)) (q (ReplayFast.packedGroup 6 0x9420c84d7094e01843358cc12d19135e3359022894f06cc00285290e2a0bcc07781c11d564e9c335879710061a0c3c8901e874300142948715066719a452d432d9c8205f409382e28407169c4cf41cf8cd23f72056c1650832073c030820301590bde3348f56815b0014056827d852a3dfa056c0250076106405e804d2ada0094130804d017a596c0028669189a43b4056915d2ba60a6c1d9972d02f9080e0b28623004a1fc4b4641cf839e001410182951ea9080e00296c9052a3dca0e7c005040619a40e742038406188c002846708fa19a4332857d1ea206ac23f9331100200043f682f71f46170497e8f528407001401980250cd215f4b8c829b100605f43cb87e3009758540a593a6800b135c077804b04060e8400284d701de012c22f8025065a16e4a7784a70cc6197c6e081ab04fa0ccc2f88d7a894f16e4a77845f1b8a381c6ea866b1042383c6c583330be10cb626b80ef0a261f4a153c45f1f39080e15384d7009603bc1d0800509ce135c077804b0366117c23d845d004a17943ef806f0832080c1968275269a129c331865f035619ce5bf8611893e463a253c4d701de37141498dd4854f129c26b804b036603bc15344a781de135c0258513074306cc2f183a1094d17c67dc941724610d6642b953f06b257aa282c66b10f5135e002845f009606cc03784a100491046390818505fa0e941d383b906c9070622f81bf89da1a5a002c04b01de06fc208804b01de06fc20c81b3000a01ec36f41bf8832012c0d9800501de06fc32d83a10096119c99e88010fda510c4c5804b083206cc0028467267a20043f694430bca017c21e88050f1e15dc07780cb038216345ca811f00ce24ec2f89644837f012c20c81b3000a03bc0df8513094f178c1ef41c1887a032c4d841bf8096119c99e88010fda03bc0df807b12fe33442e095e5275506fe20c804b0366001407788290832012c0d9800508ce4cf440087ed10061f8c24a93ab0826000499a41a78cca337a064c6230382032413686730cfa2d0c99f94cf0e4653d2025c04b037e106408980608097069c0df80ef0096012426b84a70d0621343348e0489af03bc22f8165004a2e8434b927709d613a46e194590cca21dc0d544a788be188c0b280250b6616e4318870b0e36276a025c1a701de05940df841900c20094282804b0d06129a025c0250a0a00ec20c8061037e05940d3845f0c46012c2d985b904ea4d34318870b0e361a4406a849d02f244d2025c0ef004a106403081bf02ca158c2548505007618f41078467086a21c4b8c884d1006200440280430002012c3f187ed101e105c20a841b0d42172c2f484d7023602f4043450581de009420c8061037e05943c581a716ce49dc3348cda894f2f04b46441d892a4f720d3c0ef037e1064030802508ce059431181a70b6616e420e8049109a129c6ee8dfd2c665114701872b089a4f6c3888206894f106402f8437037e018401280ef08ce4f34b158801175a377c3f6826308fa067ca2193ad0b82128c3e4861121de2214118441d837e00942dc85e501de106403084670d2615bc23f88010fda207443c841d04ea4d34b46441d88ce15bc23f88010fda200c3f19131004a083c077840716ca2d846688cd9092a4eac2098001083a4d442538cc709c24cb434d850490f315bc233847d0985069e0778165083210d40d3870701de58ac6dc84d98cd237820d3c0ef037e1064030802508ce1a4c2b7847f1006200440287a50fc61fb440788712756069c000800300520bdc43c92a3092a104c66d85e926a21364663811b28d20f74667487999b22f04610487199a22eb401d8c208f172e84b468ccc8e3f1574b534693977a2eec34947079bfe1b7e3348dbe8d275a3466b43dd85fa05dc5a080fd00421234b0c810a865f196c6e141bf82ca106403080ef037e0f7422f832f1792319c70384bd88f6139c22e81790f9e44da197c3dd004a1064030832f2afa059407786630cbe2e8443843dd837e03bc23383dd1c024f34b198de287bb1064030832f037e0f74012957d01de119c331865f097a37040d5847b033e4f342c38803100237443f684db1a7d189e31386928a671894b1143dd804a1064030832f2afa03bc43c84bc865f06fc024841900c203bc1978e0b07ba37fc4268e050cbe139c4418e0c87bb03bc23393cd2c663782197c165004a03bc633865b1792381c23d832f0cca0304ad68e0f172a5c9c99f432f81de144a0dfc41900c206fc012832f07ba01ec07787d287bb09d469a432f804a03bc66d8cdd2afa1c1a0dfc0ef0dbe01ec289402581de0f7401281bf08320cbc6d6871f00c21e2c2998db30c46225c6d786651b6a497c2d387b91b4d225e1ee80ef004a0cbc3418dac8e3f03bc1ee80250a6636cc311832f1b5a06fc20c86690cca36946da897f0e3e052492f432f81de0f7401281bf08ce106419788971b5e1e2c44e806129f24ca46d3489da656165a44dc6651b69226604c8a1a912f47a440087ed29a21e2e0df802507ba03bc665807b0b2f19a46d2432f804a0f740df80ef0cb636ca012c32f037e119c955878b0fda510c2e0859712fe06fc19792ab0f1e2014332841908ce4f343c587ed29a2165c9d694430b820f74077887b0c4611f43278669004921ee70486831c05165e0df832f25561e343f1840920860f740778de2865f) (q (ReplayFast.packedGroup 6 0x3a41498e951c7630fc18c96371ed102b605680051b56030e1488dbc81630c2418a82872d9d02b60028dbd1bb637dc149810305fa02b402f804905ba28142d3848d021608a4a10820920e102b60028dbd0526040c17e84191bb62ed46f98bb9008211f466a80c3009a4fac07780ad06e224d405880af154609c404192cf11ee45e4b18859d2a8e37d462c8d82815b00146de8293020637dc0568667040102b666a8dbd0526040c5da80c301de0bf49f5804d1be62ee4311847d083202b4146831914b20baca8b938486331a5c00c8a34851b10648498bb51bee2ee4311847d080e113452c86530e4a0294b6c8d8309c2054418c8df508da063429a881f0f4a0a3499643198b7a1cd439c945901aa10d436985ed00a10bce0179313082d0bae18c90930f910b76017920b22ed09e6b018d2713ea36f2061c0c302f63352061d68d01862ee2100d4291bf503be6238d98815b15e42b080ad18222ebc6fd40ad88fa113c2318dfb089637d2012c30102aa2772002c005015a00ac9a0802480ef117c3118a4b08fa301c34b4025815a00148c682eb04f202b4002841905ba018401280410832044cabe8289040201dc002802501de25fcabe883d1efa196c2878f8e85d702b4002918d040201dc20c8279094e05f40ac815300c220f471b4279815a00148c6814b00ee119c13c878f100a11fc2ac953884f302b4002918d0296216c0124201815a119c10080ad000a1f8c4af85a700ee117c3e690f50ab258ccb8c42018f1a1fbc401840b1f6d02b6056820100ee009413c8d4905d6178cabe962685d7080405687da84f3117c5be8b7b0d2e13ac27494592489080603b80ad000a0094179820104f20bacab191652b3d0bae13c80050a521c54056865b0cca35d213cc0050a521c6c385816508be009492285b513b5080603b80ad040209e42668d2c84f300142948715015a198c175420180ee0014294871502ca117c17980ad004a10641008b7502fa06ac34b92770d0613b428684391a56339483e85691f2d080600285290e2a059405680250cd219ac6b98b9124ed01de13c8201065a01dc012957d02263f4c32d8fd484f3001413c841905ba0182196c077083209e4233800526ce018410081131042052c0af832d0cb61f4c7c7432d800a01dc1008279004a1064233936700c255f4410814b0fa60cb213cc0ad0402351403b8279015a0094abe81131a8e196c6a44279815a0014233841900c2178c998933d1a920004400850112fd08d62d39724840301dc13c840d004a0ae400282350296140c20c935b00c20304abe811307425c642ac84e51966405c14d95871f560fdc99f96b103fa261c10044e58cb6199480d8cb707ee4cfc0fe8201130e0b5a1d0c00500660094233880326521f8cb0a829b1f5508d60028025041e4e9c940823484f3103403b8005015a009413c88030f2e1f8c9d3914d12be052c14d848d0b4e267469b4279804a02b4b8c82792afa044c6b2865b1acd09e620c80610bc615ac2c082791acd01de272807707423d441498f88874301dc00284e50cfa02b420c815b02be01846988c67074119f6410807709ca02b40028d23054234c203bc78b0cfa139400284192c5601dc253817d02b2054c0308e3d0f9a49b23c5c67d09ca0014056878b1a520a8469b478b82be0a540be467d800a4e9c3cb88032e321e543f68859218e02b4012840d0fae1a8410784671a52198c33492e3097e5842272c00509ca19f43c582951ea11e2e0a58165015a0014012841902b60554030878b0fa70014012846729a6216a3c5c04116fa33a40c9926d01a60b8c2298f91024204a43558a268cfb13940a580ad000a0094019840d2c2a1fac047885b0fa619f43f840778092001401285a70b72257c3f087eb0fda023c4a08077221513960568025083210dc3c588211a8a15bc272804105fa05dc528894d03ea07c41d3871d1081208663680048f1702b420c8005004a431c9d38859091a1e5c2d388032e321e2c03081771339139605680050832018427284a71a451fc6694866b1ad11f5e00293a70f321e3c012820f00924a0488582c304691f4e69486691ac91e2eb64935b0b0250a46b4469b81b2191a26bc2fd02ee2d02196cfd302be3e32056c07b0d36009405682750b7253c426b40ad8d36135c34d832d015a001417986938cb63d52196c0ad065a00942dc827529e2198c26b432d8d26009400284190d361e2c7b9815b02aa057c19680608f17196c056469b8cc602b2349c0ad0cb61a4c3318f548d27196c0028419274e198c3cb8f73100653e48f4804d00c21a4c7bc44cd800a14a4331865f0999103620680048d2702f49a5467d8b7250a2056c07b015917c60c288a88b63056c0ac8fac8a2b2e14058451382ee042c17e81272c95143e0a98e5e8743057c0aa8c5b039902b605684a70742135e0be829b0009129e14a8004874316c401240ad874202b40b280250832129c7ee862318fa117cb4686970d06018427584e909da3f64a2c856b2dca1f5a253c3a1015a05940128005083219a47ab8623186e117cb4686970d06018427584e909da3d4ca2c8e370ad61e4443b96e5029a0634405879326c10e860568165000a009420c845f05e614a438a83a1094e31247bf817d03565a3423e86970c4601841ff85150a1e1e4c0ac9486894f0014294871502ca) (ReplayFast.packedGroup 6 0xbf41719437285253c43e682010f7627dc2c6866d04e60f54200951701964612000cd9902ba00046ed42dd846a00140a18d991bea04e4287856109ba06fc03185b91b7a06340a882dd020650dc10086fd213e092a16ec235000a050c6cc81390a1e37d416e8dbc827308d40028143176a2ee40df862308be04e439096e5030a292c2da85bd236e548209cc235000a37d40a181bf0382360c2718d99031a2ed46de81031f060d3409c80e90f5a56fc27f8dfa828708d40028df5060a33540a1850f29a212fc3f7433182ae360a182c005046a06fc5da8bb92d19050e11a8005176a36f40df884709fe050c6fb41bf800a188c0df850f060a168c23186f70be63bb4693802d0bee3da423c85ef2552117474a833109b64c647a745f7800a0c142f98d271dda00b42d1920925523a522f9c5a3000a1bdcb0145a3860a06fc2878235000a36f46d58cd5009220643c684bf8fc63e7c6ed40cf8ffa06340674305860a01cc0df83050072018c31184bf08f22d0c05b804d25f646ec5ca84c38c021b8225fc005037e0c1423192130dee0cc428795510b1a12fc7928ecd263e3f2225fc4190ab612a423e80b7224a37344e24305837e00e42878235000a188c6d58ddb006a0c1424a84150fc21fb440e843b1b3215cc23e804d0896413c25f8df528c2498cae08be92de912fe23684c2860b00146d58ddb006a360c27083051b32054498c43218c46117424486ed0de618c42ff864e860b00140318bb517721db20dfc45f037e08d4002830526da36f2182c45f046a001420c86230b4612fc2fb83211a2a30647928e2d0ff60d3c2f98f0b017200bc74191770f1a1e94b1b83048643188c22f82350b4612fc2fb800508321a5c27586f702060c841b182510d7e327c73687fb0cf11afe20c80050b4608d425f862308be17dc95486f70642094434b84e9096a060c01e89f30ff60a0c21e92648cf30d3414186788643117c34b84eb06c6040c5c18b8119da0c841a68283015a19e621c8a968be70a0c05688548b4708d425f8323806e1f540268601064512fe00283b5852236aa11ac2350cf20ed425f84192a7512fe0268847007218021dac3b5000a3acc11a8679076a12fc22f869709da0014254856723a2395a25fc45f0c4617dc0028fc8876b10642d18435076a08d433c845f0122001434b868309d213b425a85f30c8a2b9c27f8f8304f20ffc2c890c7161a12fc58745f39d063c949df8e2c8b470ed411a86790b46211a27fc45f0d2e13ac43b85b50b7a276a1dac29f000a30fc11a805f076a13fc14c968d1dd913fe00282350cf2117c3118e950bee3da40e093bf1c750f668649636846b001431182951a4e08d474a8f4f07b2117c2fb8f6909fe3dac0e08e3b2826053474f44ff800a0a541ec8c3f075213fa1ecc295000a08d474a8d270056488c2874235800a0a5469380490c4617cc7b5806309f6117c7a792751dda0f642fb8f6929a21fd494180410fde1fd43f1808f046a257a2f9c2950752211c14a80051e9e349c28786bf1dda07648b194d102aa17ca35fc00522c647ac0a5815f0fd629c408146a58b72135e26b8021021519f60c981b48cf3143c00282951e9e4b040aa815b1c7610ec74a45f39ed24d4471d45a3971a0e422bcc1a10d7d14a640e81408a1f00147b3850f1be6001437b8103000a018ca26829d1e45143e00282951ecd140600c876684970f542bc81ca845f157c6fd414188fa062c052888b0a6901ce05b814080c7018c11780050a1e35640248fff00e63c8c93a8fc680e710642808005045e3d9c4bf85a100c63ffc12581130206569c039450f800a08bc280807b1ecd13964b193630b7508be0318501000a08bca8180051ed610644bf85a104960e3614c834e845f018c002838d2a0501ce2808503083201ec21c80410c4611f4158897f02262d0c77e85a100e608bc319822b06061ba4391884309ca0154b93438d80c614041c6850f00f60014089852905323c2a294c0050a5216ac2cc88590fd6056c04792ab1a0114a600292db1d05143e20c897f0a1b1684125438d8a0600147a7838d1dda16ac2cc88590fd605540ad808f1c763a54955843b1a4d0e36019800505fa14346938049071a3a540bb885b011e1facb0a438d80660e32286c005187e5a3496d8e948a030a5403144e5908611f43298a95016a58c444c44cd85fa46aa253d51b094d122627c85a30911129e54784f90cf216fa233c0d501a613e2227c6e90ed21c8a225c0d3004d102e3b4938287430bac564437197c609262fe82490e4500064f5800126450cb6236950485bb15843d1427984f2040a056c2dd015a357213cc7932ca63a5202bc20b0082015cb44822d0d4a038c073827684a7010407f882b04ed050e3338dfa81df287c2f98a22815b0b7469382531a29018e056807b0572001428181dd1bb637dc66a804900c62a9c6d54063800a0ae428181dd1bb601ec66a802f009237cc6fb81131b32106421c82b108fa3bf44bf85a10082092c081815d00e608ac1178633049a1bf4374909d00c655943c68df5226253a2039c0410b42052484982d3044e02640a180e300e502b60028623015a118c37b82790206012414680ef05ba491c17942dd9c9e3dac12b8eec81df118c01e86f7020643c40b48c112552188c05880ef0c690a361498f4e81df169c01784170fc2)))) (q (q (ReplayFast.packedGroup 6 0x1ec7b58eed0da63d9a0cec0111b5601ec061417582ea004403d8f4f053e3c2a0bac0111bb50396008807b01ca05d474a82951b3105d603988ad04210396008807b01ca042677682951b550396039801105224e6403d8e951ed636f47b3843b1c763d3c0aa8eae80e700440008f1700f63d6c14f8de68023013403d847d00020594084819d08c601cc01b888f24ce18ec97d80b700221a5c0ba82b3069e03941df419d821200040ce820d2732132a108d593050108360008109033a05946d48f09006619a41a788471e3208341d68e2a841b00040848165033a36a4334834f108e3c64784803300f610ec108419d82ca01ec7758da5033a3894774820d0d063bc41908e7b029a14943c8432180f6303c140c04d08fa1164890420d80f63ba40198e25075a3bba0cec07b0876070473d8eef0cf23ba2084c9f503390396ac989d70212151c4c38281068a10b49ef853b041a009c07286cc802318ec159807b064602dc23e92fb006e01cc231804d0c462d0c4eb8011172a0c82216c42d015d11662d485470e110eb6270815508b1067614c86ed27320eb403d84ab09b206743418707006a06cc2bb85190b321f9c828866927a635ea0cec4d9006a12ac3769399075a01ec2e986bf1b8636246ff8e05031a15ac23481b328f21b0423f85a71ba6200c43b81850e421f8c2c8819d08291afe2cc82910fca201438545d3806a06cc9cc807b09f615dc35f8519847a2a0226cc4d90dd912ae376939900f612ac951851889571bb41d684d909564e6403d82911b8636fc332836889574e6427d85d32b264e640b2847d22424a840c58291006a01ec6e18d7b1b82166427084690aba1f8440e8d350a6a0d1419e84ab0e4a5bb4199470988be188c9ef919927091366384939909b11c2603d8db884233d2410846ed80f6143e000850e875b01ec0e083ad0dda1c243b4871f02c11da60e08769052236fa3b4c0350ecf15dcb5f8a808e131bb401a83ad03821c249cc87670ed21db414f8dfe8edb00d42bb8f2f273200d4a9a8e048ed34e6403d8dc31e923dca3b3c035246a1fac3f2879f100a19a403d964126c61c2e03d95ec8e1307043768709053e1c2a38fc577006a3cba385c1c10dda000401a8deb2a6a37a2384c00100f600d47ae95fb27551bb603d80010a1e4e643768de1053e3d52376c6690a5b0a646dc43ad838210ec03d806127320eb41e886690a5a367a2e9c5d31b351b861488d908da7056c75746c1a836573235fc0350b5619a4a3c8dc08cf300cc7a4466d88d24cc230fc61f10061e440e682a31e59187e3cb87e3274e16640ac8efe8bff36b46ff8dfd006a218a2fbc039089517ce97084308bdf5b5483c877c8ba700d46ce8d9f0b5b437c91a45a38b0215ac7fb4597861a0fe22b0c5a72a99143e14c82911b75141e2838eeb05263bea283c297052205f227fc4ff1b520a6c77d44ff85325cca244c62323b211d425386310e0a122427c84850cad137e32b832489870a6477782a11dfd12fe2cb834e895735ec27089c908b1128623a86231686238c0cd84b30bae19342ab844d2b2e1c74280449382ae08021eac1ab0cd23fea1dfc6691dd504260268aa3061e0424140920286a7010417e817702422cfa100c4e1092a15bc22c82010a0d0cb640191310e3d0c4614c8eec860b0a6c6de4267aa4a5662102c6230ca63bf42d087370d7240e20f9c6b9064907668df80d9004d06fe1f7858a83771c5c4be41438c661f3499b4011809a00e4261400180220004067c2b90a060772031c3110375004600080110572140c067806308be1282067c6232456117c0dd401180020ae428180050c4606fca4f806303b22ee4158847d12fe3bf42e9832d000a000431181bf293e07646ed81431b3237cc03d8cd5009211f41588efd0e4a25fc2e08dab006a2ecc5db84071bea11b426e8561288608143f787f30fc6137c00887a11046105c20a861f0a6214d42d684930956033a0ecc0010c4606fca4f80630572140c002830502860efc3cc87e5056211f44bf807b03e63bf42e981d92b461cf413341d9800a07648f5835284cf1b0413382d2877f0a647858e8327923c8a182c0010c4606fca4f80630572140c0a182b108fa25fc03d81f31dfa174c19680010c46527c00281d9060a0d4e7598f0b1a864c847e4432d8e7a099ca158420860b1c94002803309ca1e543cc881d0f1e1f9418291bd049a257c16985a7077e545c3194305aaa233b4680832d1ab507660028fc71e4635640ec83048287000431181bf293e018c15c850302850c1600080051ffa3564236804924b625fa16ec56d2b6106fe0028103037e08d614b8daa837f0014a81414388fa1c2209cc0c1056211f44bf91bb23ca3bf484988770c0500060df8001289a4db4031406d807e41a45e8809500da1802000c1bf046a00145dc8bb50002050c279868300c616e409c835302d60bf4b6c94f106aa28ba0a1c235000a06fc6c181431b320b7417e8ddb15ce018c28789f709c2054498d8cd485bb08d400281431b32360c00081031f061a0c28784e11bb645b498c82019026000cb804143800a08d40008bb5177206fc20c868300c616e409c84d7021605dc9228121004208244ce91dd218a1dca09cc005046a580c6de4001800a08d46de81bf1bea050c6cc813900c6143c2dc82dd1b060004081953f02d6) (q (ReplayFast.packedGroup 6 0x4a1c08480590032065e23a85d1142a10c43798544803301cc01e810908c64a1c0b28623025e00640b08635214e565a0b0c07308c64a1c23a80110c461cd450a85d70a021c445f186a90ef614e43e8412f80b2118c94384750c46129c24483708187564c02c8475018613d427b84f308ce00f4952837725c257ca084c4750c462d0c0398463250e13d427b8165002218d4acb90b70d5e030e453927280ef0ccc108407380e6042400080771e2e030c097834f1dda199c140410980ee01cc0008f1702c2030e0398077021201dc0398f0b00ee01cc7918dab0226539c741407780e6000403b82991bcd01de03b80730532543c061412f8ba211d402c88470d0604ba09cd273250d01de03b8073260d039602c929880ef01cc03b8ae72ca901de0398299018601cc008829919aa37dc20487e720a21f8407487e90f6e095c2d58df317722ed401a847500b225fc1589299206a176477e8d9903160f2c1798009000e0864a2482ed1b0606a48dc8df500ee040c1f2816b03f501de0ae838729d101ce0b28073108e0004072801100ee344c1a78073077e36a40e081390d0638ac03089931e3501de03981650d06564c23a845f0c4618dc03b85d7233103960398165108e0394000829900e637b43328a4b1be103960398165108e0a64039801101ca065c332866906d1065e6e18a4b14bd063e3118b4308be117430193e510ed058600880e588ea0c1c22f80590562543c0d392991fea3bf41e5807d836204543e84073802201cc07280011a2601f466582951a1901f66888d17041a3464665803300fa345a072c07301ca000478c818f1b5a05842938059005611d4158950f25323fd477e834f1d0a062c39289930ad61e4411c8e2f1006136c3f18f0d082e187c90285a72852423a0c7c07301ca000478c84751e5a063c7778669069e174450a87350cd63cca0c7c0e500e63cb40008f190022063cab286651e6505d6401879728250396000807302ea36a40cb855d09ba06746d280e50995065e0398175000236a40cb8da51b5e11d425f85d1142a1cd43358db4832f36bca87956511360d3a0bac19700e605d400082951dd505d60cb807300023c2423e82b11dfa1c9401581751e3611a42ae84dd04724d9c0c5902500c105d6ab2932b02ea3c820cbc27f032e01cc191855d09ba03941a1432386460d0e1a786691dd10c8e23a85d11dd23c3c50a87350cd63c5213fc19700e611d41588ff51dfa062c392827f0aba137411c427f80b24a64015827f26ca463427296bf1d0d09fea87834f05623fd40c5805925321e6c3d9866504fe559478a427f9d0e15dc0ad911e832f01cc13f819685cf19a40be4197805654d400882e7069e0c8c21f856f22c623440aa86690666032c0cb8e24864719a477842e7ab26016423a81650ba2285421883230e7212b485b86330dfa0b9a191c2951de109fe015807304fe54d4191427f80e600ac03ec27f00b2559415892991fea06a427286b70f361e5c82888030cca3a342bb807c864700ac02c92991e923a1a13fd50f069d069e23a81a6847311a49ff847e84231b747b941fbaa2e0e9a0d3c2b10d2e3fd42a48efc831f11d4158950f1fea3bf4190901082834d4418041058eb2273a072c46900b211d42e88a1508621c94251938708fd01f62b0885880e70a6403980e500fa37fca87816080fb01cc2f2807d01ca1b7c29380592532366c2ff8ddc80fb01cc6fe80e508ea01f46ff950f0ba236fc50a87350a0901f603986df1bfa5594332887a80e701f426e855d08d201cc072805908ea47a4400881d020a05042e8821082830a446e1410580b20ac40a093a280fb15bc0728073034e0044191827f00b211d403e8251047237046dc85d10e263e7c24a843103561f9c4a984a310221d64269407d81ca01cc0b281a7002200b4191827f0366564c02c8475000218f41a1910f0ba20acc15a8a1508620eb4a17819f0e26238c39c853d095a4b3c85b807d14fa2ae43078ab706820d1c2ca8aa113d217241d7810510661eac0c7407d80fa1a640fd814b150221b46dc43ad852237021a1cdc31c0a0a0c21f8aa50cd6161c706427f8022032c429818b00b209fc1288dc11b2236e4b6693011af509fe00880cb10a646ec02c847504fe25cc4ba843f0b1a17442a18a1484ff00440658475050609fc1a185d1142a10c42a58d9d0b1a24f2191c4750c460ac4a8786551fea3814190c54b0fa1084650a886f086105060a08ff480e7069c108802d0b5a00440728073105108460728011034e01cc41480730cca10243f5808f2d8e564c0b286691b8206ac475872b023e1b82039c02d00b211d431182b1253201cc7fa82110ca9090e6ce87351b4508462f2843f2822128c2a58d9d2c1e58046ef41a781ca00440d38cdb2a1e0a4466641a78022084466c887f2aca069a108c0e5002221fc106c4dd0aba0676234805905624e8c7fa81411046201c9fc40e5853203920bac5751e5e0182072c0110002334c287802d000237a40728deb265601846ec857715021d9c0a88d8081cb00b423493ab1bb101ce26e855d08d20ac4039804323d24e8c81a8529100101ce12187c0802327d400880e500e60704341819d02ea08341088e2d1e4a504c3cd87b32d2a0a065258f2a8423067414f820d833a004403d831080e7067414a8175033a039403993990022) (ReplayFast.packedGroup 6 0x2d0c0208281064608b40ea90e9067250020eac07d0502058418381d510a508b6186820901f208b2198c10302fa0c9e33480e083ab123423a8623003207a40f5805924ae0a14326863512d618cc37e81d502060a4c18241d58f020c9c555833303a90c9e0be81cd03ba0a546e7430780220a0400c81d308ea188c5a183232355075614d8e0c82c3006403e81610022074c23a862316860bec071804123ce0cc20b0c0110032074c23a862316860a04191816083a70c541b04161803211d400883bf02c2346c32b833882c30a040cf807d077e004400c828103aa075c0e98163029611d43118b430b4a109444a939100b218cc1938781060e040c182810302c20a8411743078f021234183432788ea1934193848108611096008804108ea188c5a1822d0692082419843c78382040a1dfc01100fa0a0402080ff01a203540e9942f096e1f421d7c7830e5e4982140c0190196214c008801900fa0624069804123ce0a04838822886c30c241438bd8867343a495f8338866310fc067430786660382140c4750c462d0c008807d0312034c02091e704a604fc00c80cb00b220fc0d1843f2492415203ec4750c4601f4119c3872b91039e59b8e771ca205547d540e181c2431c7ec89331fa5038670289331bfd01f607082e5002211d43118b4301ce5a3403e40ef8662040a03ec01101c20b9407382fb08ea188c5a1807d0042034419292cf2bde176400f407d8022038417d801907f20b9423a86231686039c95c80410b4a009c8f38281043618cc03e88f906c24b748cf8729067603bc7a382331662472a119c307143a0b0c0be4217864a10fc02e40e781c20b9400882fb01ce03ee23a86231686004407d80d1064a4b3c2ec865281f701048f390ed0501039e311847500320384172801105f603e406580e681f3225407d828681cf004407082fb05ca11d43118b4300321694107863d01f2034406980e7064a467c4a782330bb225544ab86a10bd6172a07cc2fb07f20b94140863300fa0d848cf894912961af410b40e181c2188c23a8387002200641d7895d0451038600884750c462d0c07c80e100820e741919613168103e607c826104e257c458c82f580a6010417a40f9808257f41168021041203e4af092ba81c300441148019235203821d7c0531e2107b64a3894912b6252c3e286e303d90eb623a83870e7a0bb21c3c3cb078e195207dd03901f507063c181c102f90c9e358908885eb03449f881232a8e0462070c0110082006410780cb01c2467c06980f923ce41c2070c94712aa252c351832705ea1f1c3e1882d109240ac4ab85d921d225643b080e0866359e41988df286471094191438390b2104c6f98d990fce15cc899437790b2104c6f98df525e63662117cdf3045e37d21b8c475055e126c7fa42d385620b4a1b4c29b1bb50d7e82e8133826609e21a1d58b02310ce668d8278865b18bc194c5fd214d0c8e02e90ee86431cd42c38780862f0abc77e8737213503be07785f90bea29b2183ca3f06d6292213fc0412c2609fa179c4750c462d0c0108501089a18bcb0d962485db11d432784230aad0a0e020801b00420344b93822705f60c9415591de850301048f3832525724fc4215804f087d09fe0208b41273a08a4080826d20f609e621f842a84af2b841c18ae506de2bd211cd58b20a90856069804100fa298482e810084231fe419c86e50eb22c6a0fdc26b257217b20d0d42128b644e20cbcb311686123482e81a72d36062c570818f831e11a4499847f1006202c3f187b50826072c75a418f831e072c3d787b50fc643dc2098fd0831f367442c8eb682d3034c0208c8f020105864c8838706de274441c899a825f5a7c32340cfaa3e030e95c905480fb034c18182fb24e61eec95692b90c8e18ca00cc47500f6044c1588ff51dfa0f2c00c807d08ea0ac477e8ff500f60c82056c2b11fea11d477e8011022601ec1908041079606c435c9547043e086c319832905a501ce80a852a803300448ea84750c462d0c15c850305623fd48dc826b05a60fcc77e83cb0226503c0d1898503521d0c82e8252802307ec00c81030002004414b8f16802301cc231862308ea4a1c061868309d200442e88a150f92033c0c7401180e61bdc00c810300e6030c097801105263bb2008c07308c64a1c31180c328fe12e400c8103002204bc056828302d2058433d868d19462f6c2df85ab069a2a6a0b4c1031cae0854954818304723aca0b0c0c300e6060c23192870c4651fc25c80190206004409780ad0506058421f959308ea118c3119453152e46641bc8aac82c310fc50c412f8572140c10840c380e6030c2319287025e01640cb412f88c64a1c27984f50342033e18b8cb4818701cc37b8019019e030cb018eec818701cc00c80cf02d2004405682832552030c0b0827907fe10fc54f40c3818601cc01e812e82d30a441d440c380e6118c9438011007a030ca45816913c1033e06780728473053c50b42198f224f9cb1b401980e64db400c421188c64a1c23a86830c464e145a18a4b2332175c603420d8e3a18e20d0c463250e01640d08196803301cc37b801883f71bdc03941dd865a47a20e0c66b06a10066000801902ca01cc0ee8506834f280ca53835e8343118c94384f509ee564c85b87cc818705a4061419d83421cf42a84109887e415200cc07308c6))) (q (ReplayFast.packedGroup 6 0x87408b95ee8033039c03e80ed0022006423a80530c460bc41ad812180760fe489e954080fb03b40738011003201f423a82fb0c460bc405e83f880fb03b41e6847501ce014c0e98011007601f42de85a70032169431182f110d603fc0a590cb03d20fe40c48309061a44341a080d3026649cc21382530c5e1dec24684a50e6a0cc40c5819707060a3207fc03b108103b603e801101ce014c076862308ea00ec10f844b087603fc3178329002201f4073805301da188c23a81d305ca00ec10f844b087603fc382945901aa009a07fc2fb05ca11d40e986232b2e191c06a80d128b20c0c37d90eb0e76137a076c07d08ea048431783290022039c029812f0c46169403e85bd034e4fac07681890032460c090907d0c5e41e4093814b06421c1407f8467250d03fe01d845901fd04860d380e700a604bc31180110b4a01f42de93eb01da11d401d8019270a565c882843b04ae048404f40ed88ea014c0e9803b0bee034c03a821d03aa021407681a0834f069c05e80e6838300ec06a837b01fd069e00880e727d604bc0a5847500a6074c01d807d0b7a00642d28623031217dc099864504660684317848d2b16417428e81a704ae0cc2097c01100fa039c23a803b0b7a006409790571082049c2c9832d0022188cacb8169087628cc1e341398f0617843be412f802201f407382f508ea014c0e9803b0b7a169431193eb0fb204bc3178133087628cc081816504660c92099c47500a6074c03a8138825f11d40e99385220a0c9439b86d90ef9046600a80f78082040421f8b4100ba41c4113801d047103ae258811881cf0044073862308ea006407580410162122407d82f1168601f4097801101ce188c23a801901d60104058848901f60bc40f28b4300fa169407b40fb81c6005207bc22701fe00741af40eb81f6039c008813305f603ac07b801100fa16f436c81fe826700640088041016203ec23a8623168601f42de85a5026618bc09c843b01e201f4099862f0032004402080b101f6039c2de85a508ea188c31682070bfa119c00885a500fa16f423a8623168618bc09c81890082052c00c862d040e17f412481cd06625164246848501fe07440f383230e6e228a099c0e708ea188c0e082570266058c21d41338382095c07d80e7026606220e0d5970032004402080b101f6039c23a8623013e048421d8133827e214a090c14b08ea188c5a1801100fa00640998beb0662123410a804123ce03fc0f38121089d04ce00881030082052c23a8623168601f42de8019235e06241c3813d23ce498c198858d091a0704504825281f70164073807d002203ec071864681f7188c23a80110032039c065816308760104058805903c601f4099825701f504ce008804108ea188c5a185bd0b4a18bc31682070bfa119c09980fe81f7040c31184750022006407380cb008202c411981e303d603eca10822701f20d140e040fb802201f431184750032039c065816308760104058805902962d0c2d2848d02660c0c1984015802a5742073c0fb0032004402080b103da039c17d862308ea0bc41fc8b4318bd085606a8a6328b1039e008807d03da088400c80410162085407d838b217a039c24d838106ea265224dc94906d6252a1c5c07d002207b41108019008202c410a80fb08ea188c21d80e7071625244a5836d12b5039e081817d01ce1af20f6c0190022010405884750c462d0c03e85a503da1224113801d06be5a92244c95d067a03e20f6c01100fa006402080b108ea188c5a181ed0c5e0e742fe9458873b0354080837b890618b20f6c01901f607b404f8f0712960dec4a341ed803203ec008807d008202c410a84750c46083c3a4843b146607b210ac4750c462d0c2de85a524e6085207dc623003208cc00880cb08ea2d0c03e85bd00820e7407d832305f621020f6c1ed020605f4073c66901cd08b611687610eae277a22cc48d01e20cc2067c05d019d113e3bf87830e6e456a1c4cf5102be36e21bcc03324750dce1b9838915ba0de4574423388ea08ca21dca03294e41da213c6230b1a1ca439a80a505d910962128b530ec22c52212c75d0eb61d6458943bf8e9a1d6c58b437394ae28ec1b98a3686ff109c4fd4361957a1d2c55d43079ce6400c3b88dfa860713c4b0d41d38d8e27fa0b0c87524c21df203ec16108ea188c03e8053070e3c4203ec161002201f423a8623168601042d281d305ca0c0c17d80e30c6620e4183804103125ae4b4d435b808211d45a1830683a7004402084750c462d0c0b0830703a503c61ad836f01e10d6e4c4837b13290c1e5df968c83a70044020816100a601f423a86231686062406985f7115a479c0d0830703a50ce619c8aed16050ce619c837f06e62bca19ccadf06da2b8a0e9c189115a034c23a86231686169482e81a703a50c1e03e81890022058445684750c462d0c0d195ef04510b9e173810282c311d4311823302c10a063ab89ba845b26a43a789aa83ff10fc4d641d5870e2d0cb4d835b034d074eb4d91af0d624f620b0c0110032074c03e84750c462d0c2d2816103aa0c0c17d80e301ee03ac95c822d031218cc0ff833b050107fe0ff8a2114a619520ffc651089e07fa140c4750c462d0c00885a503d6495c13c92cf096218cc2598691087e1c148798b2f163e133c4fe422d86065bd4b4d41d5802200640e984750c46) (q (ReplayFast.packedGroup 6 0x441423a81d300b602b2061c3771e9d02b6008803f00320be4138905700bb04ac1a4405b8efe113c37a82e306c900fe0568011003200fc02d843f00ba030a0e8c623168618cc38e87bc81870a1ca7840ad803200fca1480c30b26004400c803f00b60c34a94907109ad00fe02d803f002200640f680110186016c01f801908ea188c31781e9168602b417881f303a207fa0f9c01901860f9c1f48592815b11d43118b430022006402d81e90c5e1134061803f015a07440f981ffa57209e20f9c3870e7a155a0e8c4750c462d0c008853d095a074432a945907820c0a056c62f08c6016c008801905f207cc06580ad2a32214a056c01100320be402d830d0c5e07cc0ff813921d2005421f85bd141202b4a0841ff83e6164c06141fb934a26a4264893883e70064317801105f205dc1d340c38c46030c31a80110032030c02d803f03db07a400881d588ea188c5a18318833b13bc51840f9867a54a2061c05b0022006406181e9007e445c22685a508ea188c319871d0e1a1a44256854f070e067407c94f0833b00fc23a91170022006402d81e9018618cc38e85a50e1a1a44256819c83a312cc10b41a5a12a4184114419d85f24e7413c410f9c1a431c7ef40f7857a260a061c0110032016c0f4803f222e113423a86230b7a18bc06182f1091203dc32b854f0a9a042439c801528b2122c21f952b047103de31184750022006402d81e905e216f401f84b32b1612b421f945900ba0c0c845838f067e09da061c46300b6030c065862f002200640f4803f222e113423a862301ee195c2a7854d070e1ce4b69810985f2087c11281f281ef004431184ad087e516418186f50efe415c55581ab058a268a061c0110032016c0f4803f222e113423a80b10e7a1ce4a2c84ad0cae153c0cd832507ce0064008803f00b607a4058873d222e1ce4a2c84ad0cae11d4226854f03360c9417c93c30c5e5b42058c44d2481016e01f80110b4a188c15c85030212004401f82b90a06016c23a8623168600642d280b1285218ccaa9871d0e1a1a4425685930ee610fc06140b1807e016c00c862f016203dc1f6859281ef0dc423a862316860ae4281801105060742058c2b90a06004423a843f01ee3bf4b888221016103de1f584750c462d0c15780f703d60e9c25082f9055503de16d94270446087407b405b807e188c15c85030022169402d8109a48a01fe2de850080b7004400c803f0572140c1b884750c462d0c2d2805b0c66554c38e870d25721a44256810880b7004400c803f0572140c1b884750c462d0c2d285bd021e0f940ce805b00fe1ce434880db095a07ec514864d05a901fe5a18a21034a25aa02dc011007e006415c850300b610fc03f419d8572140c16696bb1fe9043e00882b90a060dc422684750c462d0c16981d104460874b93810f022e153a02dc44d08ea188c5a185a500b618ccaa9871d0e1a1a4425686570a9e06748a3405b8c5e567201fc01900b607540088019007e169423a862305721b2492293850a062d0c2de804107320e5c1ce869083ab075400c805b807e07b40ff82070e1a016c27c407380e640247694207807e4e120ffc03f250d07b600880190b4a188c943959309ea13dc0f4927328b208320f4c2e906120c54143912283cb15b42af8eca83c7160471885691da9075600884750c462d0c15c8503007e491400c86c928b203540e8c4750c462d0c15c850300220dc40fd82d281c3199407041c1a12a434411441a78aea15a414a8dfc832f0c9c097c3071f9d046608c855f0aea3da208ccf710ad23d9a082c72f0e6e516495c802701b2121c26f407180e215acafb40fb934e1d5c4e940b187d60e7c1e286f5016103de23a82af05564ae408b842a819f1d7c3aa89de81630fac133406dacde0e7a01fc01900da05dc00882fd0082169423a8623168600fc38e870d0c5e53c4ad4939d0d2204242408a0d099900fe21f8011003218cc23a8623168601b40bb803f05fa010402e807f0162033c17884892246007421580f728420cfc086832481ef11d400880190c4600fc03681770c6601fc02080b1019e1224891801d085616f4ac540ed820a2742067c01900da05dc008803f0c6601fc02e82fd08ea0e7c067889521d241c4076801b01aa2fd2076c01108ea188c2f6858d0f06423c1bf864e819f0064008846300da05dc01f863300fe032c23a80fb2246007421580ad021a10b2056c5bd0082118cac5859c80ff017400885bd08ea188c5a1804108c60ae41b88503050607ec891801d08560b4c1f280cf064a04341a1859c80db004400c807f007e01b203fc01900220bf423a871d0c5e042c13f802101ed01b623a86230032004417e954b0c660e9c2de80ad0912046201fc2e32a7e10fc83d94108033006401f801120d227bc231944b270a11d402981d3250e17f403a9459043e0704242807f20a900fe00880ed003200fc03684630022564c94384750c4618dc2fe945900b712143e8403f802203b42de801908c6169423a862305724e142818b430bfa1a4485380d5007e0bec3238317257100fe00885bd08c611d49c285fd0572140c2d2862316861a44943848504f211d43118b43007e41a400e805b044e5c9c16587371df903b6a25801881cf28240299079010901d623a805303a600ec03a802707364a1a03ec47500a6074c01d808b20aa) (ReplayFast.packedGroup 6 0x59428182951769014e23a85d1142a1ba431187c9168616e42d2805311c61cd4118860f24fa1a9c95f88670d21014e23a86230ba21f2450a8b430b72443c2d2938308161a743b59671075e09cc11884b11451006600b94370021005e00880190c8a005a01fc5631ea5005e23a801900a6074c008801708be1694311919923b213ac27494590c61006600c92d7002d006600c80110b7a005c2d2805d00da01d401f91b680eb16a400b406d8022005c02e845f0b4a11d431182b9270a140c8cc405d88ea188c5a1403f812a06f4281401995ce005e00884750c46006401f8017285201b403b81a500ba03e4a78826d00e9017600894290b2600ecad4847500a6074c2d2807d0e7a017403c8691095a524203cc2ff0e3a0e7c1e1807880fb01f45c380112852164c042827104da00ecad482bf08ea014c0e985a5064a12cc21580830c661c74386869109de0364969848d05fa03fc0a58617010e06ac16281fa810f037c2bd90c70afe366203ec011010a09c401d95a9057e11d402981d300fa020419284b320a90216a78801080ef01b40088019002e50a401f858f00e601dc07c808529e209b43b1840113060ee4145899a810b188c0088019002e01dc04380f9285201b401f8475057653c41368085077a44aa043d29f07322f8a03bc07700fb188c119407780ee004400c8017285201b4039858f007e00ecad482bf08ea014c0e985a50c7a01f413695ef010a2e1c043842b010618cc38e870d2a2e1a4406c80eb0d72086c3e6848b091a2aac17180ff0356052c0cb408780a600ec107810d022a021c2118a53139a273c4e58983046e17a434a85ca810b004401d95a908ea014c0e995ef0b4a020482a84b103a101f60088019002e53c203bc0110032005ca1481a480db004401f8019002e144a02ec6230e1a0d5c181405b834e0a541174017807e005c02d80110c8a075202dc05b002200fc00b8019175e11d4311805d00da09b4138807585e21002036c05d08ea188c178806c80e701cc0f181e52e5e3b32036c011003200fc01d96cf002e2ebc2de805d0d1e016c2c7847500a6074c0648a6708020cfc943806d28b2121424186cc80db1a1c82e93fc80bb006400b803f00ba004410e80752709017600c8017175e00fc31190570466004401d805d2d9e11d402981d30c4601b4386951728b2288419280d90d2e191c241945a80db01b4008405d85f2017203ac70d00e901b601d85a50b7a04cc17e839f06ca1be4943405b8022006400b803f0c4618dc386805b043a01d202dc019002202b401f4021a11e5cb200bc0110b7a11d401f805303a600ec00c8623089a18bc882802100b6005c39485930e6a288403686d902720bc433f807d25ba0bb2036c021007e016c0088019089a18bc01d8053220a005c2c985bd06160fa409c80e7068e109c03e40178b7a11d402981d30076169431181bb20ae01b403b82f1002e07d40f08087010a0bb42f695ef0e72173203bc47500a6074c01d8077044217b41cf83a703ce075c0f5808705da0eb442f908680ef11d402981d3007601dc0448085075a076c81d82ed0a7a195a03bc47500a6074c01d81eb03e2077c1d383a301160bb43239087075a14f406c84de80db09c417c83e7025a0d2202dc03f004218bc00885bd003211d4311805b00da1b6403b82f1019243ec2004077802200ec02991050c5e113423a81d30c4601dc05882210bda0e7c06a80d128b20d5caf740b188ea014c0e9803b011202141d6951d0966508a03bc44d08ea0044311862b0e725164256865725ba153a036c011003200fc010805b0a4e00ec02991050c5e118c22685bd0b4e11d40e985a50c460c34185827128ca0be400a806d079a0f941f4833f010a02c4315873928b20d9425682f3074a153c246814b031601dc06180cd221221646c682432602380a066c3831f9d030e2bd838301bd01de23180770356043c334812e80ef118c2d380770cce19ac1c18fca80ef118c2d3807707063d3a03bc4630cca01dc3ef8f550ee23902058c1a907ad01b61cf83a7034205acb37405b8076014c882844d08ea074c0dd85790162415c39c9459095a195c2a7903b0212066caf7832507ce0d22010c01900b600840df858c804300442de806d007e1b64311847500b60bc41e6803b00a644143178463089a169c0e980c3019210043bd81050e5e0084104821f28b20c94258848b091a0bd4027814b0316033459883771d66159c7e440cd831e0ddc7598fc71f92205491e40c980f600fa061c0110b7a01b400c803f0db2188c23a805b05e200ec02991050c5e074c06483ef21e6005c066807d04c20874af780810d72294c07680f70355005e092801727d640ea036c05b0c5e118c00885a7007e0064138946505f20f941a083e907ce0cfc2c790f305c65934a10814b091a4174381806d032e06aa036c36101c20b0c061405b8022006402d858b137a163202dc0110b7a016c00c803f0db200ec02991050c5e11d40e986230f0601b411085ed073e423c32a80d1259d01b600885bd00b6006401f86d90c5e1e0c01d8053220a11d40e9862300da0bf409193eb073e0c9484794a680db004400c862304660bf4171912300da5082056c1270199016e317803f00a6004400c82f9074e016c2c681eb2cb5016e008803f003218bc17c839f06160c34187803b00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x324201dc0570c46005c00f87890002099400c862f002201042d387050e2e1c5423e8c1114b210e4036870f0075016e61d86691911015e000801704ca006400f80530e2e020a029c0110002005c1328019003e188c029876b00ae493c3278efd0b420b248e24057803e014c000801704ca00643b5862308fa2962029c0110002005c132801f0c46014c9278b4310860ac4169826b144e0104102405189ba00cc2ae815f247500ee52380511552516406a8098803f007c000801704ca0064008805700ba00ec03c80110002005c132801900ba00ec02d405d8022000400b82650032007c02b808500ba01ae23e862305e22d0cb46807680bb005c000826500320214008805b803e015c23e892f0c4610e403a8489275d015e23e862302260ac41788b430c0e1b9c32a82cf270608a401dc6230b6a16f43178500803f007c045944a803f007c0458001002e099400c801100ae016c01d807f00ba01ac03e826104e20134ae0807f007611e43118b432bde4b742108b95010225942d0864d022e1f342ab407d95821684115405b80ae000400b843900ea0044000801704ca0064045801f00fe11e43118b43275e259444a895d047e42e4779868b0f9a4e7403e80cb00b6268a03ec4792ce6193403e407fa12a4234114405b936e5c8c03f4057803e11e43118b430022000400b8265056225fc169823f0b3e09ac210401f8c46022c04a808b25ae11f4000801704ca00443118057003e021c2c7401f80ae007c000801704ca006402d805d211a11f4000801704ca00443118b432d1a027c55540578002005c132801900b6017400f908d12ba4e0c2c5805680e706ac14a8df080af10e402b8b2f161e1d4c0e1405b8002005c1328019003e423404580110c460ae4136924f0872044c158858f00e62b3c32a8b2f16562c3c847809b06d62be202bc05b0231007e169808b0002005c13280190022188c04a801f08fa2d0c04f8a211dfa193c02b85de813f4e0c1e583c916bd02562318634803f0b4c0458001002e09940088623012a11f45a1968d0872007a04ac001002e0994a5680188117000400b82650032004431185b50b7a18bc2808001002e099400c80858c5e188c23e86970742296203fc7611ff5006e06a94588033005c311801908f2006c39a8a590c65006e9c2801b0c6501e602692a32b8201de1ff80f90801006e00880770036006400b80790d861cf439c9459019201fc9518401067e021203fc07b00ef188c03b863100ee01fc00c40778c66118c00b843d00361b6c000808b00ee017406589b90eb226da03bc08b0022006400b80790e721b0ca2c8479003601dc39e844d087a1b6c0008095061a014403a4095833e11e462f8a2703ea5b7c967408b8022005c00c801b00f21cf4089897f21260c3428683fc80ff004431185b500fd01de31184890592097c94486328037006423c80170022188c00d87350efe1df452c8a210c9e160c19d85df0cee313c5048a072801006e00d8632803f4ebc03a401b802e10d400c801b009a570434192a3002201ec01d8479002e00043118b4314b21ce402e94590192022c03b820927d60acc34f801e80ef415c2c9805100ee109200dc017087a006a044c0611d7d006e00d863280fb067cb3340759ff601ae0448f60803700442de85b50032005c23c80010c462d0c2808a5905d60674231873928b2014c03a819f00d608840a4865300fa4d2c00d89b306ca0e7c12b809e80fb028c06a85ec80eb017406589a30eba26e2035c6230022006402984791686005c52c873928b206741758001033e01ac03a82fb18bd01d600b862305d62d0c00882fb0142289a035c01513660d941cf825700e9014e00b807c803b5a247a0401980a6005c0088623149618cc9c2959729ea118c03c8b4305d61cbca2c8095016200ec064801900d65a341fc830d066a424c00a82270ca600745098121014a46bcaf0406b8022014c31993850c4653d45a1801705d601e439794590162032406180110c4653d45a1968d0161006600880530c664e1431194f51686005c17580790e5e516405880c908c6169c5258001015a1dbc1f4843500764ec400c806b00a100667f38ded1fda3fcc00c8fc0819300ec138821d03b257ba056c017015a030e21a8011016200ec0298633149601340458139002216f450440b1812a005c9c284630002020c0008017012a014c31985a71496188c0368439270a01e423194f501621dbc24483ef019628b2058c017087202549c284630c66169c00080ad0196268c1628f5b1e9a3d7c69287b91d2502b602989bd00210286051869b259d025600880530c4653d45a18633002e4e1403c872f28b20bac23195971496044c04a8a03015a0b4c1f982b112fe308c513909301420c7c0d880db00822262056c01104460874b9382210d72036408391af16810256319801707da01f6169814912fd014e000801700a6017403e80898cce19ac7f3408796865a32041c08302fa0a546e54085886a00ec9d8808b066a45c2041c293053636ea03ecf5b06663d8203cc6230892296203bcfe70aea3fb203ac2e71f31015e15a805680db3f9c6a98fed1fe625147e0405d87aa3faa029c07b29ea005c311863314b20bac3a18687270a117c21c858b20ae417487984b5163e2cbc2608b24803300cca7f40178022005ca26801900a6) (q (ReplayFast.packedGroup 6 0x27c3a4847f0f72200c2d39131015a118c05d924f0c920254ad696b301f502b67008a5d1ba9028605086f707bd028623485690e9200bc3dc85a70c6642bc44480bb276a0e6407d409fa74a368204dc65f1bc64e947ab406f9f0a3504028c1592319004602884690ad2005c3a480010cbe01bc04f8e9d0022028404d817c8143000439094370141027e32f84690ad2000404f8033014611a42b48001015a026e0ac809a815b001422f8f9b063a11dc4c980a58c2a394a051d6f929dd027e23f8803013e0712037c65f0cca014422f801700de1d240008ebb1eae32047ee807b000a35247e1899308ee397c30a845f0e4253bc0b988f10cdd027e3908446810b1e5c9d340518cbe005c0008051006602147ba8e9d02b62e72042c4690ad200040428077013743749d340858cca0004042809b202e0a6493f8f30813700cc33640859dc249fc14c8e8a80a311a475d8f571faa01ec9b38d48803f026c8034017802e014400f92a91be9007e00f80838536073200fc001200e026c0bd8df51942327c00f95b680a3005c00080510106197c9548e068107073432f809100b9014600b800102f6021433580170002197c0418f7b2afa006614c8f36802f005c3308051002e0064051809f014a01ec9ab883d19aa379c6318d82813f014404f801881471964281809f014a03044ec93572afe37da04fd5030e9200040bd806b0e4236f400894370621006602880170032027c0528659014655f408192a90469027e02895030033006400b86590a0601440bd809f177237cc6de8df7003e01ec06093c51b563354abf82a9055a00b4722924b0fc24a3c927409f8032140c0288017013e02b47b380b19c8a2ca2056d57d2dc203049e282ad055255fcabe8e4505321f8460d924b028a257a04fc659194a027a052d2a91b79028e9548df6813f19643a480010022007c1c6401980a200047a780192afa3c2c04f810305364aa46ed409f82f64c1a039c0c12afe2762028c65f002d006e0028f4c802f000400b8051003601cc794829d020501ce00b80510036040c0008bf92341006e0288001002e006c1488f28803701440008099003601ca04cc001195201f2039c05100023f3400b900109ba0004800800102f637e415c8749002216e4a1b87cd0dfa00cc91d815524da39c2028c66b002f000428180171eda01440818073052e3ca2039c1030002530c14d8df880a30004654817b0bba007e06093c5055a0aa41f582db284e5c9c9258055249e53d42f6870d0b99005e000801f002e01440398299014501ce000935700e60a5c6ea4073841e00047824051803e005c000807300a23bd441880ac80a311a42b4800126ae01446d9957d0cca382a028c07b0002014468e957d0cca35c2028c0330182117c3a4847f1006201478287e30f1e0714324957d12be1c6c2d381c1249e467404c822c802f0004028820f002e027c0be82a301474aa46e2409f813e00d495480a4813f01ec2348569013e0a8c69e4017802e4aa46f14051800201cc0518f7502fa3bd402880ad97f23712028c6ff00a1028e05192a907be00bc052ce011baa1bfc4e140a380f611a42b4959f013f001423f88030f2e4634ac88c7505363e6a00fc001003e01ac04f40a185323bd204fc001189a01f200fc001013e007c0bd82991b89007e3a4800101820fac9e294ab01820b6c3a4822d20be007a04fc5030002027c050817b1b8a00cca9a8f748143000433280c101423cc41a7840d2afe276478f40a18182509cabe89d9202e10347fc409f800201ce7ab8f132afa01ca04dc6611ed1022e32f866b1ef5021632f8e068107199444840738cca3f72035c7490e42527c0bf83eb2b321cfc93e8210802f3c4c1518f8e8023004400b8f6b0cc2402a031c02b0066350a02ec29b1c0d006e800855f200d00667e586591f99005e32c86671ed9004633583330cbe3dfa000c011002e006400085b9289a099403180730032005c00082650022018ca2680830c460064010808b002e0004132847d1686211c00882630b6616e402e81d1003601ac2268084811711f415a8868810b06b425784d080d716e419282312a51006e008801900ba11342dc85b3002e0004132847d03a250dc01086231686098c951819f086e006c7b7860d04e601ac39e864d084101ae23e8efd0aae0ad42578a2480430064008801700020994031944d0b7201cc00c862308fa00841788011002e000413280630b7201ac04283fb067a0d040454099815e078404a4085802e00041328019002216e401080630c4611f41788b4301f2100404281ef0d49008600c8011002e00041328063289a16e40108073a852020a010c0190022005c000826500c65134041809b013200640088017000209944238063289a00842c58aab00e50086010809e8137006404c80110b72006a04cc011286e006204ac0cf13a61d3c4e7408b886e3dba043d5932859021623e8c5e804b0244012407f85de0d62011c091004501f64f685f080f31184ab940778b62563203ad057034901b63ae83be80bb16e4922405b88f6147202bc04d036d014e2da8532807715bc540401f8502268a00dd27d208209cc11440198002005c1328019003e1c5c311801b012a014c041401b80a6000400b82650032007c382801100ae00ec0a4805b20d2188c23e86530036028c2f6405b80b6) (ReplayFast.packedGroup 6 0xfc027805703560ea46de8dc51742563c045888d1b7d022e6e0856307520234981808b1b75015e027803f0042031402b816502f2198c5e480af92f6383a02bc03f0042031402b884a8117110c0614057807e0084062808b007e0314027802102ca049c05e953d2326015c30485630cc6013405e8bc91c0236cc4bb84dd092a00d4057943f0dfa1152062c04f007e049c02b83b4809f00fc010804f1b7a370c32d8dc4809f013c01080c9019a29e2045c6631c0d013e01f80211bf219746fb403f8042013c0b280c5011a20d414a81ab011600fc61b8f531eae3d3422184a9018622347a840c3880e13749ea87ef103e106c3218530811705940458589088a05fc418408b81163dc42b784950ee2030c71f408b82ca02342b1808b1eba12543b880c31c71022e2b18165009a02f4093953d23261824134808b0886035462180ce81ab101426e955c81173dd4626849501161dc472140d1800a58f2067c9772a45023602680bd0866564c04640c58042031406780cd0355033e0278021015a0084062804f016229e2062c04f0042033c06281aa819f0084064c0c514f102c62c4971a8117049c01c808a815b198c0e7408b8c965bf40ca81911de5013e010804f03560ea461f8f4f1eda3da40588f67019a25ec0bf9502809f02b4045804d017a00e4093953d232605e4b9486010866182425a9347195a25dc0fb804f076646d2045c0ad0116327c65080bd024e54f48c9860912ee0322045c0ad019e013405e812723f6022a067c0ad009a02f401c81272a7a464c30084330c1203240c58977193a124464440c9809a548a056c0c9004202b4066c5890e2a3ddc02680bd0072049ca9e919302f24724300843516de4d1c0fc83e307ea11dc2a391e1145103260568021018b013405e8039024e54f48c98601086a564c23b938f10a62a8c11d81991de6441c9cb945501fa01b4627902d0861030e0c9864a815b008453b40ab800a36ea051c6c5085d0286ac98c6e813f03cc1d3409d84ea237a04cc46d2321022e1488f0a8107016423b93cf2cf659748f3406da1d657740804063893e127435d405d806e10cc05b8844803f3a2c798815b1b65004602e80110002007c02e80010022022a02ec06326da004403680110002020c0e6865f00b9020e000801100c6197c65e807c80c74e94008806300db37d40418001200e01b432c900480db49fcadb406380c60044000806c810b100c8914063802e0044000806280db197c7ed8e070cf2404a031cedd0cbe3b32008c06326da02140368063013a004400b8099013e02840818661060902860559716813f004400b809d00c601b404280990c3a11c439384050ada027c3308e3a81331d240008f6d194e32a46fc80991ce254cc22f8721054e05cca4f863311e21ad494a4099ad2a4284a09406d80c64db403180170022027404280a1000201b4081809908be028cb0e80c48147117c3a480010e4e01b408183d30ada0564b1a85910c922c5c5358a8b027e0e54582836f15dd028603680010206026439383d308be15b43a480ab000219240818b17282a2a2c0c6829b1b0502661e9856d1bf205649d3879b0f6656cc0c5818d2d4501b63a480010ada0264393859100d9027e271818d06f901b622f87490c921c84acb94ef0a362d5c35a875900da57545aa408580c64db40088063010a0da4081408598e601f2031c09d0ada004400b87490002163c042810307a6018c04f83ff0146057437f80a122762c542318813103642bc07487ed0f6a2c5c55587270d4e1c8c2fe846508ee3fa40568d5f016e58dca458e70815b4eb429782dc814740043308f6681430f4c2b6874909ba1bfc58a90af162e1c9c0508df8813f4e94031809d0022021408183d3013e37cc0ac807b1ab24e9c3cd87b3227d027e04f840502ba1bfc05f409f8ada00048008df909ba057437f837880c7027400880850206005c00080a300c6118c31f82971e15021637b8011013a005c04f800101461d242c780ad08e21c9c2b686611ece36f426e815b0002021440f85310a6a128c0c5818d1c7605aca608a0e815b15b400090011eda137437b8df902b602849e486fd0f361eccb4a824b1ce2062cacb96d881473d3c3308fcc813f1bdc04f809d0022028c03d80ad1be620dc66a40ad8cb202b47ff829924fe3c8a056ce452bd1028e000856d200237e426e803302b601ec6af936524761e6c37e875d0f66565c0e5818b031a5b6473840a1806650d204fc017013a004437b806380023f1c3a4858f1bb6056c26e8fcd08e21c9c2b687490c3a01ec6a1806326ca48ec3ca875d0f0a248c3a288ec813b005c0088eb3013a4db404e809f2a06366204fcbff00f902760008ed1013a198474a409d80023b4403d8d01106e3b2a04dd593192900463358010812b1f3c22e40118136004400b80010cbe027c04a936d1b89025632f845f0ad21d2400080a1014602ec324861328ba02740098171012a145c31994f5015e505416d90b30421025605d945d00261d243248749012a03ec1a094a325be0ff2051c00107be00bc3dc80a30b4e375410c970f1b1502869b68da0813f4db46f1409b802e1d242c780110ad2000432f809b013e3dd46e28e9d08c61bdc0be83ff0f261bfc58a90af15561a9c39185fd08ee00147b1409f8cbe027c05080ad274a0f7a056c56908d2))) (q (ReplayFast.packedGroup 6 0x1acc3f18415091a49fc02094fb07c2007438286e91c06164c00892dd0aa5007602c80412d1211dc348801d1a7212c45058d07031101be6d68e010036366c235802f2806200c3f184170b4e197c701942900dd015e0d480571fea49ac319406f852e373a00dc46b000a37a420281b3299a18740378801003611fa08cd1e91c0d038623594e280df366ca668c751bfa315c6c2400780de001c7a8936d000201bc7ab869301c201bc0038f510b720464a77817c823301bc14d8db881c301bc774852d00df01bc070800726da3512070c06f000e35140008d4901c2589a086c285087e0464a0840f9a99a0312070cd4901c23444a1b87150eed038614c8cd081af04bca7740cd8daa336a023c4e3008d01be9d2806e8143018400287a905bd01be00080070a060384086806f014200140668fc28143035c00280a1087e06e4a0881192b8e0a640208f1281af03e423b8005014210fc0dc941108be046409287210656049c276817301ae51c2093c46b2806200c3cb918d029a196c72e4125887e571c02091868233117c23b84e708ba189424c8ff50c2203fa07cc005024e031621f812480df03840868005014203e40628fc300c211ac002940310061e5c03e806e818b038408680f902323aec00280a1018a209403e8136818b0014050812f29de031208cc0e1021a03e400280a10266004408c807d08d604de8c385b90f9a04da08cc299023104ce23580050142139c09794ef026604dea018803230e1e5c319826f231a49ec0a5814d02b24ab4723413385363a82097c47700b2593c33740f9800a049c05080731f7e55f403e856300223e1407c8fc482570a6c0184127a99a048c14d8f84821b3f540868fd508d6049c09580111fae3ad47ea846b0b1a500c4018797231a052c0ac8f8907da1c5c096c0c90efd04ae75a940310061e5c8c6814b00d20912093c00500e63ef2070cddd175a01f40708d951bc6049c6ef85e31bb2117c23b846b0256500a023c56b031a053c023412b9b92200c3d296370c2a35fa093c5e31bb2117c23b8bad09ce117432f86731bc903866f180e1257904964ec81b928220c3c186928c81c32eb4abe807d01c2369a07cc71501f1048e0bf83eb0b0a2022090c58907ee0164a6689d92b121b4492c41199d7a042473f4117a8b24c32089c5890709043e2c4897b07ee5a72086c65b1fa5042638a9436820f196c7f64105800a55f414c8f1881ff139c256853f0c161c6c28d40d98532036207dc65b1dad028e36380a281f30fdc2c4877f0f064954a50833881d703ac32d957681d7004470640c9a4aa530438b83a28037158c87e400b80b211dc429938f279e2a8c0d1813d0ea1001e0058d23000e002c00d40078002002c7ab846b0ade032407c8e91267a200c40591310f4a1ed407594db1c6e13840a8883b0a12000c09d836d066d000e001800726d103ae0058f5708d6032407c8e91267a202c3da85031ea614dc71b80eb0316459c0ae833681d700f47fa95b5078203aa07cc47700b2140c05c9431271e2a8c01e80ea8193002c27d85031b724d9c9e68e9110061e5c8c68b93071238dc0be867d019221f207bcbe9004d03c60ae81570b7503b6b3d843081d70c6c23b80592b260adc1868247086243ac35540e7832649b48f8867c81bb00146aa40d98cb60d3a063c47b033e54bc04b82ad2a290216002864080cf052c0a880691b15011e08f81c7008b1ebc3d887a50f1e3e8409b403180220d42005d3a5001500b606387a68017140c042803101b211ac6688da7005a2e9c5d580051bb24af406e856f279a200c402878f299a365408f936900ce001c0058047008a09540738d7f28c20382073c7a522620544a2495c3265a470c1708497091e186430d867081bb0374070c2971b9103760028dd909f600440398de507da1c5ca14858d0f0618142fd81b881b300c40008de281ab0d548774031810a03546888031000a35040008d4908d603649988cfc81b3030463a885319d2062c0aa89630c3a465a06ac08501b2037406a80d881bb001416c846b27ae2e4c14c8e7f18ea38a206cc00105323c4a042c0850a06001406c8dd91b9201040008de308d603746ca815d01c209bc21485b9286e0bec1f086fd01ce200c4009131238e53a46bf8ddf010e49ac93140e7971e378a070d2bd1bc503766e480c113b231d442983f105f60d7407840d9aa1a037406a80d881bf0ab40a140dd81b20374abe846b1d42057ca6540dd81b2001406680d90656036e06089d907e248fa06cc001018b0a6c7c74085810a00046f1927f2579021628180c5010a035493f962681ab11ac9b34085810a00046a44085a4fe0314002936700023f0c4129571010a0a12064c0412a7e034c171835523ce1a0487740c5818a032493f832a819f112c2018284819356741f580c12e5a1bbc06496e7000a033632d8fc08193030463a94a9271d031600280c500023aea062c0a12b3a0fac06080c52e5a0b4437794a9271e3f0a061d6fb0185031663a8193204a3f0a061d4370b7209bc1c940bd85fa54fc0b580bd1472313c93983550e3a0e9205ec2fd02d1023602681a924c617dc4328b76811711ec0268463016e4be48ac888f056e45748c9824101b9015e279956e8043125451e401780424a8c00b404f8cb63d547d78f7280434a8c010403f82360272010d1ff0042) (q (ReplayFast.packedGroup 6 0x4aa400dc019000e006c011806f1b7e37046c88791000220047228dc480df006400d8023000e01bc74b8f710f721e442d3880301b21e5c9d38159110101be0008071018a4d9c23f8e9d04f63a62011c0190036032c00380231b7e0064003802f000201ca011c06f00023dd42358e97005e4da4a01804310065b343cb8023274d01be0178f4907a1006e03780190036036600881aa80df006400d81ab00de197c0008dc480df0064003806f0032006c0d580010cbe3dd2037d4e3000201ba00dc019000e006c00080c5005e01dc41894e31ee24fe440187e32e8a105a062c46b08d23dea00dc0010032001c017801b00ef01cc6df401b8036006403b89bd10c101de0008019000e00bc9d5806f88d64d448b181551c85006e00c817d0002001c017806f003601ceb368dc480df00644188dbe8037057c01d401980364d5400d8007005e140c000845f00de01cc0028019106a01dc2d1847f10061e5c3f18415082e12342d380c5274e504c0ac94ef255e3922062c005002237c203bc001106a001420280851bd637bc3dc87910c3a169c40095592e1e360200cc07300de000423b80770032031406c8461014a004406f40a588be000423f8803038a1e5c39093a72826056405240d98cbe00bc06c88030f22196c80f40d98f2e1f8c9d3841702b2169ca778350818b564c008800101be06cc22f85912806200c87a845b27ca18d200cc001010a11ac234801905325a0c79b4019810a11ac000871508d250dc00c407780de01cc000958f080a004403b88511c12383c23f87b90c3a20042d395592e1e363203bc0012b1e00bc2be847f10061f8c20b85a72c1101ce037807300c201dc00280b10022326403e812a80ef01bc03980610002012c03b80ea818705e406093bd23ae493203bc0c10e2a16241fb87830b1205e4b459495207d012eabe8011009636d45e6807d150901ce037800100ee01cc06180c501b23b843328ee481b30004037807700e6030c06280110cb63b8a061c00101860362039c0db00e61644b9a812a81bf11ac234902081b7000409080d9810a11ac2348edc810b1c54b5b971a80ef01bc03b8084818700040624085800203141d5407780de004403b80731b4501de000958f005e10140908d9d1b42158c30e847f100620043f1955b0a221052037c077016a030c06c84390002117c23d84e708ba18942ed95d7000a189c01795370afa01bc2088075010a1e643cb87e51006105c23f85a708d625947fc4085a74e504c0ac8e4880df0014037846b010a05d423f40d980ee030caeb80b5086e54dc002800101b2169c42c814d1cce197c73440d9800a53bc27f83b704de53aa061c005000202d46f78bb108be11ec273845d0c222dfc32f8df080ef139c22f8001016a018406090f904ba161403b8b95218a146c1568b7f210502d6ac9810d025e564c22f847b09ce11743088d39261902868f6828e8027139c06090f9033e53342c28cc302f201dc5ca934b022207f48628013114a040203bc0c12a5d012e0bc810e80374e9400d401d80b211dc429842d022a17cc35c401b8002001c01785030036007405080e1016a036402580c30296056c03b8edd053247a474596f31005030e9d388590f361e5c2d39051100647a40618edc81b3018442e815b26ca4d9c42c879b0882169c82894fd0a11012e1428403009600bc27287990f361e5c3f290511006105c2d380d90216310477084091d15036601784e50f321f9420b85a70f2e200c3cd905100ee111c061c5772a9902d60708005005e030c05a88352755030ea66935122c6055473340b581f2028601780e1014202d4030885d02b64d9c42c84410b4e53f491d40b581c2028401780b50022487c9d393c900ee3b74772974529fd02d607080a1016a012ea308077009502d6017921f09c90286002957d00e601be14c8f1e80971ab402b401d800a00bc03780a11fde3b6405a90170186169c2d58f31003a404c3c8880305361e5c3f1804b1f59007602c801c818721643dc814b029a404c0348e78816b041414d927f1f590286037800501b2041c00282991e3216e405080111fe250a414d8f94814316e4137927b22e6493c05080c30352037c05a40a188d6028206cc06f005e036c06c813301f6049c09885a710061e5c3f193a7029604dcb0a814b01a65bda09bc14b2c2a467a099c0fb024e169c14c829b02663bfa098c65b0f224042093c65b0f72404206cc0db00de0a14201812701b255c48e241278b4e416432d88591fea06a411e40db88d601bc06d812708d62cc423f88030f2e4e9c0a585b90f9a50dc93f9561233d049e008802f166211fc40188050f2e1f8c3c793a7082e169c09381592dfe221a093ce851db60a8ca148ea681b7049c2dc813101b6030c02b40db88d649fc06d4131a4fe0a6c75341278a4e049c09881a905320a6c3444127add6049c09985a703922162099c3670532197c443412788d6036e8cf82de80df00140378fef01b6041614c8f3080df00140138105020d009ea6680730189006e003802f0a06006c01380e11b4201bc017812580ce00ea013c503000e006c002802f004e37bca66806fab1e4eaa013c503000e038400dce010cb6006a00ed571050a49ec2018041004d006e700801b1b3600146f4847708d62ef40178dff00de500c3ef826f085250dc40187cd24f6) (ReplayFast.packedGroup 6 0x354432f95d71aad008e33180268037004c37b801a8013198c004401b8032000c0009585008d006600c86f70032131c000800300360064679936d003600040018d3d0926359a009c6630025006e331807100330004001801b19ba0a5400c401b8cc60062001c0230dee009400d8003000a00041498f9a8047006c001802d000a0004b06401b80361bdc011801b00b211dcac9802500d600b400182b90002381c03780cb1b424e3c3c888030fc6511c18d848d054e10b2037c17f02ca0004334866b015e382a011c06b00361c84ac9802500060ae40b280012a12008c0c385830cd619a4811812f0c65008e00080228037006c9b6806a8047032c011401b80de00b4012800100d6000c334866b0fbe383c92f959300d6000c15c81650002010400d861101962dfc041406f805a00940008dd500060a746d9406b805a0004035802500f20094035802d000601bc039406b80060004012806b05263eb203cc6f71c0101ce016802f0002538c37b8da1024a563a037c17b005e0004334866b1c16383c1f78717286e36cc9d5803b1f3e0944ac7814b0fd6161c047946b134101ae0358025005e0004a71846900de3b740e6815d007501be000802f000600b4037807329b600ec07881511ca501ce0398eac80df0ae40658dd51b42214c2bb815d031645443d98125100e0462035c025005a01bc017806a80df00b400092a91c0101ae95480011baa4eac01d958f02ae4d446c5402d852a000a012c6630005006601680130006001c012801900d62d9c03e406b8e4201ac00081c510061e446b6846b0cbe11fc22b8d6e80d71c846828469038a200c9fb4019804a00b40098009000600640034031903a01e200cc58d0032335c24a8cd90002337432f81dd1266337c37e814b07da04b200cc033000200c400c8d670cbe01aa00cc0332662056c235801880d7358c6b4974528f100c6681966d1a1100960098503004a564c06b810c804b000c01680070026518401290bb1992335c0a88cc6804b000400c802519ae197c42c97451ad10096235856f004a16ec6638033266100b60098009005a009e00380030012009c0098031024600040bf88c300d62e4403e4031806255e4023405781aa06d2025c0c90e2e17bca144047800a353c7d78cd2806300146a78cd3006612542b7803b0ee20502013c00901ca00242818026802700c402380a70025011e0028003008e334c14d8d32808f00c4009845f2c39004e004803126aa00040098003000e012c69d804719ce333c69e800f0399011e02b8cdd19e635b4023806e80af11ac2be847f1006015c3cb8047274d015e663821919b1012e00280310006140c02580b51a65012e00280310006140c05a829b19a500c602584c70061012e001804b0002004c001800700ae33ec66780332d8600ea02bc031002600240018007080a34ec0ae8057010a0f7c66c80bf0dfa196c66d8297286e332a042c00702ba458a03cc4dd2d0e531a02bcd3b02ba00148b183df19a611ac02b933d0b4e1072018c03100e34e94004406f87b24e9a018c0070006004c0008031009734dc14d8cd6806334ec0188cc719e600cc2359330806315dc012959f19b90096202846b08fe1f744014013804a20f4012800926ae004c01280090006001c281804b199e000469e81cd19ce101430e8c570fc22de48a6848d01861624018404b8026009400480030a060a6c000804b0199011e0a98300802700940098008804b00244f880070012011c00180e7004a335c6678493198d00960129163053634da023c0c10011006666e80330076359a004c00926da0062004c0031a52011c6958003000200246964047800634a400180051a4a11cc0008d2d08d600642318007275600d4686929f030205bc0a5817d0402339200cc003003234a40038ccd00660004696806f19f2011c69594b719ca13b422f80051a4a032c429847700b2197c0d181ab2cf61c54218947102e61552023c00100060064694806f000a349406580468033000c00c406f80de000c6668003000234b400380b112f101be0018d2900330004696846b000e3ebc66640098582001a001c00926da000a004c01900120014001800700de36ec00080051ec60314042897880df00640048003000e01bc065807108ee000406281ab0cbe371474e8079014901c69c7805908ee564c004800100060064281871500e20c6c216407188be13b40b680952b7901be00c80090006140c06c801b82f211dcac9845f0b121c545b7897b2d16116c14280630b36497a004c00326da0004002800300320024065801b1ec60004023c5030045006e00c80090196000c0038001000a140c011801b1b75008e273845f08f61174312959310a60164b3d861101fe10c2004c00300320024003401babae25e2004d50902fa139c22f8001226e05e49a8848d16de06ac32f8dc51c86054c86340038046006c00c8007005e01bc74b80031ee21bdc0be8047098e38f2001c01900de008c74b801b000e1bdc0be80051eba00047ba846b005e536c71e814f0c3a0d3400193692806002440187a50f7e028409a406f800e006400d802301b601c437b817d098e0004062847f1006200407880df00de38fa06fc7a500020314202932d0c3a0d347bd954f1d39036e011801b0032001c37b817d005e01cea6d80f1007501be7228e428047)))) (q (q (ReplayFast.packedGroup 6 0xc7e540d180063aca066c00318e503160018fcc8187000c80340bf8006357a05ac003200102be001900e815b000c7b440ab80063a52053c0031cdd02960018ed28147000c76540a18006395a04ec0031ce1026e0018e2c812b000c736408d800639aa045c0031ce5021e0018cec810b000c7304083800638ea03cc0031d9d01de0018ca480e7000c7f4407180063f92037c0031a9901ae0018f1680cf000c7f340618006379a02ec0031fc5013e0018f5a808f000c644403f80063faa01dc0031ab100de0018d00806b000c693403380063c2a018c0031e4900b60018eec8053000c795402780063a0a012c0031e4500860018daa803f000c794401d8006306a00dc0031bb5004e0018dbc801f000c6fb400b80062ee2004c47309ce1172002c003002e3a52001c003052a0012001c005001e00cc005800300f6004c00480011e923dd2007c00300020024002807b052a3d5a005c00300f6005c00280130761001600581b30026002400d800100060014012802708660174a088e01092a00e4007858d2b1e381c01093ab126641ec01a809d003d003e00180010012006c013805d0016003c0028025002615f401c8e01092a01ec2f28067024a43dc01a87b5003a1f7c13a809d011a53c408d8d8b079e3752013c005004a000c03d8013001200046f78c470116209c016400f800601ec0058013001200047ba800f1b8a118c623888f01163bd40a593251ef5002e004800a8027004c14a800900de0014000809b0006013400d8165004e10cc02e81b928221754251857d0e5a576c6c580292b1e59fc703402980120004001801b004e01740b2801300de00142199411013606e42ea804d0e5a576c6c585cf08ee117c2738627096612b496e845d0d221ffc7fa861125660f041dd8b7f030a1dd401d8dd4804f002400280010006455c6f740258012006c00080031bc601747e14013801e117c004801b02ca00040018025002600fc626800500e6020c7b1846509ce10cca08845d095a4a549598185106100960048001000601ec027400f80120004001807b1ead002600482950012011c01b8003003600a42199411094606e42ea85cf009a028c012807b08d60594000857d00c2149c007865f21d606ac39680311c7a01ac04391b9004e1de2018c405279200c43ca406b800601ec00480470cbe06ac012857d006e00cc23593ab27de5d142614061800601ec00d8029086606e42ea85cf282211dc02680a302ca000403084b3095a1cb43ff92dd22263fd4b2b95d30cbe06ac0b086cf0d224a5438284f10df50186004803700660094001807b08d6590a023c009006e000c012807b002e024420740378cc60024001801b005210cc0dc85cf00f600dc01c94830b7209d4a788830806f000c03d801b005210cc0dc85d50b9e504402680a302ca017c25984ad0cbe06ac01b882f04ea3dbc01386d10d224a5496e83250e0a1cc427886fb07823fd201bc299001100a63318009000601ec002802508d63d3401980d0804b198c01240278006006c13a86cf1edd00960128027000601ec004846b00e50096001807b002e00243318025053239ea013c0090006198c01282990e010096331800300f6197c0d58715286e006a004c00913ea000a004c663006e000c03d801700121634023801b1b7e370424a8039004a10cc23b8a45004243ac83d958b1266052c9524009806e11ac023866308f6000c03d80170012006c0008dbf000a01dc9e68dbb005200d44028a451b4a203c2518026808f000c4fa800300f6107a01bc00322ae198c001807b006e011c2be804d08d6006c0b28ba11b8200942198477148a06e425185d50e5a576c23f95ff1af5011e01b866308f6117c273845d0c4a189c001807b003605945d0802508662914256860b0e364acca9b86110a3606146bd8b7f219a05f41b1879300770d345784037800601ec00b801b00c201742d7401b806e006c000803b1c16000c03d827c8077006c01b800100063f742318c47111e0d3c0a5806b006a00ec80b4037803600dc03880470002000c03d80790cd2539c7ba4047803600dc001807b00e201e40238669010700040628072808f000c03d8037008e01c203cc003002e00043348e9c80e3000c03d801b00020bda01bc01b0cd201c200ec00300f6005c0008db3006e118c05b808b29160072005c00300f6005c0b28001181201846d08477006e118c05b888f0116002c3b24071800601ec00089f51b8901be001807b002e00048ab8da0809f455c6e2401b8cc611ac0098079009e000c00d8c4700e1006e00d801300f201bc000800300e2022c231888f0296196c1a78f73264a3de203cc06f0026006c235806b00e201ce2be847f10060714390883080e3004c197406f80261a4a035d1570005006e0018013002e006a01fc001007e000a023d5d7066500fe00b8e9c805b00140008f1f006a001400093ab1fdd009e01f849509a9009600980aa8047012c2c5401b8cc6114200cc10b23c2448a009c07b000500262b7857d1b35001e24c845c800700240018007000202b433181470b7250a41498f8e8013000c00380010dd5000e000800300320374004801900060014009801b0046334c05d86128047006c00980232e2e1564153848d0002000c00c958521c1008e00986f70006001400c8ceb0036334c0118061001e) (q (ReplayFast.packedGroup 6 0x178c03a409580f601d2044c08905220412044c0892182023614c801a81130a5c08140658112041403280430035022603281570036517405d80650035021e37b8102810b004406b4075852a0412032c065053200ca032c065026501a623b845f0c4e045a032c0690095009600089f500f60034032801300ea0a9c012816e80eb01ec03289f50266004a034c2a70049019614a89f5024a05844fa82910042003408489f5024a27d4330810e80bb000432e807280b701f40814057813a178c042404b8002003201dc68b0cee16d44d7402588be061420887210b6d00560bc845f08f6067c273825d21c644645b790830626117c25e400d802a000c9d2812b016a0ae4281800d00ba178c2a08025032639f4450816307d6015c0fb402580ba02342a085e300f600ec09582b90a06187401283eb006e031c075403789c60262012c13301f1003607c800d00f6016414d810305320094020927f019d003605a808d00f600ec07c802b01b60034051814d012621643cc85a70f1e45ac1268037020653c41098024806f0a6c07c400d880a0ae428189d9299a04a4075861d05360a6462b8103004a1f841ee4003802a4e9400a8003001a01bc032807102b6021a006c00d000601ec01b8115024a04642b9811f0096039c26e84710c3a022400d404b80f6046400d805b092a00bcb104037801a000c03d8069006e02fc0ad807528c2012a03ac07b006e034c02c807524c606a412783c101be54042d3814280eb01ec01b815b017e012e07084dd009501a6006802b00d215cc0ad811f26ca1e6c3d981c7031601d4b6c813280eb136c28f959680d30034001812300ea052c03480e509ba11c430e80d101131014a4e8f9e80df04942f1806080cb01ec037400d800601ec0068115023204440a284e100c90036001807b02a20034038808700df02fc2f1806e810f00ac9b2879922c61e3c3e580dc80e3048c2f18088801b000c0a8807b001a00dc04384e1254e037a006c00302a204cc038802b00b2054427080950ae64d9408f8141287648ec3ce87950f360f3437e878701d21ecc0e3818b1fea18cc15282a9018a187405e834b001a470a05ec3a3073e571407a80e301ed02560a88075a2c60342038d1630141019698d801a809711c430e814701bd008e07280c300ca01c2001c00302ee0fac060804b03264d4401181fc8097000c0bb83eb01820ae42818075019a006c0508155018e031402580c90b16036487993b701ad01d60bb83eb00f6125403a8119010e1dc42ac855b1012038203ac4051f3e1f843f28075012a13840aa81250c3a39143fb80e708de02f204ac3eb01820ae4281809d025a3914063809480eb0fac7cf87e720a2125406082b90a064ad403a800b018e039a03ac17707d60ae4281807b053203fc21f8a4d027626f41a9959d02a601d486286fd14aa293c262850a8277026c01893530ab2202207fc0c10572140cabe82d705b6007443980308007040c450800301fe0a6c09240ff810255f407f829b003503fe03d80351f3e1f843f387ed20a24ad414d800f01ce555405ed4cd00c1020614d8297004100d614d8118802b005401a40438dee04ea01ac0430dee00d2021c16b01f100d609d80fe802b00540218101006a02ac37b801302b6041420284950102020ca3080ad08e2187497240818ae629a2021c03502be010c01c804d0c021bdc14a81250016006c24a861d01da0bf405e89f7022205142709309028e205c980846508de11c43f2818b00c2039c20994570b4e042c114808128ed03b614880208087057c01a86f7019615cc37b81650232006c08f8495005e3e7c3f5880d011e128c7db918900c2010c23b80ec82cb15cc0ad94e701be00ac08f93650f321e6c3c787b30f96071cb3580dc82bf00d437b80b7852a045201ac15f0276004c0818035016e41a40aec297005900d6081813b0156057401a811f0ae6041424a802f2636203497a84e1094602b402d808282bf059405594e7020900560af801502d605ec07c416b852a03fa0abc03d003500560af816b02ae05ec00580170232049c09289bd02ee0bf4087801b0ae210140178f9f0fc2187472280e726a2044427089bf0f0a1bf423783a700c20f6c6578e6522ba00520abc17b02ae00820b5c16b052a04020b5c15f052a053c01581051f3e05ac3f0808328c23914056416f853200b20b5c14f1f3e2cb43f5415f8206057c0998bf902d30a4c00941658542040a0afc13302be4aa401041618cba003a0afd2a902af0a4400941538182509c4ec415182b6179a0a7c017006902a6276845d0c2202a20a4c4b509765ca20a3c405260905160a8815b0221050608f857312a102662038098827f162422240fda0b603f209ec527002104ee1498102827343d43f740fda12a535c07e40ef8776165a001c00301dd04de00185c2826b000c7c141338006540a098c003201504be0018b82825b000c5ee412b80063272081c0030205049e0018bb4824b000c6fc412380063b42090c003195504660018cd4822b000c6cc41118006360a087c0031bf504360018ca8820f000c650410580063d3a080c0031ed903fe0018f6681f7000c61f40f9800637ca078c003200503ae0018ffc81cf000c6fa40e580063b32070c0031ab5037e0018d4281bb000c7dd40db80063f1a06cc0031f91035e0018fce81ab) (ReplayFast.packedGroup 6 0xde00a8071003a1fbc3fa8797011e504c0288fb7005a5abc0814031802a01c400e804100be024402a8419087201ac14489b4802b012c90b8179107a00c40208017000610640a48437009a1234000806f00e60054073811109c601d200ac0030832000441a80170112012400a84a9052a00da039c031002e1064020800302f2052421b804d010a01be2c4849f02f220f45b78715137a13ac081836306e60bec079807b13f501360bc8d2f242e0004026845b09b601cc03a82a1293e040a026c45f02f2485c2918721006701340814031806610640259217006212a400b8003000220d4044804900de123400a4031800600dc01880e680f70b9419d813f0dad01be02581791a5e485c001801100dd01d600b80890006039c0928565021d01ce00b8089000600dc022856500c900ce0259217011a00ca018c003006101c601a807100860452038c2950069006e00d807480df006c043404d80360132002c01b000901ae00d813680d3006c8ae4065803606aa02dc01b2cf9015e00d93ce80ab006c065404f80360412022c01b020100fe00d80fa806f006c0564035803602aa016c01b010500a600d804e804f006c01640138036004a010c0550037000400d8003012a003415c85030042008c081402185360082011c45f0a4218444fc401b8036008c0108011053200a200dc0270036000400682b90a06044a013c001012a003402b80208037006c000800d08be01ec01380c1087e001a013c0270031006e0138023006601ec02d801b09c6009c000800d0112006406280d501ba03040bc8c8b0aca046c81f80d68037006c05080278046008400d80270532026a013c07b087e016c000800d08be011401a80070182009a01ac023004200d414c806a806b01ec04480010042016c00694d10fde1f8c4af85a729de04ca011c0350045001e23b941103724e3c4298547000d00d602d8001001a006cb78957d0b7258240088103011600d405240238046010402d8001003601ec04480a7026210fcae3861d006e019a011c04100b6000403d85e5087e571c144803f00ca008a01fc0010bca571c02d800d02f200fc0a488c300e602bc07e86ca80cb00040228070807f00042f295c700b6003406081790292230c07e8b2728de00fa02dc0010042041c00680578536016a022c021029a01ec044802b09c645a40c68044804f01ec0448021080a0004091801b0b7600ac048861d0532315c01387950fc2024c4af914d0296080c09a4035804201ec04483d900a1008e00d805680430004006802308a601ec0448077006a018400d81110042000c07384e300d2220c087402380ee00d4030845f00360444010800301ce138c060800100f60224034810f07ee5c340328733004501a607380010aca049201ac2b900ee008428189d907e20004001845f08ee0164ac480232e1a004408740238e8e1bc44494021857201dc00585030046043c010804b08be19cc290402180ee008c087800100de002c03d800d0e2a01f4081829700420104a1b962c804701dc0118001057201dc037800b0a06003422f852100fa18440818d3900d2020200dc0010572140c01a8193012a003404b801b08ee026622f80a8812f00d40d48010806b3ee40064023827a039a00dc01b015e178c01f401b8096026404b807d0132025c22f82b90002140c011801b00e1008e04c80970572140c22f81030036000403d8089023e01dc04c8019005e027c2ac80350046482403081592c6a027204fc4ed02da518a04ecc8d038d0266060819307ee409400681670b1207f204bc0470bc618840864095808e178c086406d92720b1c49b4035aa6e012a00ac02f2471000e000801509f6000a00ac001002a003404c80950002067c23d912f21f20494087806d006a1984009406d81320254000805922261d0422f806c802b02643618097012a000423d801500b2444c3a086870cea1a14305800c802b000400a800d013a026400084e70b0a43e425180350202013c04f8104806b0254000847b0069027604c8095000211ec025814f21f200d60608b9523e600d200ac0950002005404e409f88be04e4ab340158002005204ec0f10cc202d204cc00104ba003204ac095012f140c15c8313012e0a5405c8126812b11ec000800d012a067c8978099009a040a04bc001033e11ec04b8258812b161c0cf847b0002003404a966301825334a1e862916fd02660cf8001001a05fc38c83ef2736027ca5240958b0e067c997804a810f043c427802880ab0c7c02a8514806b1d040d78034802f01ec00b4031853e00c203bc043010e012c831818301764a7c0ae406d88f6189a032d37f0e8e00d61e480b2803b022401a8103003a00040069157001601f200ec089006a040c0d9803900f6000400681850e42117c00e82fd0fb227dc1d283a707721004993806d00fa1b140869593008e01dc0838435164d007603280fb053e0072044c12f006a040c032c07d009500ee01d94ef10ae16f4305403580ca012c9b6803480eb03bcb2b406580ca012a023d593008d01968ab807b009b0a6c0b4400988be013430084772b2651cc004860b0b9e571a00dc47701510066000800d00324db400d40198536040c04a8001011200cc03280cd09fa01d406e8477001a127424f80190416182a00cc2fd0082089c08580192d2206e203ac001018a))) (q (ReplayFast.packedGroup 4 0x34002800b008e009401c8433093e127430880088037000402c847700be0154aeb80210859005e000800d0016011c0078015003a047c02f8055002e0a54076401788ee0164551938f0076015c034801b1d1201b200acbbf007a0104093829f0721003e0018011001e4aa4000800d002a04840588126802b4aa4000800d02f20014005804712f60a54087400f800a000c008800109fa035c003c11300190016025800b008e001c281802908ee117c0078035000a000c0bc80150b1234bc3088063087e06e42cd9292802b0044032400f800e002c0078028800f002c003805d00cd001e003800f80ee06cc00e805f00aa000421f805a800f001c03b800b052a0182003c077016e005c21f8015001e0a44003401580ee02dc00b843f053e007c003c0770002117c00380550006571c0208014803f01e41a7800300820004ae340158cba007a005c04b002a0064038801d005e009c9b6802b00164824073400b804e049c005801500e2007402f80550832008ca9b8437026a2532015c1850065009e14a802b0532009a015c00100960054038801d0092006401582a12d7a040a015c015003201c400e804b041e00ac02280310bca00dca3a85c10b8a171c029803f0f321e3c3f291bd1f6e10544af811d04b500fe01f801d28260144016807f0205) (q (ReplayFast.packedGroup 2 0xa2000c0050012140c027800d0002000c008800700c900360048035003a017c23b807700aa214c0c580770026000400e85030016011c08f800d013200b40a690c7013a216424685590afe169cab48064801311dc00580470002003c00c800d002a026400480890086005c08a81230036198405240098002) (ReplayFast.packedGroup 0 0x2002c03b8061052a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38896 : (runProg 6 (evenMask 217) (s38896,get4 s38896 0) p38896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h36 h38 h44 h56 h71 h74 h85 h98 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s38896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7806 u104 104),(R u1 Z3 1)⟩,⟨Z829,(R Z5020 u36 36),Z829,Z829⟩,⟨Z1657,Z6326,Z1657,Z1657⟩,⟨Z2681,Z7025,Z2681,Z2681⟩⟩,⟨⟨Z186,(R Z4020 u8 8),Z186,Z186⟩,⟨Z1037,(R Z5237 u36 36),Z1037,Z1037⟩,⟨(R u121 Z2093 121),(R Z6564 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2937 121),Z7402,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4568 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1352 74),Z5678,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2345,(R Z6785 u104 104),Z2345,Z2345⟩,⟨(R Z3180 u54 54),Z7517,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4818 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u22 Z1514 22),(R Z5998 u104 104),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2455,Z6923,Z2455,Z2455⟩,⟨(R Z3315 u120 120),Z7684,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,Z7848,(R u65 Z31 65)⟩,⟨Z924,Z5083,Z924,Z924⟩,⟨Z1797,Z6385,Z1797,Z1797⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7305,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4152 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u22 Z1109 22),Z5366,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6612 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2954 57),(R Z7434 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z592 74),Z4668,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1391 91),(R Z5759 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2379,Z6818,Z2379,Z2379⟩,⟨(R u118 Z3204 118),Z7538,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z760,(R Z4848 u8 8),Z760,Z760⟩,⟨Z1549,Z6056,Z1549,Z1549⟩,⟨(R u121 Z2529 121),Z6944,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3408,(R Z7707 u104 104),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3840,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z973 91),Z5132,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z6470,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2808 56),Z7339,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u71 Z387 71),Z4304,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u22 Z1212 22),Z5403,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u44 Z2226 44),Z6700,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7455,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z648,(R Z4751 u8 8),Z648,Z648⟩,⟨(R u91 Z1427 91),Z5793,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2417,(R Z6839 u98 98),Z2417,Z2417⟩,⟨Z3259,(R Z7635 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z789,(R Z4874 u8 8),Z789,Z789⟩,⟨(R u91 Z1590 91),Z6084,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,Z6977,Z2594,Z2594⟩,⟨Z3524,(R Z7737 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3879,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1018,Z5163,Z1018,Z1018⟩,⟨(R u101 Z1940 101),Z6516,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2868 56),(R Z7362 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z489 74),Z4496,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5596,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z6764,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3110 57),Z7484,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4770 u8 8),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1496,Z5953,Z1496,Z1496⟩,⟨Z2439,(R Z6862 u104 104),Z2439,Z2439⟩,⟨(R u56 Z3282 56),Z7656,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z813,Z4910,Z813,Z813⟩,⟨Z1641,Z6272,Z1641,Z1641⟩,⟨Z2645,(R Z6997 u98 98),Z2645,Z2645⟩,⟨Z3632,(R Z7768 u98 98),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R Z7811 u104 104),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z5029,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6344,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2689,Z7030,Z2689,Z2689⟩⟩,⟨⟨Z190,(R Z4040 u8 8),Z190,Z190⟩,⟨Z1041,Z5283,Z1041,Z1041⟩,⟨(R u121 Z2109 121),(R Z6572 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2941 121),Z7407,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4588 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),Z5705,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),Z6791,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3188,(R Z7522 u98 98),Z3188,Z3188⟩⟩,⟨⟨Z721,(R Z4826 u8 8),Z721,Z721⟩,⟨Z1519,Z6014,Z1519,Z1519⟩,⟨Z2477,Z6928,Z2477,Z2477⟩,⟨Z3339,(R Z7691 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R Z931 u86 86),(R Z5105 u36 36),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1812,Z6394,Z1812,Z1812⟩,⟨(R u101 Z2738 101),(R Z7310 u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u71 Z345 71),Z4180,(R u71 Z345 71),(R u71 Z345 71)⟩,⟨(R u71 Z1180 71),(R Z5377 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 Z2175 44),(R Z6624 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2974 121),Z7439,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4684,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1398 27),(R Z5765 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z6823,Z2388,Z2388⟩,⟨Z3233,(R Z7544 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u71 Z765 71),(R Z4856 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1553,(R Z6062 u98 98),Z1553,Z1553⟩,⟨Z2551,Z6950,Z2551,Z2551⟩,⟨Z3458,Z7718,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),Z5141,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z6480,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2824,Z7344,Z2824,Z2824⟩⟩,⟨⟨Z396,Z4404,Z396,Z396⟩,⟨Z1232,Z5415,Z1232,Z1232⟩,⟨(R u44 Z2233 44),Z6716,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3052,Z7460,Z3052,Z3052⟩⟩,⟨⟨(R Z670 u69 69),(R Z4756 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1446,Z5814,Z1446,Z1446⟩,⟨Z2424,(R Z6846 u98 98),Z2424,Z2424⟩,⟨Z3264,Z7641,Z3264,Z3264⟩⟩,⟨⟨Z800,(R Z4882 u8 8),Z800,Z800⟩,⟨(R u91 Z1597 91),Z6096,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2615,(R Z6982 u98 98),Z2615,Z2615⟩,⟨Z3570,(R (R Z7743 u98 98) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3884,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1025,Z5176,Z1025,Z1025⟩,⟨(R u37 Z1960 37),Z6530,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2878 56),Z7369,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u74 Z496 74),Z4520,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5615 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6769 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),(R Z7502 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4777 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1501,Z5966,Z1501,Z1501⟩,⟨Z2443,Z6873,Z2443,Z2443⟩,⟨Z3293,(R Z7662 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z817,Z4945,Z817,Z817⟩,⟨Z1645,Z6288,Z1645,Z1645⟩,⟨Z2649,Z7003,Z2649,Z2649⟩,⟨Z3639,(R Z7774 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3729,Z7833,(R (R u1 Z18 1) u5 5)⟩,⟨(R u22 Z894 22),Z5066,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1732,Z6358,Z1732,Z1732⟩,⟨(R Z2696 u120 120),Z7293,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z247,Z4080,Z247,Z247⟩,⟨(R u22 (R u21 Z1096 21) 22),Z5331,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u44 Z2119 44),Z6588,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2945 121),(R Z7424 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4612,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),(R Z5716 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,(R Z6796 u98 98),Z2367,Z2367⟩,⟨(R u118 Z3195 118),(R Z7527 u98 98),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z751,(R Z4831 u8 8),Z751,Z751⟩,⟨Z1530,Z6028,Z1530,Z1530⟩,⟨(R (R Z2486 u104 104) u108 108),Z6934,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3355,(R Z7696 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z935 u86 86),Z5113,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1817,Z6450,Z1817,Z1817⟩,⟨(R (R u118 Z2800 118) u120 120),Z7316,(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4224,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u71 Z1184 71),Z5387,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2211,Z6658,Z2211,Z2211⟩,⟨(R u121 Z2978 121),(R Z7444 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z618,Z4728,Z618,Z618⟩,⟨(R u27 Z1403 27),(R Z5772 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,(R Z6829 u98 98),Z2403,Z2403⟩,⟨Z3240,Z7555,Z3240,Z3240⟩⟩,⟨⟨Z773,(R (R Z4861 u8 8) u36 36),Z773,Z773⟩,⟨(R u27 Z1560 27),Z6068,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u118 Z2568 118),Z6955,(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3471,Z7723,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1001,(R Z5150 u36 36),Z1001,Z1001⟩,⟨(R u101 Z1894 101),Z6492,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2854 u120 120),Z7349,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4428,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1248 u86 86),(R Z5550 u36 36),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u44 Z2242 44),(R Z6721 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3096,(R Z7466 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z675,(R Z4760 u8 8),Z675,Z675⟩,⟨(R u21 Z1467 21),Z5837,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2431,Z6851,Z2431,Z2431⟩,⟨Z3270,(R Z7646 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z804,(R Z4887 u8 8),Z804,Z804⟩,⟨Z1621,Z6246,Z1621,Z1621⟩,⟨Z2626,Z6987,Z2626,Z2626⟩,⟨Z3591,(R Z7754 u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,(R Z3984 u8 8),Z175,Z175⟩,⟨Z1029,Z5184,Z1029,Z1029⟩,⟨(R u37 Z1972 37),(R (R Z6538 u98 98) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2929 57),(R Z7375 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z500 74),Z4532,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1329,(R Z5653 u36 36),Z1329,Z1329⟩,⟨(R u101 Z2316 101),Z6775,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),Z7507,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z706,(R Z4787 u8 8),Z706,Z706⟩,⟨Z1506,Z5976,Z1506,Z1506⟩,⟨(R u44 Z2447 44),Z6879,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3300,Z7673,Z3300,Z3300⟩⟩,⟨⟨Z821,Z4983,Z821,Z821⟩,⟨Z1649,Z6304,Z1649,Z1649⟩,⟨Z2656,Z7008,Z2656,Z2656⟩,⟨Z3645,Z7786,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,Z7839,(R u65 Z23 65)⟩,⟨Z907,(R Z5078 u36 36),Z907,Z907⟩,⟨Z1765,(R Z6370 u104 104),Z1765,Z1765⟩,⟨(R u37 Z2712 37),Z7298,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z295 u69 69),Z4096,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z5354,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u44 Z2131 44),Z6600,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2950 57),Z7429,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z560,Z4640,Z560,Z560⟩,⟨(R u91 Z1387 91),Z5750,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,Z6801,Z2374,Z2374⟩,⟨Z3200,Z7533,Z3200,Z3200⟩⟩,⟨⟨(R u71 Z755 71),(R Z4840 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1542,Z6044,Z1542,Z1542⟩,⟨Z2511,(R Z6938 u104 104),Z2511,Z2511⟩,⟨Z3375,Z7701,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3830,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z964 91),Z5127,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6458,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u118 (R Z2804 u86 86) 118),Z7334,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨(R u71 Z381 71),(R Z4276 u36 36),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1201,Z5398,Z1201,Z1201⟩,⟨(R Z2220 u108 108),Z6670,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7449 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4740 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1423 91),(R Z5780 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2409,Z6834,Z2409,Z2409⟩,⟨Z3251,Z7562,Z3251,Z3251⟩⟩,⟨⟨Z781,(R (R Z4866 u8 8) u36 36),Z781,Z781⟩,⟨(R u91 Z1580 91),(R Z6072 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u118 Z2580 118),(R Z6972 u98 98),(R u118 Z2580 118),(R u118 Z2580 118)⟩,⟨Z3508,Z7732,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1008,(R Z5156 u36 36),Z1008,Z1008⟩,⟨(R u101 Z1899 101),(R Z6504 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2864 56),(R Z7356 u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4468,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1252 u120 120),Z5586,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6726,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z3102 u108 108),Z7477,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z685,(R Z4765 u8 8),Z685,Z685⟩,⟨Z1483,Z5854,Z1483,Z1483⟩,⟨Z2435,(R Z6857 u104 104),Z2435,Z2435⟩,⟨(R u56 Z3275 56),(R Z7651 u98 98),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z809,(R Z4895 u8 8),Z809,Z809⟩,⟨Z1629,Z6258,Z1629,Z1629⟩,⟨Z2639,(R Z6992 u98 98),Z2639,Z2639⟩,⟨Z3615,(R Z7759 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z182,(R Z4004 u8 8),Z182,Z182⟩,⟨Z1033,Z5192,Z1033,Z1033⟩,⟨(R u101 Z1998 101),(R Z6552 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),Z7386,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z506 74),Z4552,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1344,(R Z5665 u36 36),Z1344,Z1344⟩,⟨Z2325,Z6781,Z2325,Z2325⟩,⟨(R u121 Z3150 121),(R Z7512 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4796 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1510,Z5988,Z1510,Z1510⟩,⟨Z2451,Z6918,Z2451,Z2451⟩,⟨Z3309,Z7678,Z3309,Z3309⟩⟩,⟨⟨Z825,Z5010,Z825,Z825⟩,⟨Z1653,Z6314,Z1653,Z1653⟩,⟨(R u56 Z2665 56),(R Z7014 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3663,Z7792,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R Z7807 u104 104),(R u1 Z5 1)⟩,⟨Z830,Z5021,Z830,Z830⟩,⟨Z1658,Z6328,Z1658,Z1658⟩,⟨Z2683,Z7026,Z2683,Z2683⟩⟩,⟨⟨Z187,(R Z4024 u8 8),Z187,Z187⟩,⟨Z1038,(R Z5269 u36 36),Z1038,Z1038⟩,⟨(R u121 Z2096 121),(R Z6566 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2938 121),(R Z7403 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4572 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1353 74),Z5691,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2348,Z6787,Z2348,Z2348⟩,⟨Z3181,Z7518,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z715 74),(R Z4819 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u22 Z1515 22),(R Z6000 u104 104),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2464,(R Z6924 u104 104),Z2464,Z2464⟩,⟨(R Z3316 u120 120),Z7687,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z7851,(R u65 Z32 65)⟩,⟨Z925,Z5085,Z925,Z925⟩,⟨Z1799,Z6386,Z1799,Z1799⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7306,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨(R u71 Z332 71),Z4156,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u22 Z1112 22),(R Z5374 u36 36),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2170,(R Z6614 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2955 57),Z7435,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4671,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1392 91),(R Z5760 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2380,(R Z6819 u98 98),Z2380,Z2380⟩,⟨Z3207,(R Z7540 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4849 u8 8) u36 36),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R Z1550 u86 86),Z6058,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u121 Z2532 121),Z6945,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3441,(R Z7708 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u91 Z977 91),Z5135,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z6472,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2811 56),Z7341,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z390,Z4308,Z390,Z390⟩,⟨(R u56 (R u22 Z1214 22) 56),Z5405,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨(R u44 Z2227 44),Z6710,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7456,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4752 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),Z5799,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z6840 u98 98) u104 104),Z2418,Z2418⟩,⟨Z3260,Z7637,Z3260,Z3260⟩⟩,⟨⟨Z793,(R Z4875 u8 8),Z793,Z793⟩,⟨(R u91 Z1591 91),Z6086,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,Z6978,Z2600,Z2600⟩,⟨Z3564,(R Z7739 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3880,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1019,Z5165,Z1019,Z1019⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6518,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u56 Z2869 56),Z7364,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z491 74),Z4504,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5601,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),Z6765,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3112 57),Z7485,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4771 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1498 u85 85),Z5954,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u44 Z2440 44),Z6869,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3283,Z7658,Z3283,Z3283⟩⟩,⟨⟨Z814,(R Z4911 u36 36),Z814,Z814⟩,⟨Z1642,Z6276,Z1642,Z1642⟩,⟨Z2646,(R Z6999 u98 98),Z2646,Z2646⟩,⟨Z3633,(R Z7770 u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R Z7813 u104 104),(R u1 Z11 1)⟩,⟨(R u65 Z866 65),Z5033,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6348,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,Z7032,Z2693,Z2693⟩⟩,⟨⟨Z191,(R Z4044 u8 8),Z191,Z191⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5297,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨Z2112,Z6578,Z2112,Z2112⟩,⟨(R u121 Z2942 121),Z7409,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4592,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),Z5707,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2355 u38 38),Z6792,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u118 Z3192 118),(R (R Z7523 u98 98) u104 104),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z724,(R Z4827 u8 8),Z724,Z724⟩,⟨(R u22 Z1520 22),Z6016,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6930,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3351,(R Z7692 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z932 u86 86),Z5108,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1813,Z6396,Z1813,Z1813⟩,⟨(R u101 Z2740 101),Z7311,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u71 Z346 71),Z4188,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1181,(R Z5379 u36 36),Z1181,Z1181⟩,⟨Z2188,(R Z6626 u104 104),Z2188,Z2188⟩,⟨(R u121 Z2975 121),Z7440,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4700,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1399 27),(R Z5768 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z6824,Z2389,Z2389⟩,⟨Z3234,(R Z7545 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z766,(R Z4858 u8 8),Z766,Z766⟩,⟨(R u27 Z1554 27),(R Z6063 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2557,(R Z6951 u104 104),Z2557,Z2557⟩,⟨Z3465,Z7719,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z5146,Z985,Z985⟩,⟨(R u101 Z1890 101),Z6486,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2845,(R Z7345 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z405 u104 104),Z4412,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1233,Z5417,Z1233,Z1233⟩,⟨(R u44 Z2235 44),Z6717,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u44 Z3069 44),(R Z7462 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z671,(R Z4757 u8 8),Z671,Z671⟩,⟨Z1447,Z5815,Z1447,Z1447⟩,⟨Z2427,(R Z6847 u98 98),Z2427,Z2427⟩,⟨Z3265,Z7642,Z3265,Z3265⟩⟩,⟨⟨(R Z801 u8 8),(R Z4883 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z6098,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,Z6983,Z2616,Z2616⟩,⟨Z3574,(R (R Z7744 u98 98) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z172,Z3886,Z172,Z172⟩,⟨Z1026,Z5177,Z1026,Z1026⟩,⟨(R u37 Z1961 37),Z6532,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2879 56),(R Z7371 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u74 Z497 74),Z4524,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5616 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6770,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),Z7503,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4781 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u22 Z1502 22),Z5968,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2444,Z6874,Z2444,Z2444⟩,⟨Z3294,(R Z7663 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z818,Z4979,Z818,Z818⟩,⟨Z1646,Z6294,Z1646,Z1646⟩,⟨Z2651,Z7004,Z2651,Z2651⟩,⟨Z3641,(R Z7775 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,Z7835,(R u65 Z19 65)⟩,⟨(R u22 Z896 22),Z5072,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6362 u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2698 u120 120),Z7295,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4084 u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5338,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨Z2122,Z6594,Z2122,Z2122⟩,⟨(R u57 Z2947 57),Z7425,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4616,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),Z5735,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,Z6797,Z2368,Z2368⟩,⟨Z3197,(R Z7529 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u71 Z752 71),(R Z4835 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1533,Z6038,Z1533,Z1533⟩,⟨(R (R Z2487 u104 104) u108 108),Z6935,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3359,(R Z7697 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z5115,Z936,Z936⟩,⟨Z1854,Z6452,Z1854,Z1854⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z7318,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4228,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u71 Z1193 71),Z5388,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2214,Z6660,Z2214,Z2214⟩,⟨(R u121 Z2979 121),(R (R Z7445 u98 98) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z621,Z4732,Z621,Z621⟩,⟨(R u27 Z1404 27),(R Z5773 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,Z6830,Z2404,Z2404⟩,⟨Z3241,Z7556,Z3241,Z3241⟩⟩,⟨⟨Z777,(R (R Z4862 u8 8) u36 36),Z777,Z777⟩,⟨(R u27 Z1565 27),(R Z6069 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2571,Z6957,Z2571,Z2571⟩,⟨Z3472,Z7725,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1002,(R Z5152 u36 36),Z1002,Z1002⟩,⟨(R u101 Z1895 101),(R Z6494 u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2855 u120 120),Z7351,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4432 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5556,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6722,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z3099 u108 108),(R Z7467 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z679,(R Z4761 u8 8),Z679,Z679⟩,⟨Z1470,Z5850,Z1470,Z1470⟩,⟨Z2432,Z6852,Z2432,Z2432⟩,⟨Z3271,(R Z7647 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z805,(R Z4888 u8 8),Z805,Z805⟩,⟨Z1622,Z6248,Z1622,Z1622⟩,⟨Z2627,Z6988,Z2627,Z2627⟩,⟨Z3596,(R Z7755 u98 98),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z176,(R Z3988 u8 8),Z176,Z176⟩,⟨Z1030,Z5185,Z1030,Z1030⟩,⟨(R u101 Z1995 101),(R (R Z6540 u98 98) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),(R Z7376 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4536,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1330 u10 10),Z5656,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z6777,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),Z7508,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z707,(R (R Z4789 u8 8) u36 36),Z707,Z707⟩,⟨Z1507,Z5982,Z1507,Z1507⟩,⟨(R u44 Z2448 44),Z6880,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3302,Z7674,Z3302,Z3302⟩⟩,⟨⟨Z822,Z4988,Z822,Z822⟩,⟨Z1650,Z6308,Z1650,Z1650⟩,⟨(R u56 Z2658 56),(R Z7010 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3647,Z7787,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,Z7842,(R u65 Z25 65)⟩,⟨Z911,Z5079,Z911,Z911⟩,⟨(R Z1786 u36 36),(R Z6372 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2714 37),(R Z7299 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4104,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z5357,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨Z2134,(R Z6606 u104 104),Z2134,Z2134⟩,⟨(R u57 Z2951 57),Z7430,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,Z4648,Z565,Z565⟩,⟨(R u91 Z1388 91),Z5751,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2376,Z6802,Z2376,Z2376⟩,⟨(R u118 Z3201 118),Z7534,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z757,(R Z4842 u8 8),Z757,Z757⟩,⟨Z1545,Z6046,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z6940,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3376,Z7703,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R Z5128 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6460,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u120 120),(R Z7335 u104 104),(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R u118 (R Z2805 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u71 Z382 71),Z4288,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u22 Z1202 22),Z5400,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z2221 u108 108),Z6682,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7451 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4741 u8 8) u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1424 91),(R Z5786 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,Z6835,Z2412,Z2412⟩,⟨Z3252,Z7563,Z3252,Z3252⟩⟩,⟨⟨Z783,(R (R Z4867 u8 8) u36 36),Z783,Z783⟩,⟨(R u91 Z1584 91),Z6078,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,Z6973,Z2582,Z2582⟩,⟨Z3509,(R (R Z7733 u98 98) u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1011,Z5158,Z1011,Z1011⟩,⟨(R u101 Z1901 101),Z6510,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2865 56),(R Z7357 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4472,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1253 u86 86) u120 120),Z5587,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2276,Z6727,Z2276,Z2276⟩,⟨(R Z3103 u108 108),Z7478,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z686,(R Z4766 u8 8),Z686,Z686⟩,⟨Z1489,Z5866,Z1489,Z1489⟩,⟨(R u44 Z2436 44),(R Z6858 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u56 Z3278 56),(R Z7652 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z810,(R Z4896 u8 8),Z810,Z810⟩,⟨Z1635,(R Z6262 u104 104),Z1635,Z1635⟩,⟨Z2641,(R (R Z6993 u98 98) u104 104),Z2641,Z2641⟩,⟨Z3616,(R Z7761 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z183,(R Z4008 u8 8),Z183,Z183⟩,⟨Z1034,Z5199,Z1034,Z1034⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6554 u98 98),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u121 Z2934 121),Z7399,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4556 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1347 74),(R Z5670 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2329,Z6782,Z2329,Z2329⟩,⟨Z3155,Z7513,Z3155,Z3155⟩⟩,⟨⟨Z711,(R Z4797 u8 8),Z711,Z711⟩,⟨(R u22 Z1511 22),(R Z5990 u98 98),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u44 Z2452 44),Z6920,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3311 u120 120),Z7680,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z826,(R Z5013 u36 36),Z826,Z826⟩,⟨Z1654,Z6316,Z1654,Z1654⟩,⟨Z2675,(R Z7015 u104 104),Z2675,Z2675⟩,⟨Z3665,Z7793,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R Z7808 u104 104),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5022,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6336,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2687,Z7027,Z2687,Z2687⟩⟩,⟨⟨Z188,(R Z4028 u8 8),Z188,Z188⟩,⟨Z1039,(R Z5276 u36 36),Z1039,Z1039⟩,⟨(R u121 Z2102 121),(R Z6568 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),Z7405,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4580 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z5692,Z1355,Z1355⟩,⟨(R Z2350 u38 38),Z6788,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u118 Z3186 118),Z7520,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4823 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u22 Z1517 22),Z6006,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2465,Z6926,Z2465,Z2465⟩,⟨Z3319,(R Z7688 u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z5086,Z929,Z929⟩,⟨Z1801,Z6387,Z1801,Z1801⟩,⟨(R u118 (R u101 Z2732 101) 118),Z7308,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨(R u71 Z334 71),Z4160,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1148,(R Z5375 u36 36),Z1148,Z1148⟩,⟨(R u44 Z2171 44),(R Z6616 u104 104),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2956 57),(R Z7436 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z596,Z4672,Z596,Z596⟩,⟨(R u91 Z1393 91),(R Z5761 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2381,Z6820,Z2381,Z2381⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z763,(R Z4851 u8 8),Z763,Z763⟩,⟨(R Z1551 u86 86),Z6060,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2537,Z6947,Z2537,Z2537⟩,⟨Z3443,(R Z7710 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z979 91),Z5136,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z6474,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2813 56),Z7342,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z391,Z4312,Z391,Z391⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5409,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨(R u44 Z2229 44),Z6712,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7457,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4754 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1429 91),Z5808,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2420,(R Z6842 u98 98),Z2420,Z2420⟩,⟨Z3262,Z7638,Z3262,Z3262⟩⟩,⟨⟨(R Z798 u8 8),(R Z4876 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z6088,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2606,Z6980,Z2606,Z2606⟩,⟨Z3566,(R Z7740 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3881,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1021,Z5171,Z1021,Z1021⟩,⟨Z1958,Z6520,Z1958,Z1958⟩,⟨(R u56 Z2876 56),Z7366,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z492 74),Z4512,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5606,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2294 37),Z6767,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3116 57),Z7488,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z700,(R Z4775 u8 8),Z700,Z700⟩,⟨(R Z1499 u85 85),Z5955,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u44 Z2441 44),Z6870,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u56 Z3284 56),Z7659,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z815,Z4914,Z815,Z815⟩,⟨Z1643,Z6280,Z1643,Z1643⟩,⟨Z2647,(R Z7000 u98 98),Z2647,Z2647⟩,⟨Z3635,(R Z7771 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R Z7814 u104 104),(R u1 Z15 1)⟩,⟨(R Z878 u85 85),Z5039,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6354,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2694 u120 120),Z7033,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z192,(R Z4048 u8 8),Z192,Z192⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5305,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨Z2117,Z6582,Z2117,Z2117⟩,⟨(R u121 Z2943 121),Z7410,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4596,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R Z5709 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2358,Z6794,Z2358,Z2358⟩,⟨(R u118 Z3193 118),(R Z7525 u98 98),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z728,(R (R Z4828 u8 8) u36 36),Z728,Z728⟩,⟨Z1527,Z6022,Z1527,Z1527⟩,⟨(R (R Z2483 u104 104) u108 108),Z6931,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3352,(R Z7693 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z933,Z5109,Z933,Z933⟩,⟨Z1814,Z6398,Z1814,Z1814⟩,⟨(R u118 Z2784 118),(R Z7312 u104 104),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4204,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u71 Z1182 71),(R Z5380 u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2207,(R Z6628 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z7442,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z608,Z4708,Z608,Z608⟩,⟨(R u27 Z1401 27),(R Z5769 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,Z6827,Z2392,Z2392⟩,⟨Z3236,Z7552,Z3236,Z3236⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4859 u8 8) u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1558 27),(R Z6064 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2561,Z6953,Z2561,Z2561⟩,⟨Z3469,Z7721,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5148 u36 36),Z989,Z989⟩,⟨(R u101 Z1891 101),Z6488,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,Z7347,Z2850,Z2850⟩⟩,⟨⟨Z406,Z4420,Z406,Z406⟩,⟨Z1235,Z5530,Z1235,Z1235⟩,⟨(R u44 Z2236 44),Z6719,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3074,(R Z7463 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z673,(R (R Z4758 u8 8) u36 36),Z673,Z673⟩,⟨(R u21 Z1455 21),Z5816,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2429,(R Z6848 u104 104),Z2429,Z2429⟩,⟨(R u56 Z3266 56),(R Z7643 u98 98),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4884 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,Z6100,Z1606,Z1606⟩,⟨Z2621,(R Z6984 u104 104),Z2621,Z2621⟩,⟨Z3579,(R (R Z7746 u98 98) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z173,(R Z3976 u8 8),Z173,Z173⟩,⟨Z1027,Z5180,Z1027,Z1027⟩,⟨(R u37 Z1969 37),(R Z6534 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R Z2881 u54 54) 56),(R Z7372 u104 104),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨(R u74 Z498 74),Z4527,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1307,Z5636,Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R Z6771 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3137 121),(R Z7504 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4782 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1504,Z5970,Z1504,Z1504⟩,⟨Z2445,Z6876,Z2445,Z2445⟩,⟨Z3296,(R Z7665 u104 104),Z3296,Z3296⟩⟩,⟨⟨Z819,Z4980,Z819,Z819⟩,⟨Z1647,Z6296,Z1647,Z1647⟩,⟨(R u56 Z2652 56),Z7005,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3642,Z7783,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,Z7836,(R u65 Z21 65)⟩,⟨Z898,Z5074,Z898,Z898⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6364 u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2699 u120 120),Z7296,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z284,Z4088,Z284,Z284⟩,⟨(R u22 (R u21 Z1098 21) 22),(R Z5342 u36 36),(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨(R u44 Z2128 44),Z6596,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2948 57),(R Z7426 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4624,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),Z5736,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2369,(R Z6798 u104 104),Z2369,Z2369⟩,⟨(R u118 Z3198 118),(R Z7530 u98 98),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z753,(R Z4838 u8 8),Z753,Z753⟩,⟨Z1538,Z6040,Z1538,Z1538⟩,⟨(R u57 Z2490 57),(R Z6936 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3372,Z7699,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z945 27),Z5116,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6454 u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R u118 (R Z2802 u86 86) 118) u120 120),Z7332,(R (R u118 (R Z2802 u86 86) 118) u120 120),(R (R u118 (R Z2802 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4252,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u71 Z1194 71),Z5389,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2217 u108 108),Z6666,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7447 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4733 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1421 91),(R Z5774 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,(R Z6831 u104 104),Z2406,Z2406⟩,⟨Z3245,Z7557,Z3245,Z3245⟩⟩,⟨⟨Z778,(R (R Z4863 u8 8) u36 36),Z778,Z778⟩,⟨(R u27 Z1566 27),(R Z6070 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u118 Z2574 118),Z6958,(R u118 Z2574 118),(R u118 Z2574 118)⟩,⟨Z3475,Z7726,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,(R Z5154 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1896 101),(R Z6496 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2856 u120 120),Z7352,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4436,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1250 u86 86) u120 120),Z5579,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6723 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3100,Z7474,Z3100,Z3100⟩⟩,⟨⟨Z680,(R Z4762 u8 8),Z680,Z680⟩,⟨Z1476,Z5851,Z1476,Z1476⟩,⟨Z2433,Z6854,Z2433,Z2433⟩,⟨(R u56 Z3272 56),(R Z7648 u98 98),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z806,(R Z4889 u8 8),Z806,Z806⟩,⟨Z1626,Z6252,Z1626,Z1626⟩,⟨Z2630,Z6990,Z2630,Z2630⟩,⟨Z3613,(R Z7757 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,(R Z3996 u8 8),Z180,Z180⟩,⟨Z1031,Z5190,Z1031,Z1031⟩,⟨(R u101 Z1996 101),(R Z6546 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),Z7383,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z502 74),Z4544,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1331 u10 10),Z5661,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),Z6778,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),Z7510,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4792 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u22 Z1508 22),Z5984,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2449,Z6883,Z2449,Z2449⟩,⟨Z3303,Z7676,Z3303,Z3303⟩⟩,⟨⟨Z823,Z4991,Z823,Z823⟩,⟨Z1651,(R Z6310 u98 98),Z1651,Z1651⟩,⟨(R u56 Z2660 56),(R Z7011 u104 104),(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3651,Z7789,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3750,Z7844,(R u65 Z26 65)⟩,⟨Z913,Z5081,Z913,Z913⟩,⟨(R Z1787 u36 36),Z6378,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7301,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z4112,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u22 Z1106 22),Z5361,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u74 Z2150 74),(R Z6608 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2952 57),Z7432,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z582,Z4656,Z582,Z582⟩,⟨(R u91 Z1389 91),Z5752,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2377,Z6804,Z2377,Z2377⟩,⟨(R u118 Z3202 118),Z7535,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4846 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R Z1547 u86 86),Z6048,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2523 121),Z6941,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3378,Z7704,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3837,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z970 91),Z5129,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6462 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2806,Z7337,Z2806,Z2806⟩⟩,⟨⟨(R u71 Z384 71),Z4292,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u56 (R u22 Z1205 22) 56),Z5401,(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z2222,Z6684,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7452 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z645,(R Z4744 u8 8),Z645,Z645⟩,⟨(R u91 Z1425 91),(R Z5787 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,⟨Z3257,(R Z7633 u98 98),Z3257,Z3257⟩⟩,⟨⟨Z784,(R Z4869 u8 8),Z784,Z784⟩,⟨(R u91 Z1585 91),Z6080,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u118 Z2585 118),(R Z6974 u104 104),(R u118 Z2585 118),(R u118 Z2585 118)⟩,⟨Z3512,(R Z7735 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1014,Z5159,Z1014,Z1014⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6512,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2866 56),(R Z7358 u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4476 u36 36),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1254,(R Z5588 u36 36),Z1254,Z1254⟩,⟨(R u37 Z2278 37),Z6729,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3105,Z7481,Z3105,Z3105⟩⟩,⟨⟨Z687,(R Z4767 u8 8),Z687,Z687⟩,⟨(R Z1494 u85 85),Z5872,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2437,(R Z6859 u104 104),Z2437,Z2437⟩,⟨(R u56 Z3279 56),Z7654,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z811,(R Z4901 u8 8),Z811,Z811⟩,⟨Z1636,(R Z6264 u104 104),Z1636,Z1636⟩,⟨Z2642,(R Z6995 u98 98),Z2642,Z2642⟩,⟨Z3619,(R Z7764 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4012 u8 8) u36 36),Z184,Z184⟩,⟨Z1035,Z5201,Z1035,Z1035⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6556 u98 98),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u121 Z2935 121),Z7400,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4560 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u74 Z1350 74),Z5675,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2341,(R Z6783 u98 98),Z2341,Z2341⟩,⟨Z3158,(R Z7514 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z712,(R Z4814 u8 8),Z712,Z712⟩,⟨Z1512,(R Z5992 u98 98),Z1512,Z1512⟩,⟨(R u44 Z2453 44),Z6921,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3312 u120 120),Z7681,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z827,(R Z5014 u36 36),Z827,Z827⟩,⟨Z1655,(R Z6318 u104 104),Z1655,Z1655⟩,⟨Z2676,Z7022,Z2676,Z2676⟩,⟨Z3666,(R Z7803 u104 104),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R Z7810 u104 104),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5026,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6342,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2688,Z7029,Z2688,Z2688⟩⟩,⟨⟨Z189,(R Z4032 u8 8),Z189,Z189⟩,⟨Z1040,Z5282,Z1040,Z1040⟩,⟨(R u121 Z2106 121),(R Z6570 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),Z7406,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4584 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),Z5700,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),Z6789,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3187,Z7521,Z3187,Z3187⟩⟩,⟨⟨Z717,(R Z4824 u8 8),Z717,Z717⟩,⟨(R u22 Z1518 22),Z6010,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2471,Z6927,Z2471,Z2471⟩,⟨Z3326,(R (R Z7689 u98 98) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z930 u86 86),Z5087,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1811,Z6388,Z1811,Z1811⟩,⟨(R u118 (R u101 Z2734 101) 118),Z7309,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨(R u71 Z335 71),Z4164,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u21 Z1152 21),(R Z5376 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2172 44),(R Z6622 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2973 121),Z7438,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4676,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1395 27),(R Z5763 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R Z6821 u104 104),Z2382,Z2382⟩,⟨Z3219,(R Z7542 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u71 Z764 71),(R Z4852 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1552 u86 86),(R Z6061 u98 98),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2541,(R Z6949 u98 98),Z2541,Z2541⟩,⟨Z3446,(R Z7711 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z980 91),Z5137,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6478,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2815 56),(R Z7343 u98 98),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z393,(R Z4384 u36 36),Z393,Z393⟩,⟨(R u56 Z1219 56),Z5410,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2230 44),Z6715,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7459,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4755 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1430 91),Z5809,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,(R Z6844 u98 98),Z2421,Z2421⟩,⟨Z3263,Z7639,Z3263,Z3263⟩⟩,⟨⟨(R Z799 u8 8),(R Z4878 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z6094,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2613,Z6981,Z2613,Z2613⟩,⟨Z3568,(R (R Z7742 u98 98) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3882,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1022,Z5175,Z1022,Z1022⟩,⟨(R u37 Z1959 37),Z6526,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2877 56),Z7368,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4516 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5608 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),Z6768,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3118 57),Z7501,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z701,(R Z4776 u8 8),Z701,Z701⟩,⟨Z1500,Z5956,Z1500,Z1500⟩,⟨(R u44 Z2442 44),Z6872,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3291,(R Z7661 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z816,Z4924,Z816,Z816⟩,⟨Z1644,Z6286,Z1644,Z1644⟩,⟨(R u56 Z2648 56),(R Z7001 u104 104),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3637,(R Z7772 u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R Z7817 u104 104),(R u1 Z16 1)⟩,⟨Z883,Z5065,Z883,Z883⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6356,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2695 u120 120),Z7036,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z193,Z4072,Z193,Z193⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5312,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2118 44),Z6586,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2944 121),Z7423,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4604,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R Z5710 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,Z6795,Z2365,Z2365⟩,⟨Z3194,(R Z7526 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R Z749 u7 7),(R Z4829 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1529,Z6026,Z1529,Z1529⟩,⟨(R Z2485 u104 104),Z6932,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3353,(R Z7695 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u86 86),Z5112,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1815,Z6400,Z1815,Z1815⟩,⟨(R u118 Z2796 118),Z7314,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4216 u36 36),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1183,Z5385,Z1183,Z1183⟩,⟨Z2209,Z6654,Z2209,Z2209⟩,⟨(R u121 Z2977 121),Z7443,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4724,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1402 27),(R Z5771 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z6828,Z2401,Z2401⟩,⟨Z3239,Z7553,Z3239,Z3239⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4860 u8 8) u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1559 27),Z6066,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u54 54),Z6954,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3470,Z7722,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,(R Z5149 u36 36),Z995,Z995⟩,⟨(R u101 Z1892 101),Z6490,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2853 u120 120),Z7348,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z429 u10 10),Z4424,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1244,(R Z5544 u36 36),Z1244,Z1244⟩,⟨(R u44 Z2239 44),Z6720,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3089,(R Z7464 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z674,(R Z4759 u8 8),Z674,Z674⟩,⟨(R u21 Z1461 21),Z5820,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2430,Z6850,Z2430,Z2430⟩,⟨(R u56 Z3269 56),(R (R Z7644 u98 98) u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4886 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1620,Z6238,Z1620,Z1620⟩,⟨Z2623,Z6986,Z2623,Z2623⟩,⟨Z3589,(R (R Z7747 u98 98) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z174,(R Z3980 u8 8),Z174,Z174⟩,⟨Z1028,Z5181,Z1028,Z1028⟩,⟨(R u37 Z1970 37),(R Z6536 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2915 57),(R Z7373 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4528,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1328 u10 10),Z5637,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2313 101),Z6773,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3138 121),Z7506,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z705,(R Z4783 u8 8),Z705,Z705⟩,⟨(R u22 Z1505 22),Z5974,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u44 Z2446 44),Z6877,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3297,(R Z7666 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z820,Z4982,Z820,Z820⟩,⟨Z1648,Z6302,Z1648,Z1648⟩,⟨(R u56 Z2654 56),Z7007,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3644,Z7785,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3745,Z7838,(R u65 Z22 65)⟩,⟨(R u22 Z901 22),Z5076,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6366,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,(R Z7297 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4092,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u22 (R u21 Z1100 21) 22),(R Z5353 u36 36),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u44 Z2129 44),Z6598,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2949 57),Z7428,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4632,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),Z5737,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2371,Z6800,Z2371,Z2371⟩,⟨(R u118 Z3199 118),(R Z7531 u104 104),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z754,(R (R Z4839 u8 8) u36 36),Z754,Z754⟩,⟨Z1539,Z6042,Z1539,Z1539⟩,⟨(R u57 Z2493 57),Z6937,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3373,Z7700,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z954 27),(R Z5117 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6456 u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u120 120),(R Z7333 u98 98),(R (R u118 (R Z2803 u86 86) 118) u120 120),(R (R u118 (R Z2803 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u71 Z380 71),Z4272,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R Z1196 u85 85),Z5397,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2219 u108 108),Z6668,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7448 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4735 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1422 91),(R Z5776 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,Z6833,Z2407,Z2407⟩,⟨Z3246,Z7559,Z3246,Z3246⟩⟩,⟨⟨Z780,(R (R Z4865 u8 8) u36 36),Z780,Z780⟩,⟨(R u27 Z1571 27),(R Z6071 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u118 Z2578 118),Z6971,(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3495,Z7729,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1005,(R Z5155 u36 36),Z1005,Z1005⟩,⟨(R u101 Z1898 101),(R Z6502 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2857 u120 120),(R (R Z7354 u98 98) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4452,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5584,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6725,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R Z3101 u108 108),Z7475,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z681,(R Z4763 u8 8),Z681,Z681⟩,⟨Z1477,Z5852,Z1477,Z1477⟩,⟨Z2434,Z6855,Z2434,Z2434⟩,⟨(R u56 Z3273 56),(R Z7650 u98 98),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z807,(R Z4891 u8 8),Z807,Z807⟩,⟨Z1628,(R Z6254 u98 98),Z1628,Z1628⟩,⟨Z2632,Z6991,Z2632,Z2632⟩,⟨Z3614,(R Z7758 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z181,(R Z4000 u8 8),Z181,Z181⟩,⟨Z1032,Z5191,Z1032,Z1032⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z6550 u98 98),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u121 Z2932 121),Z7384,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4548,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1332 u10 10),(R Z5663 u36 36),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u101 Z2322 101),Z6779,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3149 121),Z7511,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4794 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u22 Z1509 22),Z5986,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2450,Z6917,Z2450,Z2450⟩,⟨Z3306,Z7677,Z3306,Z3306⟩⟩,⟨⟨Z824,Z5005,Z824,Z824⟩,⟨Z1652,(R Z6312 u98 98),Z1652,Z1652⟩,⟨Z2662,(R Z7012 u104 104),Z2662,Z2662⟩,⟨Z3661,Z7790,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3752,Z7845,(R u65 Z27 65)⟩,⟨Z918,Z5082,Z918,Z918⟩,⟨(R Z1788 u36 36),Z6382,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7303,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4148,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u22 Z1107 22),(R Z5363 u36 36),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u74 Z2162 74),(R Z6610 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2953 57),Z7433,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4664,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1390 91),(R Z5754 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2378,Z6805,Z2378,Z2378⟩,⟨Z3203,Z7537,Z3203,Z3203⟩⟩,⟨⟨(R u71 Z759 71),(R Z4847 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R Z1548 u86 86),Z6054,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2525 121),Z6942,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3380,(R Z7706 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),Z5131,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6464 u104 104),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2807 56),Z7338,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u71 Z385 71),Z4296,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u56 Z1208 56),Z5402,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2224 44),Z6696,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7453 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,(R Z4748 u8 8),Z647,Z647⟩,⟨(R u91 Z1426 91),Z5789,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,Z6838,Z2415,Z2415⟩,⟨Z3258,Z7634,Z3258,Z3258⟩⟩,⟨⟨Z787,(R Z4871 u8 8),Z787,Z787⟩,⟨(R u91 Z1586 91),Z6082,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u98 98),Z6976,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3519,(R Z7736 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨Z1016,Z5162,Z1016,Z1016⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6514,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u56 Z2867 56),(R Z7360 u98 98),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z488 74),Z4480,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5591,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),Z6730,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),Z7482,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z691,(R Z4768 u8 8),Z691,Z691⟩,⟨(R Z1495 u85 85),Z5879,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,(R Z6861 u104 104),Z2438,Z2438⟩,⟨(R u56 Z3281 56),Z7655,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z812,(R Z4902 u8 8),Z812,Z812⟩,⟨Z1640,Z6270,Z1640,Z1640⟩,⟨Z2644,(R Z6996 u98 98),Z2644,Z2644⟩,⟨Z3620,(R Z7765 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z185,(R Z4016 u8 8),Z185,Z185⟩,⟨Z1036,Z5233,Z1036,Z1036⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6562 u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2936 121),(R Z7401 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4564 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1351,Z5677,Z1351,Z1351⟩,⟨Z2342,Z6784,Z2342,Z2342⟩,⟨Z3174,Z7516,Z3174,Z3174⟩⟩,⟨⟨Z713,(R (R Z4816 u8 8) u36 36),Z713,Z713⟩,⟨Z1513,Z5994,Z1513,Z1513⟩,⟨(R u44 Z2454 44),(R Z6922 u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3314 u120 120),Z7683,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z828,(R Z5018 u36 36),Z828,Z828⟩,⟨Z1656,(R Z6320 u104 104),Z1656,Z1656⟩,⟨Z2677,Z7023,Z2677,Z2677⟩,⟨Z3670,(R Z7804 u104 104),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38896 ok38896)
