import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s24434 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 999897532962947084) (lf 57349) (lf 57349)) (node (lf 1564823) (lf 8191291194421656813580) (lf 1564823) (lf 1564823)) (node (lf 1153045214564843680) (lf 1071944679627259936) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277151)) (node (node (lf 1812111379) (lf 135800423743520) (lf 1812111379) (lf 1812111379)) (node (lf 12819325087) (lf 1071953475719790606) (lf 12819325087) (lf 12819325087)) (node (lf 17248952529) (lf 122053039210538) (lf 17248952529) (lf 17248952529)) (lf 1116979578335592478)) (node (node (lf 1302559) (lf 1153024867290284083) (lf 1302559) (lf 1302559)) (node (lf 7449731143) (lf 8781442893991406600212) (lf 7449731143) (lf 7449731143)) (node (lf 141304358985919) (lf 8781650087062056714310) (lf 141304358985919) (lf 141304358985919)) (lf 1080969473349779520)) (node (node (lf 103915728511117) (lf 8781316788803793485836) (lf 103915728511117) (lf 103915728511117)) (node (lf 14967070875) (lf 8781541976481743814682) (lf 14967070875) (lf 14967070875)) (lf 3326221) (lf 1144019870012129344))) (node (node (node (lf 2483200005) (lf 98418102239246) (lf 2483200005) (lf 2483200005)) (node (lf 12953526441) (lf 81366276538382) (lf 12953526441) (lf 12953526441)) (node (lf 1925227) (lf 990895278289027108) (lf 1925227) (lf 1925227)) (lf 3359091)) (node (node (lf 10268893319) (lf 1071955128343183392) (lf 10268893319) (lf 10268893319)) (node (lf 106115691421857) (lf 999913472794427406) (lf 106115691421857) (lf 106115691421857)) (node (lf 1040503) (lf 8781541988576371720240) (lf 1040503) (lf 1040503)) (lf 1008905281906409524)) (node (node (lf 999903581619609754) (lf 1112510068198965328) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 123709085573265) (lf 8191291198819703324692) (lf 123709085573265) (lf 123709085573265)) (node (lf 70927023841377) (lf 8781650099156684619868) (lf 70927023841377) (lf 70927023841377)) (lf 783720903363379224)) (node (node (lf 104465417232550) (lf 6493974566855176880140) (lf 104465417232550) (lf 104465417232550)) (node (lf 105784551419033653416149022) (lf 87963749089312) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375401) (lf 8855301942174068244526))) (node (node (node (lf 11275468934) (lf 806232304161914900) (lf 11275468934) (lf 11275468934)) (node (lf 1548349) (lf 84669643309070) (lf 1548349) (lf 1548349)) (node (lf 69826438291503) (lf 120953527566372) (lf 69826438291503) (lf 69826438291503)) (lf 3441023)) (node (node (lf 1269787) (lf 114361222430762) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 6493947549655459119124) (lf 581699) (lf 581699)) (node (lf 17114833147) (lf 9445804919216218685488) (lf 17114833147) (lf 17114833147)) (lf 1144037459983581280)) (node (node (lf 123705863954577) (lf 135804585082974) (lf 123705863954577) (lf 123705863954577)) (node (lf 14765670548) (lf 7674566195271317061658) (lf 14765670548) (lf 14765670548)) (lf 141304359002305) (lf 1008900885134966814)) (node (node (lf 132504104607917) (lf 1152998479011020812) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690051153) (lf 1153009474127347744) (lf 53332690051153) (lf 53332690051153)) (lf 3424567) (lf 8855446079352376918102))) (node (node (node (lf 9961593097067773902854) (lf 806241100657721370) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1135012671898730676) (lf 114354578292750) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1974385) (lf 1071960072789655594) (lf 1974385) (lf 1974385)) (lf 864774700667502616)) (node (node (lf 4093861909) (lf 98418102730800) (lf 4093861909) (lf 4093861909)) (node (lf 647179) (lf 846758097832935444) (lf 647179) (lf 647179)) (node (lf 114852675792889672658419772) (lf 999902478617788476) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1080956279210246184)) (node (node (lf 6912548903) (lf 990868890009583628) (lf 6912548903) (lf 6912548903)) (node (lf 991329) (lf 7305703371390492999706) (lf 991329) (lf 991329)) (lf 9482770506747171569856) (lf 1008901985586118702)) (node (node (lf 33538661720085) (lf 8781442889593360089100) (lf 33538661720085) (lf 33538661720085)) (node (lf 8657838113) (lf 8117459193125526880288) (lf 8657838113) (lf 8657838113)) (lf 3195211) (lf 806229005090111500)))) (node (node (node (node (lf 286727) (lf 1071933684510515212) (lf 286727) (lf 286727)) (node (lf 2023575) (lf 8191345237617185357836) (lf 2023575) (lf 2023575)) (node (lf 16040911015) (lf 120952453414948) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 14161207443) (lf 891800691847618592) (lf 14161207443) (lf 14161207443)) (node (lf 17114325151) (lf 990895278289027086) (lf 17114325151) (lf 17114325151)) (node (lf 1153054011731607728) (lf 1153052355081388074) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1008898684836642856)) (node (node (lf 34636831121423) (lf 990900781685899334) (lf 34636831121423) (lf 34636831121423)) (node (lf 7449731087) (lf 8117414150532183326740) (lf 7449731087) (lf 7449731087)) (node (lf 140204578824415) (lf 9445804931310846591046) (lf 140204578824415) (lf 140204578824415)) (lf 1080981567977685078)) (node (node (lf 12617883788) (lf 693631311247785996) (lf 12617883788) (lf 12617883788)) (node (lf 8389369947) (lf 936833392136814618) (lf 8389369947) (lf 8389369947)) (lf 3260687) (lf 1144031964640034902))) (node (node (node (lf 4764852231) (lf 114361222430734) (lf 4764852231) (lf 4764852231)) (node (lf 16711622825) (lf 990873288056143886) (lf 16711622825) (lf 16711622825)) (node (lf 7315742763) (lf 936857579513495588) (lf 7315742763) (lf 7315742763)) (lf 3424633)) (node (node (lf 10671546503) (lf 108863664209956) (lf 10671546503) (lf 10671546503)) (node (lf 106115557171361) (lf 999920069864292366) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023655) (lf 936845486764720176) (lf 2023655) (lf 2023655)) (lf 1080969473014235200)) (node (node (lf 4362346527) (lf 1071971067906097203) (lf 4362346527) (lf 4362346527)) (node (lf 123159329751184) (lf 990873289130475540) (lf 123159329751184) (lf 123159329751184)) (node (lf 70927023808577) (lf 9445804943405474496604) (lf 70927023808577) (lf 70927023808577)) (lf 8265105198911463276568)) (node (node (lf 130854635823270) (lf 8117288045344570212364) (lf 130854635823270) (lf 130854635823270)) (node (lf 123710025162911) (lf 936836688792289312) (lf 123710025162911) (lf 123710025162911)) (lf 3162411) (lf 8855446057362144362542))) (node (node (node (lf 122891) (lf 846775146168942612) (lf 122891) (lf 122891)) (node (lf 4094124085) (lf 87963749056526) (lf 4094124085) (lf 4094124085)) (node (lf 110621361578709332299202606) (lf 130849266565156) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 11543904395)) (node (node (lf 6107389979) (lf 130853897093162) (lf 6107389979) (lf 6107389979)) (node (lf 6912925767) (lf 8117261028144852451348) (lf 6912925767) (lf 6912925767)) (node (lf 17114816747) (lf 891816087560699964) (lf 17114816747) (lf 17114816747)) (lf 1135043454868357240)) (node (node (lf 123708011454609) (lf 140749501890668) (lf 123708011454609) (lf 123708011454609)) (node (lf 122609976631495) (lf 8781370839695903424538) (lf 122609976631495) (lf 122609976631495)) (lf 141304358904001) (lf 7084333437505344225310)) (node (node (lf 8855234388183685070992) (lf 936825693676060684) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8657838175) (lf 8117360113933724549152) (lf 8657838175) (lf 8657838175)) (lf 3506491) (lf 9150666042126304673878))) (node (node (node (lf 10805715085) (lf 1112497969947000858) (lf 10805715085) (lf 10805715085)) (node (lf 1564735) (lf 108856349114382) (lf 1564735) (lf 1564735)) (node (lf 70926084202577) (lf 108858899480618) (lf 70926084202577) (lf 70926084202577)) (lf 1080947480969371672)) (node (node (lf 6241624091) (lf 1112519961656279088) (lf 6241624091) (lf 6241624091)) (node (lf 1925327) (lf 1071938082556903444) (lf 1925327) (lf 1925327)) (node (lf 139105067049149) (lf 1153024867290677308) (lf 139105067049149) (lf 139105067049149)) (lf 123156846215264)) (node (node (lf 15503581351) (lf 1152998479010840588) (lf 15503581351) (lf 15503581351)) (node (lf 1549304248956272664) (lf 792718204060696602) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3162371) (lf 1144009974407479342)) (node (node (lf 101167217918100) (lf 8117414146134136815628) (lf 101167217918100) (lf 101167217918100)) (node (lf 123710025212065) (lf 9445624766435030515744) (lf 123710025212065) (lf 123710025212065)) (lf 3178833) (lf 98415686270988)))) (node (node (node (node (lf 1138823) (lf 98416222961678) (lf 1138823) (lf 1138823)) (node (lf 8120639541) (lf 999876090338721804) (lf 8120639541) (lf 8120639541)) (node (lf 2040039) (lf 936845484885409828) (lf 2040039) (lf 2040039)) (lf 3309933)) (node (node (lf 10268876947) (lf 1112503467907874848) (lf 10268876947) (lf 10268876947)) (node (lf 35738221944865) (lf 1153024867290284046) (lf 35738221944865) (lf 35738221944865)) (node (lf 2056403) (lf 8191201142220318539824) (lf 2056403) (lf 2056403)) (lf 123156846174304)) (node (node (lf 88521357615255) (lf 108863664521286) (lf 88521357615255) (lf 88521357615255)) (node (lf 14966972615) (lf 9445579723841686962196) (lf 14966972615) (lf 14966972615)) (node (lf 9445881521099734106334) (lf 9445723872015111913552) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1135030261064368224)) (node (node (lf 26941189349391) (lf 7674539165976971395084) (lf 26941189349391) (lf 26941189349391)) (node (lf 138553499295962) (lf 990876587665358874) (lf 138553499295962) (lf 138553499295962)) (lf 3490079) (lf 1117024660526923888))) (node (node (node (lf 13355901063) (lf 135804584968206) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665754) (lf 1153002877057400846) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16779165931) (lf 1071965570347876388) (lf 16779165931) (lf 16779165931)) (lf 3219847)) (node (node (lf 1253401) (lf 12013371428) (lf 1253401) (lf 1253401)) (node (lf 106115288670369) (lf 122053039210510) (lf 106115288670369) (lf 106115288670369)) (node (lf 13872528070710259515448) (lf 990888682293264432) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1008923973604081750)) (node (node (lf 53330676293663) (lf 1153057308252569680) (lf 53330676293663) (lf 53330676293663)) (node (lf 1761491) (lf 1071938082557493268) (lf 1761491) (lf 1761491)) (node (lf 70926889590849) (lf 1153052355081388140) (lf 70926889590849) (lf 70926889590849)) (lf 8855446045267516456984)) (node (node (lf 62126769446959) (lf 9445453618654073847820) (lf 62126769446959) (lf 62126769446959)) (node (lf 9371954918371161194702) (lf 1071944679626670112) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326251) (lf 8855446060660679245876))) (node (node (node (lf 1269899) (lf 999897533499818004) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 936836688792256526) (lf 8389140541) (lf 8389140541)) (node (lf 140203773452463) (lf 936845484885409834) (lf 140203773452463) (lf 140203773452463)) (lf 117657408987222)) (node (node (lf 981886983952621706) (lf 1112492473865175088) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 126457663250566) (lf 720657307058569236) (lf 126457663250566) (lf 126457663250566)) (node (lf 9372081034554964132026) (lf 8191291220809935880252) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 1080947483117223960)) (node (node (lf 1008911880453030032) (lf 693631310173945868) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1108003719927611542) (lf 990876586591158298) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224751809) (lf 8265105202209998159902)) (node (node (lf 483379) (lf 1071933684510441484) (lf 483379) (lf 483379)) (node (lf 70925010329633) (lf 9445525687243228184608) (lf 70925010329633) (lf 70925010329633)) (lf 3375425) (lf 9372026976508780085344))) (node (node (node (lf 114909770817677) (lf 990890334647713818) (lf 114909770817677) (lf 114909770817677)) (node (lf 8523358271) (lf 130849266024462) (lf 8523358271) (lf 8523358271)) (node (lf 70926084186161) (lf 999913472794427434) (lf 70926084186161) (lf 70926084186161)) (lf 756691608145297438)) (node (node (lf 4093911053) (lf 936852081955274803) (lf 4093911053) (lf 4093911053)) (node (lf 1925259) (lf 81371108556820) (lf 1925259) (lf 1925259)) (node (lf 139104999932092) (lf 936857581392625734) (lf 139104999932092) (lf 139104999932092)) (lf 139649520631934)) (node (node (lf 1384615) (lf 666609713483513868) (lf 1384615) (lf 1384615)) (node (lf 6241869851) (lf 7674692296060883664922) (lf 6241869851) (lf 6241869851)) (lf 3318163) (lf 1008905284121002036)) (node (node (lf 1564857) (lf 9445579719443640451084) (lf 1564857) (lf 1564857)) (node (lf 141302345474257) (lf 8781587015776552484896) (lf 141302345474257) (lf 141302345474257)) (lf 3178841) (lf 891789696731340812)))) (node (node (node (node (lf 1335435) (lf 98417028366350) (lf 1335435) (lf 1335435)) (node (lf 12953526453) (lf 1152998479011610636) (lf 12953526453) (lf 12953526453)) (node (lf 1974441) (lf 1071953475719790628) (lf 1974441) (lf 1974441)) (lf 3285391)) (node (node (lf 1237015) (lf 999887084515123232) (lf 1237015) (lf 1237015)) (node (lf 70922862534689) (lf 108858899480590) (lf 70922862534689) (lf 70922862534689)) (node (lf 8389599349) (lf 7674737344151785357360) (lf 8389599349) (lf 8389599349)) (lf 837765197531136046)) (node (node (lf 122608365609119) (lf 1112519963132674118) (lf 122608365609119) (lf 122608365609119)) (node (lf 1712209) (lf 891794097328144404) (lf 1712209) (lf 1712209)) (node (lf 9408965512754617893054) (lf 1071971067906326608) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 1144046256412147824)) (node (node (lf 34637770743823) (lf 8781343810401557757964) (lf 34637770743823) (lf 34637770743823)) (node (lf 69825498701855) (lf 8781650062872800903194) (lf 69825498701855) (lf 69825498701855)) (lf 3326241) (lf 1144052855360962684))) (node (node (node (lf 11342651527) (lf 130853897093134) (lf 11342651527) (lf 11342651527)) (node (lf 138001528610971) (lf 846761396367736846) (lf 138001528610971) (lf 138001528610971)) (node (lf 200119438671981) (lf 114356457701412) (lf 200119438671981) (lf 200119438671981)) (lf 3441021)) (node (node (lf 10805780629) (lf 140749501890596) (lf 10805780629) (lf 10805780629)) (node (lf 7121298999747529801888) (lf 140746079174670) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8523849851) (lf 8781650074967428808752) (lf 8523849851) (lf 8523849851)) (lf 1080987063388209163)) (node (node (lf 10625756967207516225560) (lf 1071977669606621276) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1810643) (lf 720660605593452570) (lf 1810643) (lf 1810643)) (lf 116061638510497148122693696) (lf 7084306415907579953182)) (node (node (lf 1369155863667154984) (lf 936825693676011532) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 9371954918370892693662) (lf 990879885126090784) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326257) (lf 9372026958916594040896))) (node (node (node (lf 94567664820362) (lf 806232304564568090) (lf 94567664820362) (lf 94567664820362)) (node (lf 139100906021037) (lf 1071944679626637326) (lf 139100906021037) (lf 139100906021037)) (node (lf 8855513644349823500462) (lf 891816085010481194) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 138548129915004)) (node (node (lf 2214813709) (lf 1112503468981616688) (lf 2214813709) (lf 2214813709)) (node (lf 22012362822) (lf 8117288049742616723476) (lf 22012362822) (lf 22012362822)) (node (lf 70926889492541) (lf 8191345264005464424508) (lf 70926889492541) (lf 70926889492541)) (lf 963857191340261406)) (node (node (lf 1315073083908046852) (lf 792710503452491788) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8120967255) (lf 990876586591207450) (lf 8120967255) (lf 8120967255)) (lf 141303956250817) (lf 8855446048566051340318)) (node (node (lf 1532083) (lf 7674638245168773726220) (lf 1532083) (lf 1532083)) (node (lf 70925010313297) (lf 846764698124124192) (lf 70925010313297) (lf 70925010313297)) (lf 3211591) (lf 9372081032898448162936))) (node (node (node (lf 14027202705) (lf 135800021680154) (lf 14027202705) (lf 14027202705)) (node (lf 12953575599) (lf 936845484885409806) (lf 12953575599) (lf 12953575599)) (node (lf 16175194321) (lf 999920069864292394) (lf 16175194321) (lf 16175194321)) (lf 864777999202385950)) (node (node (lf 6241296397) (lf 990895284127760444) (lf 6241296397) (lf 6241296397)) (node (lf 6376005711) (lf 7674638249566820237332) (lf 6376005711) (lf 6376005711)) (node (lf 115457138711704186634747966) (lf 990900776921169990) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1116988374764159022)) (node (node (lf 10994520702000933650442) (lf 7674512144379207122956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16846135515) (lf 8781496940485470027802) (lf 16846135515) (lf 16846135515)) (lf 3195149) (lf 963875884916981824)) (node (node (lf 1564851) (lf 891789699281633292) (lf 1564851) (lf 1564851)) (node (lf 1153045214564942032) (lf 8781641058972081029152) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277149) (lf 1112503466565697548))))) (node (node (node (node (node (lf 286725) (lf 1112511163147206668) (lf 286725) (lf 286725)) (node (lf 2023615) (lf 936825695555420172) (lf 2023615) (lf 2023615)) (node (lf 1153045214430625952) (lf 9445804910420125663264) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3293535)) (node (node (lf 10134659219) (lf 98417028448288) (lf 10134659219) (lf 10134659219)) (node (lf 17114325179) (lf 1153018270220419086) (lf 17114325179) (lf 17114325179)) (node (lf 17248952497) (lf 1071978764487606314) (lf 17248952497) (lf 17248952497)) (lf 1134993976845107230)) (node (node (lf 18144022454287) (lf 1153024867290767420) (lf 18144022454287) (lf 18144022454287)) (node (lf 5302181903) (lf 9445525680646158417940) (lf 5302181903) (lf 5302181903)) (node (lf 141304358887647) (lf 9445732873716808532038) (lf 141304358887647) (lf 141304358887647)) (lf 1116998270368809024)) (node (node (lf 12617908397) (lf 9445399575458545303564) (lf 12617908397) (lf 12617908397)) (node (lf 14698569883) (lf 9445624763136495632410) (lf 14698569883) (lf 14698569883)) (lf 3162383) (lf 1008923975818674262))) (node (node (node (lf 1105927) (lf 135801497583630) (lf 1105927) (lf 1105927)) (node (lf 12953526425) (lf 792714901499052046) (lf 12953526425) (lf 12953526425)) (node (lf 7449976939) (lf 999902477677985828) (lf 7449976939) (lf 7449976939)) (lf 3539315)) (node (node (lf 14429659287) (lf 1071944680231256096) (lf 14429659287) (lf 14429659287)) (node (lf 106115691323553) (lf 114356457701390) (lf 106115691323553) (lf 106115691323553)) (node (lf 974951) (lf 9445624775231123537968) (lf 974951) (lf 974951)) (lf 1008908580441292858)) (node (node (lf 999903581619609750) (lf 1112511167710609488) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 132505178595473) (lf 936830093601931284) (lf 132505178595473) (lf 132505178595473)) (node (lf 70927023841345) (lf 9445732885811436437596) (lf 70927023841345) (lf 70927023841345)) (lf 864785696656195608)) (node (node (lf 130853696299174) (lf 6936696424625011425292) (lf 130853696299174) (lf 130853696299174)) (node (lf 105785658228184424664121374) (lf 792721498568949792) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408169) (lf 9298023799943902789678))) (node (node (node (lf 11275534470) (lf 98416223092756) (lf 11275534470) (lf 11275534470)) (node (lf 35738222026805) (lf 1071941381091704846) (lf 35738222026805) (lf 35738222026805)) (node (lf 110621361578709332567834702) (lf 1071977664975962148) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3309953)) (node (node (lf 2080595987) (lf 135803645329450) (lf 2080595987) (lf 2080595987)) (node (lf 680003) (lf 6936669407425293664276) (lf 680003) (lf 680003)) (node (lf 16980599019) (lf 7674737350748855124028) (lf 16980599019) (lf 16980599019)) (lf 1117024658312331376)) (node (node (lf 106113677861009) (lf 1112519964743286878) (lf 106113677861009) (lf 106113677861009)) (node (lf 1761367) (lf 8117288053041151606810) (lf 1761367) (lf 1761367)) (lf 141304358969569) (lf 1080958479173025822)) (node (node (lf 132503030833297) (lf 792710503452721164) (lf 132503030833297) (lf 132503030833297)) (node (lf 70925010329693) (lf 6936768493214165762080) (lf 70925010329693) (lf 70925010329693)) (lf 3506487) (lf 9150593984532266614870))) (node (node (node (lf 9961593105863866925062) (lf 1112485875318915098) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1135012671898730668) (lf 120952453365774) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 70926084202605) (lf 936857579513495594) (lf 70926084202605) (lf 70926084202605)) (lf 963853892469833752)) (node (node (lf 6241345557) (lf 135801498075184) (lf 6241345557) (lf 6241345557)) (node (lf 876635) (lf 891794094777729044) (lf 876635) (lf 876635)) (node (lf 114852675792889672658288700) (lf 8781650081564498575420) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 95669055520814)) (node (node (lf 11342766243) (lf 999876089398542348) (lf 11342766243) (lf 11342766243)) (node (lf 794649) (lf 7674638252865355120666) (lf 794649) (lf 794649)) (lf 9482770506746634698944) (lf 1080959579624177710)) (node (node (lf 93091568025198314593337364) (lf 9445525676248111906828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 70925010214945) (lf 8191246169420499304480) (lf 70925010214945) (lf 70925010214945)) (lf 3260747) (lf 806232303625043980)))) (node (node (node (node (lf 548871) (lf 1071955127001006092) (lf 548871) (lf 548871)) (node (lf 9076653869361316282518) (lf 990868891083964428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15503777959) (lf 7248101412) (lf 15503777959) (lf 15503777959)) (lf 3178861)) (node (node (lf 14161240211) (lf 891811143248035872) (lf 14161240211) (lf 14161240211)) (node (lf 9371810785588751483038) (lf 999902477677985806) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 111830139851395718072385586) (lf 7305757426680649449520) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 95669055479854)) (node (node (lf 52229017165839) (lf 999907980940656710) (lf 52229017165839) (lf 52229017165839)) (node (lf 14027448519) (lf 8191201126827155750932) (lf 14027448519) (lf 14027448519)) (node (lf 140204578824383) (lf 8191345275000580702288) (lf 140204578824383) (lf 140204578824383)) (lf 1117010364996714582)) (node (node (lf 103365905588364) (lf 6493947545257412608012) (lf 103365905588364) (lf 103365905588364)) (node (lf 1567320846489067610) (lf 8781587012478017601562) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3293455) (lf 1035951071141085280))) (node (node (node (lf 1237127) (lf 135803645329422) (lf 1237127) (lf 1237127)) (node (lf 16711622809) (lf 999880487445102606) (lf 16711622809) (lf 16711622809)) (node (lf 7449960491) (lf 990900775847247908) (lf 7449960491) (lf 7449960491)) (lf 3449251)) (node (node (lf 14429708439) (lf 135802974158884) (lf 14429708439) (lf 14429708439)) (node (lf 106115557105825) (lf 120953527566350) (lf 106115557105825) (lf 106115557105825)) (node (lf 2023639) (lf 8781587024572645507120) (lf 2023639) (lf 2023639)) (lf 1116998270033264704)) (node (node (lf 6509830175) (lf 1071971072536854608) (lf 6509830175) (lf 6509830175)) (node (lf 131955422773392) (lf 8781641052375011262484) (lf 131955422773392) (lf 131955422773392)) (node (lf 70927023743041) (lf 1071978764487721054) (lf 70927023743041) (lf 70927023743041)) (lf 8855401009271242670104)) (node (node (lf 1450033) (lf 8191075021639542636556) (lf 1450033) (lf 1450033)) (node (lf 123710025097375) (lf 990879885126041632) (lf 123710025097375) (lf 123710025097375)) (lf 3195179) (lf 9150593962542034059310))) (node (node (node (lf 221195) (lf 936847138716516372) (lf 221195) (lf 221195)) (node (lf 68723570860085) (lf 792721498568917006) (lf 68723570860085) (lf 68723570860085)) (node (lf 132507192090799) (lf 140746079174692) (lf 132507192090799) (lf 132507192090799)) (lf 95667176431662)) (node (node (lf 50029859659795) (lf 130849870561322) (lf 50029859659795) (lf 50029859659795)) (node (lf 98531217821735768159698950) (lf 8781343814799604269076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114816731) (lf 8781541995173441486908) (lf 17114816731) (lf 17114816731)) (lf 1144050654123114616)) (node (node (lf 1008894837821472912) (lf 140754065293420) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 122609976533143) (lf 792718200034066458) (lf 122609976533143) (lf 122609976533143)) (lf 141304358772929) (lf 8264925058224903012382)) (node (node (lf 8855301943827497287824) (lf 990868890009813004) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510338081) (lf 8191147090228696973344) (lf 6510338081) (lf 6510338081)) (lf 3522875) (lf 9372026971011221946454))) (node (node (node (lf 11879456909) (lf 936847139119169562) (lf 11879456909) (lf 11879456909)) (node (lf 4362592315) (lf 114354578341902) (lf 4362592315) (lf 4362592315)) (node (lf 70926084202545) (lf 1071965570347876394) (lf 70926084202545) (lf 70926084202545)) (lf 1116976279800709144)) (node (node (lf 2214764557) (lf 1153019922709741616) (lf 2214764557) (lf 2214764557)) (node (lf 1695883) (lf 891794094777778196) (lf 1695883) (lf 1695883)) (node (lf 141304224522429) (lf 9445804925813288452156) (lf 141304224522429) (lf 141304224522429)) (lf 131952939237488)) (node (node (lf 1384489) (lf 5682263784414951669772) (lf 1384489) (lf 1384489)) (node (lf 1794139) (lf 8781442897289941483546) (lf 1794139) (lf 1794139)) (lf 3195139) (lf 837768498280611892)) (node (node (lf 103366241173652) (lf 8191201122429109239820) (lf 103366241173652) (lf 103366241173652)) (node (lf 141302345490641) (lf 8117504229121800667168) (lf 141302345490641) (lf 141302345490641)) (lf 3211601) (lf 135799081615372)))) (node (node (node (node (lf 1204359) (lf 135799618306062) (lf 1204359) (lf 1204359)) (node (lf 4362543145) (lf 8781650055176219508748) (lf 4362543145) (lf 4362543145)) (node (lf 1892521) (lf 990888681219162148) (lf 1892521) (lf 1892521)) (lf 3342701)) (node (node (lf 12147925139) (lf 990879885126164512) (lf 12147925139) (lf 12147925139)) (node (lf 70922862567473) (lf 936857579513495566) (lf 70922862567473) (lf 70922862567473)) (node (lf 2056371) (lf 846773494217146416) (lf 2056371) (lf 2056371)) (lf 131952938975243)) (node (node (lf 105014166282395) (lf 108859637989446) (lf 105014166282395) (lf 105014166282395)) (node (lf 16040714439) (lf 7674737328758622568468) (lf 16040714439) (lf 16040714439)) (node (lf 9445881521099734106302) (lf 999913473734066256) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1144037460319125600)) (node (node (lf 61026184060971) (lf 8117261023746805940236) (lf 61026184060971) (lf 61026184060971)) (node (lf 1826911) (lf 8781641055673546145818) (lf 1826911) (lf 1826911)) (lf 3178785) (lf 1135039059036438640))) (node (node (node (lf 13356032135) (lf 12013371406) (lf 13356032135) (lf 13356032135)) (node (lf 105016045559963) (lf 720660604922314766) (lf 105016045559963) (lf 105016045559963)) (node (lf 200118633341034) (lf 1153030364848504868) (lf 200118633341034) (lf 200118633341034)) (lf 3375485)) (node (node (lf 2214797333) (lf 16576774180) (lf 2214797333) (lf 2214797333)) (node (lf 141300197695665) (lf 1071978764487606286) (lf 141300197695665) (lf 141300197695665)) (node (lf 17249018041) (lf 8781641067768174051376) (lf 17249018041) (lf 17249018041)) (lf 1080981565829988363)) (node (node (lf 4362346521) (lf 999920075568562268) (lf 4362346521) (lf 4362346521)) (node (lf 1794259) (lf 1153002877058121748) (lf 1794259) (lf 1794259)) (lf 70926889525313) (lf 9150593950447406153752)) (node (node (lf 62126769446953) (lf 792710503452672012) (lf 62126769446953) (lf 62126769446953)) (node (lf 8265145767599913156766) (lf 792721498568998944) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178801) (lf 9150666023434607001652))) (node (node (node (lf 1155085) (lf 98416223682580) (lf 1155085) (lf 1155085)) (node (lf 11658900736126696767540) (lf 990879885126008846) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 131407143362735) (lf 990888681219162154) (lf 131407143362735) (lf 131407143362735)) (lf 123154967126112)) (node (node (lf 981886983751221386) (lf 891811144321777712) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 126458200121478) (lf 6493974571253223391252) (lf 126458200121478) (lf 126458200121478)) (node (lf 2072701) (lf 936852083834486844) (lf 2072701) (lf 2072701)) (lf 1116976280136253464)) (node (node (lf 1335331) (lf 720652908340822028) (lf 1335331) (lf 1335331)) (node (lf 1108007568553853078) (lf 84669643391002) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304224686273) (lf 8486466131094915432478)) (node (node (lf 417827) (lf 1152998479011069964) (lf 417827) (lf 417827)) (node (lf 6510321745) (lf 7674692299359418548256) (lf 6510321745) (lf 6510321745)) (lf 3440961) (lf 9298276037806919712880))) (node (node (node (lf 114910844559501) (lf 1112510064575086618) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228341791) (lf 140746078633998) (lf 4228341791) (lf 4228341791)) (node (lf 62129722499121) (lf 114356457701418) (lf 62129722499121) (lf 62129722499121)) (lf 94568604327966)) (node (node (lf 6241394701) (lf 936852088599216188) (lf 6241394701) (lf 6241394701)) (node (lf 128657491869834) (lf 1071938082556952596) (lf 128657491869834) (lf 128657491869834)) (node (lf 140754468700348) (lf 8781587036667273412678) (lf 140754468700348) (lf 140754468700348)) (lf 864786795630952494)) (node (node (lf 12416589993) (lf 6493920523659648335884) (lf 12416589993) (lf 12416589993)) (node (lf 6376087579) (lf 8117414153830718210074) (lf 6376087579) (lf 6376087579)) (lf 3326211) (lf 1116991675178090548)) (node (node (lf 1515687) (lf 7674737324360576057356) (lf 1515687) (lf 1515687)) (node (lf 123709890896033) (lf 9445669802431304302624) (lf 123709890896033) (lf 123709890896033)) (lf 3227993) (lf 891811141905858572)))) (node (node (node (node (lf 89070240874630) (lf 135800423710734) (lf 89070240874630) (lf 89070240874630)) (node (lf 12416622761) (lf 9445804899425009385484) (lf 12416622761) (lf 12416622761)) (node (lf 2039977) (lf 1153018270220419108) (lf 2039977) (lf 2039977)) (lf 3309935)) (node (node (lf 2080563219) (lf 999897534305124384) (lf 2080563219) (lf 2080563219)) (node (lf 70922862469153) (lf 1071965570347876366) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121131061) (lf 8117459201921619902512) (lf 8121131061) (lf 8121131061)) (lf 1008901983371526190)) (node (node (lf 122606218076311) (lf 1153030368271532102) (lf 122606218076311) (lf 122606218076311)) (node (lf 7584096337) (lf 8781541973183208931348) (lf 7584096337) (lf 7584096337)) (node (lf 2105473) (lf 1153035862406955088) (lf 2105473) (lf 2105473)) (lf 1144050654458658936)) (node (node (lf 61026049810447) (lf 9445426597056309575692) (lf 61026049810447) (lf 61026049810447)) (node (lf 69825364451359) (lf 1071941381092376602) (lf 69825364451359) (lf 69825364451359)) (lf 3195173) (lf 8855247898978539700270))) (node (node (node (lf 11342651537) (lf 135805658841102) (lf 11342651537) (lf 11342651537)) (node (lf 855787295844221082) (lf 891797393312530446) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1957999) (lf 1071971067906097188) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 12416393365) (lf 98418102239274) (lf 12416393365) (lf 12416393365)) (node (lf 9445602264933595480224) (lf 1153052355081388046) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8389615675) (lf 9445732861622180626480) (lf 8389615675) (lf 8389615675)) (lf 1080987063388209219)) (node (node (lf 88521357598865) (lf 1071977665580089436) (lf 88521357598865) (lf 88521357598865)) (node (lf 14832787605) (lf 6493974574551758274586) (lf 14832787605) (lf 14832787605)) (lf 141304359002361) (lf 8855193846986918133790)) (node (node (lf 132503030849709) (lf 999876089398722572) (lf 132503030849709) (lf 132503030849709)) (node (lf 9371950412022486253726) (lf 999887084515049504) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3391797) (lf 9298276011418640646208))) (node (node (node (lf 11543879818) (lf 1112477079225761818) (lf 11543879818) (lf 11543879818)) (node (lf 106115557138605) (lf 1153009474127265806) (lf 106115557138605) (lf 106115557138605)) (node (lf 9372026984762365821102) (lf 936852081955274794) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 139647641542782)) (node (node (lf 4093911067) (lf 990890336124108848) (lf 4093911067) (lf 4093911067)) (node (lf 647235) (lf 720657311487754260) (lf 647235) (lf 647235)) (node (lf 70926889361469) (lf 990895279363031100) (lf 70926889361469) (lf 70926889361469)) (lf 1134993977180651550)) (node (node (lf 1315079680977813508) (lf 846753699786244108) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 991319) (lf 999883785980166170) (lf 991319) (lf 991319)) (lf 141303956119745) (lf 963864889532268584)) (node (node (lf 1466531) (lf 8117360102938608271372) (lf 1466531) (lf 1466531)) (node (lf 53332555735073) (lf 8781496943784004911136) (lf 53332555735073) (lf 53332555735073)) (lf 3424585) (lf 98415686041612))) (node (node (node (lf 114910844690577) (lf 1071955127940530202) (lf 114910844690577) (lf 114910844690577)) (node (lf 12953575583) (lf 990888681219162126) (lf 12953575583) (lf 12953575583)) (node (lf 16175194289) (lf 120953527566378) (lf 16175194289) (lf 16175194289)) (lf 963857191004717086)) (node (node (lf 6241624085) (lf 1112511166368432188) (lf 6241624085) (lf 6241624085)) (node (lf 7449747535) (lf 8117360107336654782484) (lf 7449747535) (lf 7449747535)) (node (lf 115457138711704186634616894) (lf 8781641079862801956934) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1144009972528431150)) (node (node (lf 10994736874783047434250) (lf 8117234002149041668108) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832853147) (lf 7674737332057157451802) (lf 14832853147) (lf 14832853147)) (lf 3244301) (lf 1080969475228827712)) (node (node (lf 1466535) (lf 8781541968785162420236) (lf 1466535) (lf 1466535)) (node (lf 1013431976714698912) (lf 999887085454999584) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293533) (lf 990890333708189708))))) (node (node (node (node (node (lf 548869) (lf 98415686811660) (lf 548869) (lf 548869)) (node (lf 1368215) (lf 8781587004781436207116) (lf 1368215) (lf 1368215)) (node (lf 1892455) (lf 108856349114404) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 10403094675) (lf 806241101060374560) (lf 10403094675) (lf 10403094675)) (node (lf 12819226783) (lf 891816085010481166) (lf 12819226783) (lf 12819226783)) (node (lf 16174948529) (lf 130849266565162) (lf 16174948529) (lf 16174948529)) (lf 1144001176099864606)) (node (node (lf 52229017165851) (lf 936857586157355078) (lf 52229017165851) (lf 52229017165851)) (node (lf 7449862223) (lf 7305757411287486660628) (lf 7449862223) (lf 7449862223)) (node (lf 141304358887615) (lf 1071965570348187718) (lf 141304358887615) (lf 141304358887615)) (lf 1144019868133081152)) (node (node (lf 11812577420) (lf 5903651734897633214476) (lf 11812577420) (lf 11812577420)) (node (lf 16846119067) (lf 8117504225823265783834) (lf 16846119067) (lf 16846119067)) (lf 3211535) (lf 1080981569856733270))) (node (node (node (lf 1543626759) (lf 108863664209934) (lf 1543626759) (lf 1543626759)) (node (lf 16711688377) (lf 891794094777597966) (lf 16711688377) (lf 16711688377)) (node (lf 7315742819) (lf 103361341259812) (lf 7315742819) (lf 7315742819)) (lf 3252619)) (node (node (lf 10671546515) (lf 1112519960582537248) (lf 10671546515) (lf 10671546515)) (node (lf 141300197744817) (lf 1071971067906097166) (lf 141300197744817) (lf 141300197744817)) (node (lf 2040055) (lf 8117504237917893689392) (lf 2040055) (lf 2040055)) (lf 963875882702389312)) (node (node (lf 999903581552459926) (lf 114361222660176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 132506252353681) (lf 8781587009179482718228) (lf 132506252353681) (lf 132506252353681)) (node (lf 70927023808625) (lf 1071977664976093276) (lf 70927023808625) (lf 70927023808625)) (lf 963864888458526744)) (node (node (lf 130854635831471) (lf 7305631306099873546252) (lf 130854635831471) (lf 130854635831471)) (node (lf 105785658228184424395685918) (lf 846764694902702112) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424553) (lf 8265105211006091182126))) (node (node (node (lf 11275534480) (lf 98416223141908) (lf 11275534480) (lf 11275534480)) (node (lf 4362575931) (lf 1153006175592333326) (lf 4362575931) (lf 4362575931)) (node (lf 110620845065368920025317422) (lf 122053039210532) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 83572548526104)) (node (node (lf 3959676955) (lf 12013371434) (lf 3959676955) (lf 3959676955)) (node (lf 811075) (lf 7305604288900155785236) (lf 811075) (lf 811075)) (node (lf 16980599003) (lf 8117459208518689669180) (lf 16980599003) (lf 16980599003)) (lf 1117024657037197379)) (node (node (lf 123705863905425) (lf 130853897093228) (lf 123705863905425) (lf 123705863905425)) (node (lf 6376054867) (lf 8191075029336124031002) (lf 6376054867) (lf 6376054867)) (lf 141304358969537) (lf 1116987276192055326)) (node (node (lf 7084346957107568115856) (lf 846753699786473484) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53332690051105) (lf 7305703374689027883040) (lf 53332690051105) (lf 53332690051105)) (lf 3391803) (lf 9298167937122211463254))) (node (node (node (lf 9961593105864873598986) (lf 1112492472388780058) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1135011022429913260) (lf 122052099211278) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129856946257) (lf 990900775847247914) (lf 62129856946257) (lf 62129856946257)) (lf 1008889888743620632)) (node (node (lf 4093861901) (lf 1071953475719815216) (lf 4093861901) (lf 4093861901)) (node (lf 12175328519692063621130) (lf 936830091722522644) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141304224768221) (lf 9445732868219250393148) (lf 141304224768221) (lf 141304224768221)) (lf 105564660170816)) (node (node (lf 11342766215) (lf 76973061816332) (lf 11342766215) (lf 11342766215)) (node (lf 8120967193) (lf 8117360110635189665818) (lf 8120967193) (lf 8120967193)) (lf 9482770504547611443392) (lf 1116988376643207214)) (node (node (lf 103916265447573) (lf 7305757406889440149516) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025212113) (lf 891800694397911072) (lf 123710025212113) (lf 123710025212113)) (lf 3293515) (lf 98415686221836)))) (node (node (node (node (lf 548899) (lf 1112519959240359948) (lf 548899) (lf 548899)) (node (lf 4362543157) (lf 8781641047976964751372) (lf 4362543157) (lf 4362543157)) (node (lf 1108016365720617126) (lf 130849266024484) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195245)) (node (node (lf 7748434236364146507923) (lf 1112497970349654048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 103361341259790) (lf 1581121) (lf 1581121)) (node (lf 2056439) (lf 7674692308155511570480) (lf 2056439) (lf 2056439)) (lf 98967590363188)) (node (node (lf 52228882915343) (lf 1112511167039520838) (lf 52228882915343) (lf 52228882915343)) (node (lf 14966989007) (lf 846758101054357524) (lf 14966989007) (lf 14966989007)) (node (lf 140204578693311) (lf 990906274479308880) (lf 140204578693311) (lf 140204578693311)) (lf 1035951069262037088)) (node (node (lf 1433647) (lf 6936669403027247153164) (lf 1433647) (lf 1433647)) (node (lf 15101305051) (lf 9445669799132769419290) (lf 15101305051) (lf 15101305051)) (lf 3326223) (lf 1080987067414872160))) (node (node (node (lf 1368199) (lf 120958292295694) (lf 1368199) (lf 1368199)) (node (lf 1531963) (lf 81371108376590) (lf 1531963) (lf 1531963)) (node (lf 8255266859) (lf 999907975236206628) (lf 8255266859) (lf 8255266859)) (lf 3506553)) (node (node (lf 14429642887) (lf 114361222430756) (lf 14429642887) (lf 14429642887)) (node (lf 141300197728433) (lf 1071977664975962126) (lf 141300197728433) (lf 141300197728433)) (node (lf 2039929) (lf 9445669811227397324848) (lf 2039929) (lf 2039929)) (lf 1135012668542779456)) (node (node (lf 35736342749209) (lf 1112519963803762768) (lf 35736342749209) (lf 35736342749209)) (node (lf 1080987069898670224) (lf 999880488385232916) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 70927023611969) (lf 1153043558988349534) (lf 70927023611969) (lf 70927023611969)) (lf 9150548914451132366872)) (node (node (lf 35737416622121) (lf 720652913441243148) (lf 35737416622121) (lf 35737416622121)) (node (lf 140202833862815) (lf 999887084515000352) (lf 140202833862815) (lf 140202833862815)) (lf 3244331) (lf 9150666020136072118318))) (node (node (node (lf 352267) (lf 1112503467102568468) (lf 352267) (lf 352267)) (node (lf 8389107771) (lf 846764694902669326) (lf 8389107771) (lf 8389107771)) (node (lf 140203907735783) (lf 846773490995822634) (lf 140203907735783) (lf 140203907735783)) (lf 102264246198330)) (node (node (lf 837756402512576650) (lf 140749501890602) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 126458200178887) (lf 9445426601454356086804) (lf 126458200178887) (lf 126458200178887)) (node (lf 17114816699) (lf 9445624781828193304636) (lf 17114816699) (lf 17114816699)) (lf 1144052853146370172)) (node (node (lf 1008911880453079192) (lf 1153057310265835630) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1108007568553951430) (lf 891797393312612378) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224751857) (lf 8855220868584682405918)) (node (node (lf 8855301943827363070096) (lf 999876089398771724) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 70925010329681) (lf 792721502595579936) (lf 70925010329681) (lf 70925010329681)) (lf 3277117) (lf 9150666047623862812768))) (node (node (node (lf 14026940557) (lf 1112503467505221658) (lf 14026940557) (lf 14026940557)) (node (lf 4362592303) (lf 120952453414926) (lf 4362592303) (lf 4362592303)) (node (lf 62129856716849) (lf 1153030364848504874) (lf 62129856716849) (lf 62129856716849)) (lf 1134990678310223896)) (node (node (lf 4093911061) (lf 1153057306105086000) (lf 4093911061) (lf 4093911061)) (node (lf 1925339) (lf 936830091722571796) (lf 1925339) (lf 1925339)) (node (lf 140754468946140) (lf 8117504250012521594950) (lf 140754468946140) (lf 140754468946140)) (lf 136350985748600)) (node (node (lf 1333096279248805926) (lf 5903624713299868942348) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 6376104027) (lf 9445525683944693301274) (lf 6376104027) (lf 6376104027)) (lf 3227907) (lf 864790096044884020)) (node (node (lf 93696104730989123072213014) (lf 846753703007846412) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025113761) (lf 8191291205416773091360) (lf 123710025113761) (lf 123710025113761)) (lf 3293521) (lf 806241099718197260)))) (node (node (node (node (lf 1335431) (lf 98416625664014) (lf 1335431) (lf 1335431)) (node (lf 4362543129) (lf 9445732841830971326476) (lf 4362543129) (lf 4362543129)) (node (lf 16175128745) (lf 999895880608120868) (lf 16175128745) (lf 16175128745)) (lf 3162479)) (node (node (lf 12147957909) (lf 990890335050367008) (lf 12147957909) (lf 12147957909)) (node (lf 70922862567457) (lf 990900775847247886) (lf 70922862567457) (lf 70922862567457)) (node (lf 1728691) (lf 8781496952580097933360) (lf 1728691) (lf 1728691)) (lf 131952939196528)) (node (node (lf 122606352326811) (lf 135802974470214) (lf 122606352326811) (lf 122606352326811)) (node (lf 16040845519) (lf 8117459186528457113620) (lf 16040845519) (lf 16040845519)) (node (lf 9445881521099733975230) (lf 8781650092559614853200) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1117024658647875696)) (node (node (lf 61026184060943) (lf 8191048000041778364428) (lf 61026184060943) (lf 61026184060943)) (node (lf 69825498701911) (lf 9445723842328297963546) (lf 69825498701911) (lf 69825498701911)) (lf 3211553) (lf 1135043457082949752))) (node (node (node (lf 10268844167) (lf 16576774158) (lf 10268844167) (lf 10268844167)) (node (lf 138001528627387) (lf 84664811470862) (lf 138001528627387) (lf 138001528627387)) (node (lf 1639378441600868458) (lf 990906273405468708) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3391869)) (node (node (lf 10268893333) (lf 130849266098212) (lf 10268893333) (lf 10268893333)) (node (lf 141300197695649) (lf 1153043558988234766) (lf 141300197695649) (lf 141300197695649)) (node (lf 140754200477880) (lf 9445723854422925869104) (lf 140754200477880) (lf 140754200477880)) (lf 1080981567642140758)) (node (node (lf 6510092321) (lf 120958292426844) (lf 6510092321) (lf 6510092321)) (node (lf 1728659) (lf 9445804903823055896596) (lf 1728659) (lf 1728659)) (lf 70926621089857) (lf 9150666008041444212760)) (node (node (lf 1369155862660497448) (lf 846753699786424332) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9371954918371161194654) (lf 891800691847544864) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3211569) (lf 9150666030031676768320))) (node (node (node (lf 147335430619140) (lf 135799619026964) (lf 147335430619140) (lf 147335430619140)) (node (lf 106115557187757) (lf 999887084514967566) (lf 106115557187757) (lf 106115557187757)) (node (lf 9372026984762366017742) (lf 96764271394858) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 131951060148336)) (node (node (lf 8043618172539877081226) (lf 1112497971423395888) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1035945575865442438) (lf 7305631310497920057364) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 68727732019293) (lf 8781587031169715273788) (lf 68727732019293) (lf 68727732019293)) (lf 810734804009386014)) (node (node (lf 2885984291) (lf 76968229978124) (lf 2885984291) (lf 2885984291)) (node (lf 9076798001593970114710) (lf 891797393312661530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304224555201) (lf 8855401012569777553438)) (node (node (lf 417811) (lf 6936768482219049484300) (lf 417811) (lf 417811)) (node (lf 8657838173) (lf 8117414157129253093408) (lf 8657838173) (lf 8657838173)) (lf 3547567) (lf 9372063014101892137072))) (node (node (node (lf 11879587985) (lf 999897533902471194) (lf 11879587985) (lf 11879587985)) (node (lf 8523341855) (lf 846773490995822606) (lf 8523341855) (lf 8523341855)) (node (lf 70926083956785) (lf 1071971067906097194) (lf 70926083956785) (lf 70926083956785)) (lf 783713205909569566)) (node (node (lf 6241624097) (lf 936852084572684348) (lf 6241624097) (lf 6241624097)) (node (lf 1695823) (lf 6936768486617095995412) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 9445669823322025230406) (lf 2089087) (lf 2089087)) (lf 1008901983707070510)) (node (node (lf 1450153) (lf 6936642381429482881036) (lf 1450153) (lf 1450153)) (node (lf 14967087323) (lf 8191201130125690634266) (lf 14967087323) (lf 14967087323)) (lf 3383707) (lf 864793394579767354)) (node (node (lf 1515671) (lf 8117459182130410602508) (lf 1515671) (lf 1515671)) (node (lf 141302345474209) (lf 8191345248612301635616) (lf 141302345474209) (lf 141302345474209)) (lf 3178845) (lf 1112497969007476748)))) (node (node (node (node (lf 1409392645) (lf 12012781582) (lf 1409392645) (lf 1409392645)) (node (lf 12416622745) (lf 693635708220506126) (lf 12416622745) (lf 12416622745)) (node (lf 16712081577) (lf 891816085010481188) (lf 16712081577) (lf 16712081577)) (lf 3342703)) (node (node (lf 10268893331) (lf 98417028988960) (lf 10268893331) (lf 10268893331)) (node (lf 96718788228421268288241712) (lf 1153030364848504846) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8389566517) (lf 8191246178216592326704) (lf 8389566517) (lf 8389566517)) (lf 1080959577409585198)) (node (node (lf 855771900802187414) (lf 1153057307581481030) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1513271053890756686) (lf 9445624759837960749076) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70927023841401) (lf 9445804936808404729936) (lf 70927023841401) (lf 70927023841401)) (lf 1144052853481914492)) (node (node (lf 131403519221927) (lf 720652908609404940) (lf 131403519221927) (lf 131403519221927)) (node (lf 69825364418591) (lf 1153006175593005082) (lf 69825364418591) (lf 69825364418591)) (lf 3227941) (lf 9297969756748374245422))) (node (node (node (lf 92369178460294) (lf 140749501890574) (lf 92369178460294) (lf 92369178460294)) (node (lf 1126004373065261234) (lf 936833390257324046) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69826572574823) (lf 1153035862406725668) (lf 69826572574823) (lf 69826572574823)) (lf 3383707)) (node (node (lf 12416458905) (lf 108863664209962) (lf 12416458905) (lf 12416458905)) (node (lf 9445602264933327044768) (lf 5903651739295679725588) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523833435) (lf 1071953475720282160) (lf 8523833435) (lf 8523833435)) (lf 1117015862219309152)) (node (node (lf 106113677910169) (lf 1112519964609069148) (lf 106113677910169) (lf 106113677910169)) (node (lf 1728661) (lf 6936696432321592819738) (lf 1728661) (lf 1728661)) (lf 141304359002353) (lf 783720903766032414)) (node (node (lf 97318390276241) (lf 76973061996556) (lf 97318390276241) (lf 97318390276241)) (node (lf 1843297) (lf 87968178323488) (lf 1843297) (lf 1843297)) (lf 3473717) (lf 9372062987713613070400))) (node (node (node (lf 25840603750407) (lf 98416625745946) (lf 25840603750407) (lf 25840603750407)) (node (lf 139101174472877) (lf 96760244764686) (lf 139101174472877) (lf 139101174472877)) (node (lf 9372026984762097385646) (lf 999902477677985834) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 711652313336627224)) (node (node (lf 6241394715) (lf 1112510066051481648) (lf 6241394715) (lf 6241394715)) (node (lf 745551) (lf 8781370836397368541204) (lf 745551) (lf 745551)) (node (lf 68727329366109) (lf 8781641074365243818044) (lf 68727329366109) (lf 68727329366109)) (lf 783718703803252776)) (node (node (lf 1368103) (lf 891789696731037708) (lf 1368103) (lf 1368103)) (node (lf 712729) (lf 1153006175592464410) (lf 712729) (lf 712729)) (lf 9482770506747171700960) (lf 7896071247040891846696)) (node (node (lf 1466515) (lf 8191147079233580695564) (lf 1466515) (lf 1466515)) (node (lf 8657838161) (lf 9445579730438756728864) (lf 8657838161) (lf 8657838161)) (lf 3490121) (lf 135799081385996))) (node (node (node (lf 936845490254913676) (lf 1153057304628690970) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 17114341567) (lf 999895880608120846) (lf 17114341567) (lf 17114341567)) (node (lf 141303419363537) (lf 1071977664975962154) (lf 141303419363537) (lf 141303419363537)) (lf 1008893187278503966)) (node (node (lf 6241624077) (lf 103366106382396) (lf 6241624077) (lf 6241624077)) (node (lf 5436465167) (lf 8191147083631627206676) (lf 5436465167) (lf 5436465167)) (node (lf 141304358985967) (lf 9445723866517553774662) (lf 141304358985967) (lf 141304358985967)) (lf 837768496401563700)) (node (node (lf 10994736881380318601226) (lf 8191020978444014092300) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14967070931) (lf 8117459189826991996954) (lf 14967070931) (lf 14967070931)) (lf 3260685) (lf 1116998272247857216)) (node (node (lf 1466519) (lf 9445624755439914237964) (lf 1466519) (lf 1466519)) (node (lf 1153045214564941984) (lf 8781650066171335786528) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162463) (lf 1112510063635562508))))) (node (node (node (node (node (lf 90119) (lf 135799082156044) (lf 90119) (lf 90119)) (node (lf 2023591) (lf 9445669791436188024844) (lf 2023591) (lf 2023591)) (node (lf 16040911047) (lf 114354578341924) (lf 16040911047) (lf 16040911047)) (lf 3342687)) (node (node (lf 10403111059) (lf 1112485875721568288) (lf 10403111059) (lf 10403111059)) (node (lf 17114325167) (lf 936852081955274766) (lf 17114325167) (lf 17114325167)) (node (lf 141303419117745) (lf 140746079174698) (lf 141303419117745) (lf 141303419117745)) (lf 94569275416616)) (node (node (lf 18144022421519) (lf 1112503470458011718) (lf 18144022421519) (lf 18144022421519)) (node (lf 6375989263) (lf 7674692292762348781588) (lf 6375989263) (lf 6375989263)) (node (lf 141304358756543) (lf 1153030364848816198) (lf 141304358756543) (lf 141304358756543)) (lf 1008923973939626070)) (node (node (lf 103365905588364) (lf 693631310845132812) (lf 103365905588364) (lf 103365905588364)) (node (lf 1810525) (lf 8191291202118238208026) (lf 1810525) (lf 1810525)) (lf 3244303) (lf 1117010366875762774))) (node (node (node (lf 2617368583) (lf 135802974158862) (lf 2617368583) (lf 2617368583)) (node (lf 12416524441) (lf 936830091722391566) (lf 12416524441) (lf 12416524441)) (node (lf 8255283307) (lf 1153024867290284068) (lf 8255283307) (lf 8255283307)) (lf 3408249)) (node (node (lf 14429642899) (lf 98418102239268) (lf 14429642899) (lf 14429642899)) (node (lf 141300197744801) (lf 1153035862406725646) (lf 141300197744801) (lf 141300197744801)) (node (lf 2089207) (lf 8191291214212866113584) (lf 2089207) (lf 2089207)) (lf 1008911878976176192)) (node (node (lf 1318945) (lf 135803645558864) (lf 1318945) (lf 1318945)) (node (lf 131956429430990) (lf 9445669795834234535956) (lf 131956429430990) (lf 131956429430990)) (node (lf 70927023808609) (lf 1153042459476721756) (lf 70927023808609) (lf 70927023808609)) (lf 1080958478770372632)) (node (node (lf 1071961176731410598) (lf 7674566187574735667212) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 140202833862871) (lf 891800691847495712) (lf 140202833862871) (lf 140202833862871)) (lf 3457321) (lf 8855401021365870575662))) (node (node (node (lf 106507) (lf 806241100255068180) (lf 106507) (lf 106507)) (node (lf 68723839311931) (lf 87963346403342) (lf 68723839311931) (lf 68723839311931)) (node (lf 110621361578709332567638062) (lf 1071978764487606308) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 86871083409438)) (node (node (lf 6107160603) (lf 130849266098218) (lf 6107160603) (lf 6107160603)) (node (lf 1630279) (lf 7674539170375017906196) (lf 1630279) (lf 1630279)) (node (lf 16980598971) (lf 8191246184813662093372) (lf 16980598971) (lf 16980598971)) (lf 1144046256076603504)) (node (node (lf 123708011454617) (lf 135805658841196) (lf 123708011454617) (lf 123708011454617)) (node (lf 6376054855) (lf 720660610022637594) (lf 6376054855) (lf 6376054855)) (lf 141304358904033) (lf 1144008873956327454)) (node (node (lf 8855301943827497320616) (lf 891789696731267084) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510338129) (lf 7674638256163890004000) (lf 6510338129) (lf 6510338129)) (lf 3440955) (lf 9371954913417183887446))) (node (node (node (lf 81605370723245044522893318) (lf 891811142845382682) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1135012671898681516) (lf 7248052238) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 62129856946225) (lf 999907975236206634) (lf 62129856946225) (lf 62129856946225)) (lf 1080947482781679640)) (node (node (lf 6241345549) (lf 1071955129416925232) (lf 6241345549) (lf 6241345549)) (node (lf 1794255) (lf 81371108507668) (lf 1794255) (lf 1794255)) (node (lf 141304224768189) (lf 1071960072790048828) (lf 141304224768189) (lf 141304224768189)) (lf 117659288076374)) (node (node (lf 15503515811) (lf 1071933684510212108) (lf 15503515811) (lf 15503515811)) (node (lf 991257) (lf 8191147086930162090010) (lf 991257) (lf 991257)) (lf 9482761497348356702400) (lf 1135002775152721966)) (node (node (lf 103366442524850) (lf 7674692288364302270476) (lf 103366442524850) (lf 103366442524850)) (node (lf 141302345490653) (lf 8781541979780278698016) (lf 141302345490653) (lf 141302345490653)) (lf 3342667) (lf 135799081566220)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153057303689166860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825639465) (lf 9445723834631716569100) (lf 3825639465) (lf 3825639465)) (node (lf 1974503) (lf 891809487940616228) (lf 1974503) (lf 1974503)) (lf 3260781)) (node (node (lf 1220629) (lf 936847139521822752) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 1071960072789655566) (lf 35738356162593) (lf 35738356162593)) (node (lf 2023635) (lf 8117414165925346115632) (lf 2023635) (lf 2023635)) (lf 105564660129856)) (node (node (lf 86441664369572614550798358) (lf 108858899480627) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16040730831) (lf 8781496937186935144468) (lf 16040730831) (lf 16040730831)) (node (lf 140203773386943) (lf 8781641085360360095824) (lf 140203773386943) (lf 140203773386943)) (lf 1117015862554853472)) (node (node (lf 34637904994347) (lf 7305604284502109274124) (lf 34637904994347) (lf 34637904994347)) (node (lf 16980386013) (lf 8191345245313766752282) (lf 16980386013) (lf 16980386013)) (lf 3490077) (lf 1144037462198173792))) (node (node (node (lf 1630343) (lf 122057803939854) (lf 1630343) (lf 1630343)) (node (lf 33539064422427) (lf 1071938082556772366) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846282987) (lf 108858899480612) (lf 16846282987) (lf 16846282987)) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 135803645329444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 141300197728417) (lf 1153042459476590606) (lf 141300197728417) (lf 141300197728417)) (node (lf 8658034805) (lf 8191345257408394657840) (lf 8658034805) (lf 8658034805)) (lf 1144019867797536832)) (node (node (lf 53328528793625) (lf 1153035865829670992) (lf 53328528793625) (lf 53328528793625)) (node (lf 131956429430928) (lf 8781650059574266019860) (lf 131956429430928) (lf 131956429430928)) (node (lf 70926889590897) (lf 9445804944504986124382) (lf 70926889590897) (lf 70926889590897)) (lf 9371909843336049639448)) (node (node (lf 62125695688745) (lf 8781370831999322030092) (lf 62125695688745) (lf 62125695688745)) (node (lf 140202699579551) (lf 87968178274336) (lf 140202699579551) (lf 140202699579551)) (lf 3309867) (lf 9298239972726016966702))) (node (node (node (lf 1155211) (lf 990890334245060628) (lf 1155211) (lf 1155211)) (node (lf 4362575925) (lf 891800691847462926) (lf 4362575925) (lf 4362575925)) (node (lf 140203907735727) (lf 891809487940616234) (lf 140203907735727) (lf 140203907735727)) (lf 105562781081664)) (node (node (lf 981871590588432522) (lf 846775148047990832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117661570228358) (lf 720657306655916052) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846250171) (lf 8117504244514963456060) (lf 16846250171) (lf 16846250171)) (lf 963853892805378072)) (node (node (lf 1008911880453079184) (lf 666609712007069708) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1108007568553951382) (lf 936833390257405978) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224751841) (lf 8855301933377975222302)) (node (node (lf 434227) (lf 76973062045708) (lf 434227) (lf 434227)) (node (lf 53332689952801) (lf 8781442900588476366880) (lf 53332689952801) (lf 53332689952801)) (lf 3350935) (lf 9298240000213807661152))) (node (node (node (lf 97317584773261) (lf 990876586591281178) (lf 97317584773261) (lf 97317584773261)) (node (lf 4362592287) (lf 7248101390) (lf 4362592287) (lf 4362592287)) (node (lf 70926084186193) (lf 990906273405468714) (lf 70926084186193) (lf 70926084186193)) (lf 1143997877564981272)) (node (node (lf 6241394709) (lf 891816085010481203) (lf 6241394709) (lf 6241394709)) (node (lf 1794187) (lf 990873288056324116) (lf 1794187) (lf 1794187)) (node (lf 140754468946108) (lf 8191291226307494019142) (lf 140754468946108) (lf 140754468946108)) (lf 138550009004156)) (node (node (lf 11879653543) (lf 666609713080860684) (lf 11879653543) (lf 11879653543)) (node (lf 8255152219) (lf 7305757414586021543962) (lf 8255152219) (lf 8255152219)) (lf 3293443) (lf 963869287847215156)) (node (node (lf 1515699) (lf 8781496932788888633356) (lf 1515699) (lf 1515699)) (node (lf 141302345490593) (lf 936836690671697952) (lf 141302345490593) (lf 141302345490593)) (lf 3342673) (lf 1112485874379390988)))) (node (node (node (node (lf 1204363) (lf 135800021008398) (lf 1204363) (lf 1204363)) (node (lf 8120705081) (lf 1071933684510982156) (lf 8120705081) (lf 8120705081)) (node (lf 2040049) (lf 96764271394852) (lf 2040049) (lf 2040049)) (lf 3211631)) (node (node (lf 98966248267922) (lf 1112510064977739808) (lf 98966248267922) (lf 98966248267922)) (node (lf 70922862534705) (lf 999907975236206606) (lf 70922862534705) (lf 70922862534705)) (node (lf 137455463973042) (lf 9445579739234849751088) (lf 137455463973042) (lf 137455463973042)) (lf 131952938975299)) (node (node (lf 122606352326807) (lf 1071965574978715718) (lf 122606352326807) (lf 122606352326807)) (node (lf 1071978771065200838) (lf 8191246162823429537812) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 9445881518900173848766) (lf 9445732879214366670928) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 1135039057157390448)) (node (node (lf 25841409253391) (lf 693631315676971020) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332690001951) (lf 999883786920116250) (lf 53332690001951) (lf 53332690001951)) (lf 3277089) (lf 1144050656337707128))) (node (node (node (lf 11342585991) (lf 130849266098190) (lf 11342585991) (lf 11342585991)) (node (lf 138001394393243) (lf 792718200033984526) (lf 138001394393243) (lf 138001394393243)) (node (lf 200119438647402) (lf 999913472794427428) (lf 200119438647402) (lf 200119438647402)) (lf 3416479)) (node (node (lf 10805780631) (lf 130853897093156) (lf 10805780631) (lf 10805780631)) (node (lf 141300197630113) (lf 130849266565134) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056315) (lf 999895881548021808) (lf 2056315) (lf 2056315)) (lf 1035951068926492768)) (node (node (lf 53330676293657) (lf 135804450865244) (lf 53330676293657) (lf 53330676293657)) (node (lf 14430134419) (lf 720660605190799386) (lf 14430134419) (lf 14430134419)) (lf 70926620958785) (lf 6420223629252828135454)) (node (node (lf 1369155863667154990) (lf 891789696731217932) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 9371954918371161129118) (lf 936836688792338464) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309873) (lf 9298239982621621616704))) (node (node (node (lf 9664831626) (lf 1071955127537877012) (lf 9664831626) (lf 9664831626)) (node (lf 103916399665325) (lf 87968178241550) (lf 103916399665325) (lf 103916399665325)) (node (lf 9372026984762366017710) (lf 1153018270220419114) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 136349106659448)) (node (node (lf 2214813717) (lf 936847140595564592) (lf 2214813717) (lf 2214813717)) (node (lf 663623) (lf 7674566191972782178324) (lf 663623) (lf 663623)) (node (lf 70926889492573) (lf 9445669817824467091516) (lf 70926889492573) (lf 70926889492573)) (lf 837756401773658142)) (node (node (lf 11946737827) (lf 76968632631308) (lf 11946737827) (lf 11946737827)) (node (lf 794711) (lf 936833390257455130) (lf 794711) (lf 794711)) (lf 141303956250849) (lf 9371909846634584522782)) (node (node (lf 1482931) (lf 7305703363693911605260) (lf 1482931) (lf 1482931)) (node (lf 6510321697) (lf 8191201133424225517600) (lf 6510321697) (lf 6510321697)) (lf 3162439) (lf 9372081028500401651824))) (node (node (node (lf 14027071633) (lf 98416626335770) (lf 14027071633) (lf 14027071633)) (node (lf 12953575611) (lf 891809487940616206) (lf 12953575611) (lf 12953575611)) (node (lf 17248952559) (lf 1153035862406725674) (lf 17248952559) (lf 17248952559)) (lf 837756401438113822)) (node (node (lf 4093812749) (lf 1112503469786923068) (lf 4093812749) (lf 4093812749)) (node (lf 5436465223) (lf 7305703368091958116372) (lf 5436465223) (lf 5436465223)) (node (lf 70927023726687) (lf 8191345269503022563398) (lf 70927023726687) (lf 70927023726687)) (lf 1080959577745129518)) (node (node (lf 1515689) (lf 7305577262904345001996) (lf 1515689) (lf 1515689)) (node (lf 14832853203) (lf 846761399589240858) (lf 14832853203) (lf 14832853203)) (lf 3178765) (lf 1080966176693944378)) (node (node (lf 2023609) (lf 8191246158425383026700) (lf 2023609) (lf 2023609)) (node (lf 141302345375905) (lf 990879886200242208) (lf 141302345375905) (lf 141302345375905)) (lf 3195229) (lf 936847138179645452)))) (node (node (node (node (lf 2483134469) (lf 12012830734) (lf 2483134469) (lf 2483134469)) (node (lf 16711622837) (lf 720657306387382286) (lf 16711622837) (lf 16711622837)) (node (lf 136355549855912) (lf 936852081955274788) (lf 136355549855912) (lf 136355549855912)) (lf 3482023)) (node (node (lf 10671562903) (lf 135800424333344) (lf 10671562903) (lf 10671562903)) (node (lf 96718788228421268288241696) (lf 990906273405468686) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 991351) (lf 891809490490933296) (lf 991351) (lf 991351)) (lf 1080959575597277230)) (node (node (lf 999887088878043286) (lf 990906279244038224) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 132506252353743) (lf 8117504222524730900500) (lf 132506252353743) (lf 132506252353743)) (node (lf 70927023841393) (lf 999920070803832924) (lf 70927023841393) (lf 70927023841393)) (lf 774711505085333528)) (node (node (lf 131404458762415) (lf 720652909012058124) (lf 131404458762415) (lf 131404458762415)) (node (lf 105785658228184424664186958) (lf 9445804907121590779930) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3309861) (lf 9297996778346138517550))) (node (node (node (lf 10201727110) (lf 806229005626982420) (lf 10201727110) (lf 10201727110)) (node (lf 1126004372998078618) (lf 990876586591076366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69826572574767) (lf 999920069864292388) (lf 69826572574767) (lf 69826572574767)) (lf 3408255)) (node (node (lf 828750302635278484) (lf 135802974158890) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9445602263833815416992) (lf 693635709294297108) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523833403) (lf 1153018270220910640) (lf 8523833403) (lf 8523833403)) (lf 1135030260728823904)) (node (node (lf 123705863954585) (lf 122057804054622) (lf 123705863954585) (lf 123705863954585)) (node (lf 1810581) (lf 7305631313796454940698) (lf 1810581) (lf 1810581)) (lf 141304359002337) (lf 963864888861179934)) (node (node (lf 106114751766673) (lf 1071933684510392332) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510338141) (lf 1071944679626719264) (lf 6510338141) (lf 6510338141)) (lf 3359031) (lf 9372081002112122585152))) (node (node (node (lf 9961448981879698046982) (lf 98416625795098) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9298023808194401697964) (lf 108856349065230) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9372022478413690945710) (lf 103361341259818) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 94568201674776)) (node (node (lf 1812111373) (lf 1112511165563125808) (lf 1812111373) (lf 1812111373)) (node (lf 876623) (lf 792714901499183124) (lf 876623) (lf 876623)) (node (lf 68726792364093) (lf 9445723861019995635772) (lf 68726792364093) (lf 68726792364093)) (lf 864783497096069160)) (node (node (lf 3154452519) (lf 936825693675831308) (lf 3154452519) (lf 3154452519)) (node (lf 8120885273) (lf 6936768489915630878746) (lf 8120885273) (lf 8120885273)) (lf 9482770506747171700928) (lf 963865989312331822)) (node (node (lf 1482805) (lf 792710507479302156) (lf 1482805) (lf 1482805)) (node (lf 6510223393) (lf 7674737335355692335136) (lf 6510223393) (lf 6510223393)) (lf 3162443) (lf 806225706555179020))) (node (node (node (lf 1204243) (lf 98417028399136) (lf 1204243) (lf 1204243)) (node (lf 12819325103) (lf 96764271394830) (lf 12819325103) (lf 12819325103)) (node (lf 132507191877809) (lf 1153042459476590634) (lf 132507191877809) (lf 132507191877809)) (lf 1080950781316562974)) (node (node (lf 10478164998020239933460) (lf 135802303381564) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 6375989319) (lf 792714905525813268) (lf 6375989319) (lf 6375989319)) (node (lf 141304358985951) (lf 999907976175927366) (lf 141304358985951) (lf 141304358985951)) (lf 1008911879311720512)) (node (node (lf 10994736881380117200906) (lf 666609717912698892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16846151899) (lf 891797395863027738) (lf 16846151899) (lf 16846151899)) (lf 3293453) (lf 1135012670757371968)) (node (node (lf 1564839) (lf 8117504218126684389388) (lf 1564839) (lf 1564839)) (node (lf 9445746397716005126304) (lf 9445732852826087604256) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211615) (lf 999876089398845452))))))
set_option maxRecDepth 524288 in
private def p24434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3614090c6791b56155c0ae40998032049c02783af00fa0af200cc133024e014400c853d0a8e1ab435f81311afe048434140198022365c00c8099025e0af43108043052a10746c985370c510a661ae86b0852b0f843534099824e36140f18d950c9d0066093801903c6361425386471b560e9c04c41e3809e362204ccda502ba0c9404c865682bb049c0278da681330c941ad86508033365c1f08d97089e360c2538133024e1afc35386a30982006434c8299052a074401d868902ba369435e849f02da168431e85bf03da026425781e306b602fc35881ef0b470cc424b41e3811e05b42d186370b76078c04a86a08c7f0f846cb46298d620d7433245d186b219aa2e2c05104f602ac08e45498902158a097c12f0d4e3604332412f825e362c330412f826e04ba15ec0190c9d09ae13e85490579091e0938051023e36ac6d141338266134c118c2ef072209d2099c127009e04cc118824704d6156e2ab8daa846309ac6d58231024e156c15e827d0406365c027827507ca01f425a86570a3a196a2adc2311b2e0894111812704d636ac027855700fa195c322851d0cb60e9c1afc35f0ca1155e1f282748a970044021426b8462365c1358133024e19e46d18647064a19fc28f852f0d0a1a0413e8225057908c61358133024e013c118864f0cf201f41f58daa846308c427cc3f104eb01440278dad131608ee0798b648463156c2a5851b04d6049c027807d1b46196c32b8da9094209d425c849909f618ec31f863d0c6e18cc2e284f90476193412681d1018a08c227cc24109c6192412a864d01ba0a760e8823084d704cc0938051009e047c1d4826b07d601f4328864f04f6156c08e8657013e0d7c322426b824e361409984d31b2e08543578d770a3a1aa420b86aa848f01f4327421780a207d40f8811c842b01446ce4133824e013c0998d970a66148c10a8d850d8e085c03e865a842f049c6c283250cb508560998d970a6604a46d1867f064a191a099c129024e014428d813307d6047c13582470d0a13e410a82510539085602883eb023e0bac1098217042a19c4340865d0aae00ec19544f989721284028812707d6047c135851b051a174431e863b09f210ec0d18675087e19fc1928b08848f09ac28d8d830a8619dc3408247093e085c24c829d0ba618ac31484b084d709ac13886771b061a12099c51b02523684093804f00fa368c6c28daf026619126d7c65b097212840288127023e0e4c027809f023a09a4140864d09f60744123863f0c6e17141188dad81b203744ed4da780fa2c226d0c127009e36846d383e507ce01f46cb8d950a4614c432d8657094e36926d3cda11b56368c1f88da69b47049c0278da29b5701446d48b67020629f26d4c051020a042c51b4da7824e365c29985230a6219fc3428681094e10041928d951b4b08ac25a4da380fa191a6d0c12700a2013c6c2811f07ca0f9c03e8d970a46196a114c011096a08a40214d9f867e2c0a6cec27b057a07d408e420d8ba208326cdc0ab1b330cc41a84d9780a22db402789e301be039c581833f19690ece14281a1040a04721d7c2eb064d00660938051003200441758d97023e0ebc144811d0766194c09b86449b2f191c09886529b2b191c09686449b27013c093807d064a00ec35e81370cd5362e098865c9b0304b409b867c9aff1afc09b866c8d3309ac13686989ad70a140d04b099b16191a565c64f0cae14a432d46b781b22b2a34dcb091b1d116623a847108d63462226c28708b105866bf8d6a82bb05740b0815f0d6e113434d4d7f9afe36026c8c0fb1325360e1418d829b1f073c0f14d8d894e13042884d8b8252193a6c4c32500f9361e33c85350cfd187e093812d1b0a1a0a226c44d050e06a22d3c61f0b4d361602883ad023d360e02881d9099a08fa6c0c6af0a6e1b02097c12f0cf107ae0eb81ea9aff149c29486a6889f113c0d1423b80a2076411d4d73898213ba584cd7f0c4d048604f82890239047e08f820102412b0e07189848c430a2431042779586039c584423b84ee08ea310c051015635ca2bac5750c42122a6bfc6370b7535f62ba85bf03d9169631585a4957b03cc55e4d7b894e0a1c28a8517092635e60ce820a9aef35dc299851f0d5d35de356852b0d9935d6057820a95b3039c06c8ad89ae70ebc0924d7183ae079a0f4c1d703d107fe2148434834b130428941a3834607fc0d24d6f86f6033a3eac4ab01460cc41a747d383b208ea15fc49106810aee15f81f105751ed63da87d30a461f526b6c04f00ad0a9615982a5041535ae36586bd0a5a1aaa6b3cd670402145a6b4c50307d6116c17683b09acf129c1a784910a210ece04f809d07660bbc00d4d65803e358e02a81b50af218c42da4059809e01620bdc04d02f5358631785a88b5f18642fc45718ae216ba6afc0b9012d167e302859e9abb18c42d54d5b805235660ca80629aaf018c69ccd390b5535561c082f29a6b007c69a80549aa70c3c23c832a80ab011c02a4d518856064c0bd4d4f845212d2031c04900c5353600a8d4b82ea01026a4c2230579175e31785d69a8f119c2194d45885210ca6a1c40705a1350601480629a7f0c3c1954d3d8aee160e31785829a7702dc1054d398c62161269bc6110c0a15fa69ac1590af61676312859c9a670c440b9c02f05a105be0b9816f0415083610682430539) (q (ReplayFast.packedGroup 6 0xfbc1dc42158236094c17a8215097e14fc18483070895143e28783b6889706ac0c3844b0dde146c27985ab87e60ca2225c1ab030e192437586ef0b5611f46368d0309e606441ba844b0dc516ae0d581a318d615360c886e28a7f2a644ae84b501fa007429f44bf84a6046c03b821485c311f4281845a842b27cc07e80f719da0cfc589411b8a9a03d407680db0522046c02782530a7e0c1c10a85b7060e0b8416f8191036e16d4318860d0b5610d425f817d16fe2c641c0822d010a034a2dbc8bd18ca2d545758c6706f602141f280d3019e0e4414085a9898e08f210ac29105be33c421a860d0c6216d410a81b68a9b046c027825317be113e0368056842b2a4c0c88c628237094c17a811b089e03b407a854d01e225dc4fa805113e62574042837b06120c1c06989fb13ee0f94196839108fa085208dc1ab05ea0b7c03e844f01da03d4148854d01e225dc4fa805112ba1fd44fc808506f60c2418384351ade034c4fd89f70c1a046c1f28631072216d419d84c7036e13bc1a8818d08fa35a2225c44b05e5165e30684348b03088c15c455b87da0ca2227c9a5089e03dc5f0833f15a90b762e7858084a70b7c17e82dd15322a1421a82fd05f22a5c1298a4f022a28ec07480e10a7f14fc54a42538c1e18642e6860d0c62165417e882705f22a5c17d8a9b02020bd414880f5152a0dd4078895d009e036c0768a3b144a046c042854901a62a7411683e303bf094c09c81df0162025a2a4c50306ea0f9c2a483b08aaf11dc27e845a8aab18642cb45538b5218bc2d9454d81e2036c4c7454b8c6217da2a4c33b06a10b7617e82fb05f20bd416e8a9b152e2a7454285150a062a5407a8a4f07de0edc1c080e91475151e25583508a2b0dd428183e7076d0b7616f8515086a183c30c85f90a360be417d82fd05ea0b7454d8a97150a151c527853d152a0f641c5453d87d214f22a3c2fd0a8e03d454a454781da14fe19f8a248a7b0dd41db83910a1213ba29dc0510a6f02146b7451585fa2a6227cc0850702033a25fc2df086a33fa25ac2df06bd0eee25584a7077512be25584a70761113e07e89a48773140c1db43b589ce125a1d9c1a108bd0ebe203845486bf0d7c02a42b5848e17ea153c2a7056a082a1b2c1dd03b6006a1afcd3708690af61e983df17e90a661e98a08852b0f4c55442758c0a16da135c26b04ea0f1c1e98d2284eb09ac68883bf1a2d09ae1e483dd07aa342a134c1770176010a113c041007e089c05f42599a6e10ca123c6050c2108c61dc82e7076908a6053834e8443129c28a421784b2085626384ee83cf076412b81e6841b021400d41e3867a125a0b0c1551a6905762408326826f26840738bc8826b0fa41c841338bce0b92096c5810b9e17ba04cc01d00a9006609680990032049c0ae81370266026400c812705d615042a98135065a091a0aec231026702640998659025a026400c81270aaa04de10a8646825b0264099812b04ea19641c786528133049c027807d025a156c04c8019024e04b42aa82bb04ba0854339412d813200640938051025a047c6d5867d026e154c31f4137824e04da096c04f00fa0bac0968326826b0bbc17583b70b8a0ec2096c2ef00220bac2a98215026a0eda04cc12d009e049c03e8557013104d613582230442010a096c133024e014408f8294813304cc35f804f024e01f400c83e11b2e0ebc2ac83610d9100660998127009e006409680990d5a1afc366852d0cb2365c2a4807c825f1614090c6310c19026600c81270132085c096812f00a20bbc08f82eb076202ac08e828104d20e4c090815d026a0d84355415d8d4e1a8c35e86c1097e127c1b384fb0cca18ec05f80950c7a083435041218032049c04c8217025a04bc6cb82eb02420bc42a6845b02ba04dc19686530cb6192c21f83df195504de027813682bb049c0278655026f0ebc03e412f8a3604c40b0412d824e026410b8051023e0064027812d025e01f40f183eb1b2e04c409b86c70a521b0a09bc52b053104be0998659025e02640288127023e0ea410b8019026e365c2a7865706be191209bc51b159604c625284b4825f006404c812700a2027c08e8203023e04bc6cb83e704e904be28d8da5159504b6093809900a2047c00c86af025a198404f811d0406193c027807d07d604c46cb412d824e0264028811f07520572090c0510765026600c8099025e04b4090413183c61aa429286ab1b4a08a2096cd97024e0bbc1758131025a36ac1dd84ab026e19bc32d81e31b4a1b1c14cc5350d9504de25581270a5214ac09b81e30cce36943614137895636546d286568263049c34285290a561a0433f84a51b4a078c6ca412f8132365c00c82ef05d60edc6d5867d0cf214b4342409980320bbc1758099076e091c24083ae8133049c02784f91b4d00660998099003204c4097853f089e1ab2098c019013204cc0938d850c4204c429d8299026e1a9c1b286aa853319942e88662826f04dc14c41319afe1ab200cc1310032049c17582bd1b0a0c9a227c61f0cd90af604c82bd0a96365c00c84a70252361c6a78680857b026409786610cf236ac1d3815d86ba1a92098c099024e013c03e82bd0c9e36146ca4099824e02646c2815d024e02646c28133026214fc1f582959b561a0a098cd97024e02646c28019094e36940988d870d0104c609481270132) (ReplayFast.packedGroup 6 0xd462c285cd052f015400e866283db334c32c835119aa145466b83e90726049c47888f50cee018c0328001004e009402a857f04ea06dc146826f052e05340f680b905c22c1c06f810e8cef181432c435186ea0fa4211819506a20edc27a86230c2e18742e6858d0c570154000806286a318ac09a83510b0919d630280648c872dc41bd80d1045a316c31bc4290c6b06440be46318aee160c2bf861b008e108c0ca862300c601941cd800b0b8118be1db84cd050608f2315c315062233546618625832a19c2311c423032a111a30ac42903221826031800902f518160c88c5a897f0c5425f4557885e155a1dcc3150771143e18a850e8bab037c56c45a9894e359a0bcc04d02f105fe026817e82fb01340be44b1809a354224fc49f096113ee25084fa85970b0416540658092019202fc04900bd019e024806680c30124030444b83b216a2129c44b05ee094a2e7c3131a85145618a85148b9717542e5456b8c5615aa2b9c5cf0ae516c62e785b08b1b173c2c645df8c62177a007c631001d166e318859a8bbb18242ee458f8c12163a2fec6370c6917ce30286428adb18942b645e58c4a17ca2e0c62f0b8115a631785688bc718bc30a45e18c5e17f2245c62309150b962f182e48bbf178417245c38bca0b922e0c5df05c907b62e181ec8ad717040f6400f8ad6003a2b9c573001d15be2b7800e8adb15b400745698ad2003a338c30300923502337c4a51b4908a619b8228834b129c0d2461980a235ba068c05101a1033602880cc81a7014406940d580a20352288c4a70a2108fe0ec823e8a33129c28c4513894e144a067c051019d016e027805a8a2f129c28b408d83ba0232206c4a90819055e0ed8156869b12ac1a6435589560d521a7c4ab069d0d4e25583528c031864300466d80ea19ae0178d4a86ef0de41bb45798af21612333c1110415199605c803e8cc70cfc583461b8c0a186a330c4f7088d196e2148c5a8af318c42bc42b1856219222bcc57900a9196664688f711e6015c4f38075067e2c1c06f8b7100a205d40228041017a004c32481131add192601586488caf0a8c0cf81ca8ca701a46b64649805a082a322c423088d015e027806f00ad18ee00e801f15c118460ba804486ef0ddc24b444b88960bfc1808d1482ef05dc105460d881a107a2fcc5f91346263406e89e88bf317e406c80f316e517e65ea80e71679173631885788b770f9419445b987d6057227cc05109f1165e26f84348b2b0fb4197453784f614dc0914591845e1dda2a4c54901e2036c07a89928a93152407e80e9130915264d480e5168514f638286ff0a4e1c0a29bc1f505710d4631884d30b2d077e14881b68237046c0ef82f706062a1a0efc1df02360c0418182ff05ee0bd44158aa1154a14dc08a8117147a03840748a27153e15241f4837507220cec27783510a120ec229bc11b06020c0c17b8aa505fe2a840ef82f50a7a257c0278537153e03a407d8a3d09f2289a29ec0e501ee03f451e8a270a762a7a29bc5150a790cb62e785b883bf046c17b8303150e077c08d830305ee0cb407a8a9e865b17e408d42e18c1216420efc32d0b76100408d830305ee2a8c08d832d05c216ec2fc829106ea013c1de830305ee0b7c55384d9086a183430786310c3216542e685370202036c0768a3d144e0214069822d03bd14de02780db01da28f429b8a268bf30c0c17b8a508b77046c196830305fe0bdc1f38aa0865b046c18182ff05ee0cb4170804f154229441ba80db01da0e4451e8a27010a13bc26380d2865b046c180830305fe0bdc17a882b15422a9452883750a0614541d880ab0a9203b451342e186060bdc4af80f114a1046e08d85bb199217e41708611198a135c66683f705ea2a141848ccb08fa01dc19642e18bf216ec664811b09a606ac17a8611198a135c6668a8506120c1c6658cc708fa140c1f585630aba089417046118b7617e408d8a85060e191466345f98b76330c17e8a848bef183431885ea8b77046c26981ab05ea16ec32486110bf20c24183863b0bee195c26f8d070ca6341232bccfd19f6194e1f5850308fa158c2ae832d044a01c4170c2b904f609e41db82ed05c117de2fc83070c7617dc07e80f101ca2f8407b8b7d162a1946028811509f1192632485bb0236194c26c865107e22a741838d028ca72a641838cfe8ca313643288653060e0c1454d4653952e0c24680465185ea1944183864d1539194617a864d1a05193e19c861e8c9b11f4193464b867218a2324c5bb0236191626983e50c7f0dd41c8463d80da0ca22fdc4ab1b35176e31585da8ba311e419345bf876212ac0558350847b076411e45bb823616fc67885fb09b2174467a83e706ea241c17a8a93061216ec67945bf82360bf42df85f88c7733dc26f8cfe826b0dd409a45bf85fa0be42df8a968b33173c2cc46298c3e0bca310c4ab1b31187e21784968c23136426d8cf88bf733c426f8cec8bf32a6426f8a948bef27e426f89f48bcf17142e8ccef060e2a4a2e2c2fd05f22a5a2dfc2fd15320bf417d837502360bd426c882715362a741f385bb8a2a140c6cd83b08b6f061c372444b84a633cc1828cee84a70bec17c8d008237094c08d8cc31992112c22789e48a7f182c21a444f809e113a25fc3750a2a35cc1db444b896a007c60e421580e235b208dc2151ada0854034811a8773))) (q (ReplayFast.packedGroup 6 0x376e1818a2e9ba7374c6eccb2f060e28ba6ebc0a3044d375603d832e9ba70bd401782cf1ba30d241a04dcf81e626026e6c2fd145d2b860198ae086ab0c2c18683548eeb03dc0758bd88d470c4c351476d859e0c841888400875b0eb43b5c2890a2d0c6e2a38d7f069d0246048801a849f11cc2378c9684930c6c3744245849e0914124876c849f1dac12787749b971f84400810d0fb5371e0ec81d71b8d1cf639e875f072e1d826decdbd13ad35660268d588143027c0924095812a07a204ec0a1013a006a6e4c2fd00c5371e15784eb04c11f0e053801a8e670d3c16643598dd21b9c1ac86ec8e5b1ccc3e1872906c21cb23e1c36706c61f0a399c35706b60d743994dc585fa019224fc49b093d156601882d08a8b0bb417385450ab211526e1c1b71b0e19c26e0c8330ce224426dfc649008536f61a389dc9b7715dc02a464d861e19326dcc42305f617026dbc473063936d623384349b6700bc1674db186da0be42ef4d51809a354202fc191036e16d42d98d5d0b06017c68b40a98152027c01f4daf89ee0e8a6d6c18100b10796096831c817702ec0f280969b5715fc2c58055000201826d4c42902fd369e1c080d08987130c26282f29b4b04ec091429f8a4609c414f463986ea0c5417945bd803e015216fc2df086516962d286388a7f170429f45a78b4e16f22fec5fd03d9368e1f385029b430dec0694503862a140a064cd5d0b9a011c21485df00aa0324001817e9b3b0b942d7c5af0715366e19c84969b3316342f7435181020dc41a8400f8102003a6cac15502b1364e09084329b1734dc02a4d8986e2177a6c3c5830b6536161f383909b0706442c18d6119aa002468b4d818816082a6bfc31105a135f62c18d549aef004c0214d738702048a01ec03d1ada01ac35442b186060ac26b7c58d026535a619c834e9acf0d1c1d048f5860223d26acc4290866170e12385c29aaf10a42e04d5580520c0c0304d518852177a6a7c3a106860b3a6a3c01301a5350e18986289a8306540324d3b832205e2691c1911a2f10a40bd444b81a6112c0674cd58612356224fc211093d334e0cd86708b4b16940b6470d8722130c24b4283899a0a0c28945fd8502034a164c70705921c32270c5fd09c133462c28ccf8242316a661c19b097e34e433846ad80d619aa007c04b058200a4081800f0d59059e0b38156991b02ac1a94c5b8846351a0bbc17102ed2f4e18285c093cf0cdc2a345cb810a034a11ec2f301a6133c11e448b8b96122a331c42b02f500f64f3803d17a6198c0798cce983f02ec32445a19afa16840b64bd58c3e1a8222fc45b081e117a5b8cd3900c9198e01e89e717a603ac3314b3d860e042c03046a180a21a82584c31105e5112e140844a960f0f0c1c5456f8ae215ba570c40b05a52b661c881130895184603a861095970c1c0868064950f086c6b849a39ae2025a25fc42b02aa12fa47bc2dd026523d621585de91e30c1c47848f3843e04c2478c10d00c11dde2bb85830d851c0e69e86708c1315fc2bb85710b061822366c00900c51b2e35e80448d93159c2b284c10a311b1e14184cd0a311b0e0c886708d830b7c0bd46bf86620d3a35ec0bd1a7500f601e89e70d7a01bc35446bd807a35b44f3405f8012017a358c02f007d140e28183b08d5f082c05280a900351ab62c280608d57019c69c817a8d53060c02d46a789ae11c421c46a582aa05ea351c40705991a8618a8d548d3306340314689805e006a342c46108651a0e26b847108691a060c8800d0ae71614031400d9aba012421481910bbe00340bd4351885205542b98132856306446ab8636833b05ec2d88132807b00f4667819d0d022a1c18382b119a106761a88681033a2a1a340c03d199e23cc47b80f9160e039c5b8867f83da0e0e1c18385092d19e601785ce8cef01d40ba86758172011232dc07502ea072a25fc19b02f50ac608a84be833b040401e8cd30aee160c0ce8ccf008e039c5b8865b05610ee61c083b88cb3140c2b14643816e05ba302c16f008912fe0738b70856301d447988f7022a044c0888cd102de0db42e082c119860a5e017804083db0214067414b85460ac201eca87029600f45438309060e335466883e9097e04d20a5c03d060e334408a8b7101be198a09ec16f039500f666981ed027a0fd466b8471191a00f409f81410c2104f614b803d03da334c2bb8583029633545438101027a067633a8c8c827b118403a819d027a18420cec07511e623dc0a8809f017202f4583860502de0672302c11301be2dc20a5c46108c6108c2338cd7191a0adc54385770b0615fc2b8810100ea05d40e5818d00ce00240bd8c5a807b0a5c0f6846119a615dc2c185e102960fd466b846308e233546468a8707d233441de88f311ee18145b886190026021c03a8175007a195c05e8147033b082c0ce81ca8c630c4c1674605821a0dcc1d08343068e330c189840705aa008c030414b950e07b4669814b08ce33542388cd70a2a33442bb857f0ae2190c2c186788297334c0a58b7106f603441168c5b0afe15c4214817f02aa307a0a5cc8d00ea052c05c80df160d07b654381ed06a3015400f8c1e83db07b408086590aee160c33a41ed86a20a5c0f68cd10cb2334c3188cd50c0a334447b86768cf3043433a467780c619c40328023198604341898b710c3208a416741ed83da) (q (ReplayFast.packedGroup 6 0xc3414f4e5982aa36a229ec4f50a7a14a4296870e9caf0adc241865a8393072432d4e5581fa03945c248f7884623da226c4070d46156422a844d069e12441104e5389ae391a728c02f05a5393e1f983909c9b129c22b4e4b85ce0caa724c6511709391e2318e228393072415581889c8b129425385649af3195c6bc419f89a6159a03dc48700f500ce2418313080e00cc2ac819f02dd01ee03d86cc9c87108c23284349c83108c23284329c7f0c2471ec19b0c13182402a4033890600ca71dc38301a91b361fb832e894701542bf85770ae2160c3668d1680670c4c20385cf083e156401984b30416067e0cf850508ad12861f8864c8887128425184429c730fc40ae4e378cf230a205ac3cb016938d6157814c9b17362c62d4e339c3a318a1e8c3d1053604e266bc47119ad38c670e8aec9c5f0dec06a4e2d85f638b2287c3e906ea143a716c423088938ae25584a7046138a626f84388d9705dc3654d57809a355a2a0c5410349389e21183010bbd06e623981b89b0b0dd46c24e25835a04e2711c423086938866b08d169c0f0f6c65740b5868e381a041c0b5010602ba70fc4290d4936061348d8105a1387612384291a8a36562b8859f1b2a06bc352453f8846119c29f4e1b81da00f270cc09f010e186270bc1710812107a706c08701a9381e0828373074137ce09085b49bdb0dec0684dd39ba612326f5c5e30b652af61bd85ca8bab175455e80eb01f22d0a55ec5d5157a2b22331cc351a1e198c6374de597b603f45fc4bff87820f645ff42d589520b52331c1550cc537660ee81d901a512361e78de4847f123411f4da5854a071a330c3050cc135fe04f80be8c0b01d4302400f8606003a315c2fd0c5534ee0cd8df2856300a415848f5809a23d2311c4670c450b6e01782da99d70fbc7034837850a369238ec07908fd01be0378dac877304541dc421d8a9e19ba04ac21d012918860518620845312ac11441cf839e20da38dc42b02fd1c1638d87050a621c72674c37b0721339609f861899af0a6c0db4ccd84f2069a5eec0771bd92a461b683a093e300bc45a492980f23532472c0791a9522d603b8664889b113422a480987b20c720e9c4d3087107460358058839f22d40e888e503aa202400f81d3039e24a42bf859f02b524a60e888e503aa16f4404459d803e15c470641d580d635b20e8c8b5039e231c0e881d5000216b42ce81d302b50b6e185806d05a20cac20a804083ab231c0e885710b1616b402481d503a637a449482db0ad924a646381d10ae2162c6f482fd1252113c404801f116907460e881d31a75190e119811301991816302803f0c860102302c02d00561af43024633822a0e04067445d87960d1c17f83a084df18cc66b8a9104de35fc22e89f084df09bc5ee4c97832a3592613c07902ea01142428d4b08fe337c016866f0c1918ce675863300ea0b5c3358ccc8c67325c61385cd0bd615dc2c1857f0c362a4417e8ce9049e0c741e38ce505ae333433c8632984f35fc4f885bd184d33ae6758bdc9aff35fc3298bdc9aff113c01e8ceb87be0b5c666802f0b9e33ac6748d5b85f611942118dd88c2b17a42c185eb1aba1852319cceb0846065466a8d5b088a008c66684051afd15d62ce85ac89c715d431984e28ba30c3c2e84cdf86160caa588c2e30865240e19c838d0c512406160836d05fe1702399c3071a9d1b066ae8d168ba7042c18383c506da37aa172c1910d8237a2137c07704de35b44f8426f84de337c03b855b19ca0db41838d5319d601242e98485192e33a421182e506520c2c66682c11ade356a172c5d319d209bc66f80770ab633946a98ceb063e0b9466680f916220cf420785590e65174e03b8d5319d6156c672826f19be0cac1858ccd05ca33a2137c26f042a27c214fc3e5064d09be19f8b11003a240448181271c2a11842428479192e33a4675819500aa108c184857f0aee091c13a861b0b0636d470181b70c463354032829f04de174a70ac3f300ee0cba172c34700520b04211830900920db41df813305ca177c2c686010bb20e7c165844100c5384e198834c97a70db45e9447f88fe34fa708c0770b5511760798cdf067e03ac588445788ba0ba422b4e0f810a033225dc4bb09c517e606f80e314151526028804f0a9217e2706c57f00a9382e13f81a08aa31544112c2250261145e25d829c850f0a1c28b44fb897213ea1a8c02106a137ce1848b71097d174e01285d28ad70c246f9445b863a17ac2f485cd0b0618aa013c4eb0721009601280270ad5070e0e1845a9c130c2c6d9416982d2069a703c50702320eda6f5cdeb0741181e2c686069c0b0f1c18e453980ca361c0db44db8526136c29c4d6786da359a701c1b5042606da700c3d3063937fe0aa84b09bfb0dd418683e5076d156e186855a9bf7361c0da4df98c3e18e26fbc3db063937d62158155088a37c40bd4df39be6018a083c025020e01826f9c58b0c36111a6f8c5b10c3937be18581729bdb0c2c2d54deb8c0e16340304111810e04440674de98322018a6f3c3c11bcb0be418e4de385f6119418e4de180a20e141794ddf8c8213ea0dcc2910371376e23984291bb30c746e9c5f70865353e1b685e10b060f1459e810b0046353a6e6cdcd164a374c17a8ddb1636377c6ec83269bbf00bc20782d09bb30f946ec4ddd8e1a0bca6e9cdd31636) (ReplayFast.packedGroup 6 0x2b6455e498d805e2a1c021497587521afa49fc0770d9b120436647d9963203e467c47d78852313a3ddc18b06b11ede009804081430a140504015802a0102381c7030b7918b629a87b50a6714d429945258a3e1ed429a87b68a3f1494295851f0f7514ce29987d88a6b14d4294862c8f6f149428e87b68c5b14c43eb45dd8bba18b247ccdfb00c52316367870b86ce1c2a44ec3851d11128e0c884a290f70e040288b0890ef160c66a485d8622215601782d108260102389c275036d1bf62d981b68dc3108c23385968b770c342dd46df822a186236ec3dd063919661f786588c9f013c326c64f0c710fae1f5864c8d8306443418df319ad1a6623682fb063919f603b855a8ce7040c6aa45fb93d225d4071898c8af314f438945038d821612258c3750a0617ec28a4337866e029c046425f8dc21b7c0d886dc8193173402a8005019108be00184b0818b0e040ec81dd0cf9030e157825e80df008c34c40618322030433c88bc80bb0174420885280bb20cc02e88e100de003c3298061100a370400e857880df064446240618386076c402805101be21da02ec00f03f607e40f781fd00c221dc02e833f00ae215406f880480bb24d40fd81fd03f207bc4208855001e018443b885d00ba03e4402405d80de23f4458805d11890186339800f03ae077442e806110ee35b44028e8d126a03e46af885280c321740eb80c303b21bf40078061100a01bc117406190ba075c0ec80c30dfa20cc458891100520bf400f8dbb0b060314030422f91fa08bc462485d80ea003a061c833122200a416082fd0092003c42e806f100a23144588155003e01542bb85830ad20184080885f018621da42fc1d903ba033242ec8fd03f607e40f781fd108221540f088b09083003c3f0c1d703ba357a36ac0991abe210a344c5850b9a16f233ec11501a901760ec81d70d11003e007805d03f607e40f781fd0cfa1b543ed81911cf51b563f086d50cf21f8e16b88248fc30174060867c8dab017433e8191110603646b9885e8c5717ac2f485cd0b0618aa33ec05d0356003c18c807d03f607e40d0865f830a1b8a060c0c10326065440f464786ea0bca060c83903222322007c0c11ae6191c007887f1086035c42e464783ae07746b68035012d003e6b981c30c8e197c0fd81f903de07f44628855122220cc00788768cbf017406081c300460b5c45e882505fa06446f4865d9a72387a323c1c300ba2104441889d1116206401086c31c3a162a113c1ab0d5106f66c381de80bb3a443f1805d092a124c0de82d71cd5070e02781da837b00bc1b280c100a21f6c06c88148183013c1b2405d8182036416b80c100ba15dc6b985bd10b9017617e81ef03fa160c6b081c30cfa00bc02e806102021b5c1b2833f044e20fc05f80b3008606f432f405d80121974080810b00ba1b5c3238d1710bd197636a86d7005e07bc0fe8365067e02fc41f80b30cb91b5e0ec81dd1c5d1b5601781f903fa1b5c08e467d8386160c17e81d903ba219c028837b01aa040474d80608387160c17e81d903ba070c0308063167a040436a867310be066c33c887a8ce700bc36b464783b2077443b8e95127d070e01187e103861b5c43b41c3804600246b082fd03f207f41b282eb00a20bc442f82cf023a21c468b819b07b6353c0c6805d10f619f443a86730c8e0e9c0e147e18046219c36bc05106c91b564338e951215030636a80c11ae61b5a36dc155004239f236bc04f03b63a6236ac0c11ae61f82060cea11d3e07e40fe80c1023a040c24981d903ae01ac36b86d501ba36b427888f904961b6a750c1d51d413a960c0805a801f0554010800e9d4717a46f14ea181ae0cfc3ef4e9f81ba1fea74ec2d70fe53a6e01183649ae707e40fe81d903ba03346b98dd89afb35f42bb4e9985ae219a3f1c7e303aa3a423f1c8190fc621fc2de857f0ae23a6c74c88a09d3719e416b888a90b3043442c4e99897e220a74bc0f901be225474688588d13078411786fc83b7076c0ee86889d2b0e0406a4e93833622ea748c88500320d9401782d711a512ee24e84ba9d1f2184746c37b1bb13a2e2de8d379a6e3902003c007001636e2744c085046e034a2b3c3b50ace158c259850704153a1e1f38563067213fc24b4e8587c611a418e4e8397a6182a1a8c04d06a1171e2e3829c9d03182c2194e7f868e1f02051c0a306a51c6e0aa871a9cfb07840ad485590aa214c1054e7b8fd61fa41054b7381be2dca732c0f31cc92b2606c8b929347027c4d14945928a251c1054151856e0fd40a8427784ee039407e8ac89cf313dc3894e7789d633a273ac4e9092d092612486ea99b703cc58f4b7781be2b52544c1e500a929365268a5301e22a22586cb0d01ca03f45c84b0d96ee039c66d4adb9ae6034a3bac77515b603c45864e73822608cc6f64bd997b203c407e8bf697b32f640798cda840b08140f980be835307cc0d4417d845a066c0be4e718cde15440a841a983e206a2526c0f301fa2932737c105147939b61a387c7879213dc3e34e6b904a209c24b4e6985f62aca733c32f0b4e0fc46a981310c19399606c8b909cc7021404b4e6197ee039c5a34e5f81ce2e226d7c30906e604346d74e5d8216355260fc041183e01126c7c22b017d0a0614081228b4f12a4252841e82db083c6c785a702d907de10481f7017d396e1848608853f)))) (q (q (ReplayFast.packedGroup 6 0xd3c24b8e5108262a340a2813b0722131c6f6474785ae322a3a2c33f15ea0b5c64588d1119e0ce43a2887b01be2d7a3a2c3e90e191c6e69e8b3c8c4f0bf430a8db689c3042c35f416382c6006a260c4851ba9126e2648510887f126c24f84e10c4d01ce0398d6c88072e5c0858a40875f0dc40ce43a380e60caa110c1011a750856110821519760ebc5e883a3077a100c656830d0c79100e1d78bd107be0e8a1d7c65304410e8e2608b03024e0e8c656833f08060b5c651802f0b9e2a0c65f8cc10912068c62b846503361ea21d1c44f04410e4e09084388443085465d84c1160623ac6cb88ed0e8a32d41108ca305822a0c1818393061a306c19e849706fe130c1798c57030a108430f81551982068c0cd819d07121d9a1c9c22119460b5c65642219506278c2608b03042a32ec18888eb1b2e23b460d833d003e125c1bf82f31a86315c2108e3f1981085610a8bff17a21e2465184c1160600bc0348664842b2ffc5e88215195a1d1465a878919460e4c2608b0313c6039c07e8b6d04de021444e86430442306c3a3857f0b9a15c42f58de7074604040f682e705da13045818e0f045a118462b871b075e33021d1c215195a1d1465a8a830e8e17342f58de70aee17842c183c105f20db43c48ca300ca2a441d18343087e39442038cc097ff1d1465a8215195a0f04541836d0f12328c62b8cbf08522c242f48de319821a8c2e783430046174a10ac3930e8a08541fe8bd10f12328c185832708c21e246518cbf06161d1465a8a8318ae1ccc462c4291d0108563a28cb50f12328c185821513c623140738b6c918b1304581833d11d623b40428497070622743dcc5fd04791ed66dc8ea28f131e244f184c116062a0c014833f196a0d1c16b85d3195a08545e847898f122f442608b03067e03cc65a4789868e0b5c65682c7072613045818077116a02e4015804506a6106c46247478b7a306a3a2cd9f09831d1426087b9196a0ce43a38cad17ba0d341f98077065e105c39680bd0f12278c47588ed0832037c02087b716da192408986188e8f1ed426087b9196a0ce43c489e30e8a23ac4768377092e2dd45ff87471ca2104c5468145072213a407b826e8e8f1ee465a878913c608a430c874697ff00bc0a0813b151a106c209872d01560c6a260c78913c61d142608bff022a1d1a5ffc7450cfa32b43dc8cb506ea0fa41db83110f69130647688eb0f7232d419c87450982125a3dcc78901f2278a3c4c6530e891d1e06f8b6c8e8b2f443a28d6d0f1232d45e88747195a0ce41ef88eb1b2e23b41bb8cbf1ab633046a187b585ae328a3c4c747195a2f441ef8a830092023c1c3840306820cc416b8ca30d4600bc1678cbf198212241888de308ca108c65d85eb0d7636c23a3cbd100da1d1607589e28e830c34193469b892e0ddc261839086a300a41a84093812607a21cec2e705d213421ccc7450f2e0e743c3439789361a6c24f4395872a1e0c3a0839d0f1d0e561cb873f072a1d1a1cbc39707321e2229ac5250f6a14d43dc4bd788e6119464a4b75805e1ac402087d508263942585cb3d1b321232546c02f0085149627a85248977092c25d49ed87b62ffa47ac2c111e9188e18486228bfb02142fe49e781d63a5a287c1190a1d020e0158082906f027c41b4975815625d2053c0a713cd223e007888e924b0174492423d80a208f20cec04d03391c36176870c91ff132417948fd8f520a1c3e841cd96ea00f40e6844f13d91bc60368d52839b07346498b75007a2a34029818b161619f403b893f00e2354c1378ce7032a13dc37182870de107365ba803d00f22dd401e88ff11fa309c24288e502ea00b401582a5039a35b40c44b7596ea2f5c4f68c250d5a060a612cbd700b627b25ebcbd71615116e0ca845a8983130409a4bd7984a2f5c5464c258ca627b42bb85bd1849308e03a8d4a97af35845ba8679184a339c25f8c5e96eb0b5c6644b0b8eea0cfc5ec4b09860e01242c185c100162cf2545c4651c5927ae0178d8085cb000400182e480e32a2c4f58071007a308c6708c5d15b312fc6b0860b1c8127ae6718679198e01c447dc2d70079170e21185c318b51bbe62d8281825e1892038c07119c6354c140806d13d501c647d828113d633843778613065a01c41378481011701b41954071850227ac6b6828113d6022c0388bd71516065466b48fb81160c3c1858a8b19c6331c312858502421bbe0458c5b19c1121e14d826e85eb108c6da42818116308c67085bd003e15fc70e8c5c81173244140807301150a0667082f51845022e4f5808b19b20a040798bd685eb1bbc2438c5d02aa10a466f8cc70582121c62e804d0502022c66c88fb065611fc72582f519c62a2c0cd8029033a1aac1b8810116ea07b44728175150f00b401580451b1e1832377c08b19b209bc26b84f31ada0624377428191f601ec613408b867e2c2c1408bd701162dd456c8071150d2b6619f8b0b01162dd46b68a8781be27aa35fc3091a810a0619f808b16ea035c585408b867e2c2c5438bd7089e03ac4f54031806235a2043c37b010e0a0406940878616021c009808b069e0b3a140c30b010e1afc04382cf00260a0430c40878062021c16780ab0c312af616685598ab21afa543c07706f60fcc1c884d3150e35b44f5801d0b560cbc187846119c63384211835e950f0dec1f98b0b0a76) (q (ReplayFast.packedGroup 6 0x7c02a857f048e167c2b8800f11760554214815b1b5210dc21980c308de0852061c1d903ae134c12580c30071030606080c580b61fb2060c8e11042007c45d8429018a236c0dd88e70182396a0ddcd5300ee03cc44240c5867e211c06f8e8e80c30314242827100c2031424981d903ae20a42b987f7124a07440dd81c1030200f4460819b090624bc27784d90485074606282710ae607443fb457384e220a403088c1115a149e2ce84be897b15fc2de42438f461e74121879e84e3018442e8271097a0314289c00f00ea19ac74e44bd803e017469b805484e301743f28d370da90186062817500c209c449580c5001e01d402082d7005e245a138c485018b0184060806104e2239c41080c508c212f4469840f1bdd12f601488e1061215cc2118d9284e3103c138439b8dea1be429386fa860306dc291862284e303146f7806104e2018406080c5090237bc0fd81f9034e118425e8833107a2074412881f08460c046ff8d611aba182c30b84171ca619143308439105a20bc1f2839a897b018406080c5090237bc2308309097a22a445e8911123637fc6c18d5d0c1616cc30b81b70c8a148c21c44bd80c203040fc8493018a120428981fb034e1184338858b04ea06dc25e832500da06143b487610a5a252445c865d119912f6371844f0309030606088e71d262082221c195061223e21cdc51d0a421eaa138c1fb03f207bc0fe894511ce22dc41c89170cba2322062c41900c22184062859704e2017441c82fd10ba202c00e84a3119109c600788450c16184c6b082dd1091001e17d84230c16178c2218613065a160c0ca862319aa01940db8e0304e2001c1cd8025097a377a424c1fb03f207bc0fe865301321f943ed84bf1cf52116720805c89730bec21184430b0606543118cd500ca06dc70184b904e2001c1cd80251bbd165e2cb8828908300a443b459780c224ac43080c5124a108c1848195115a00842cb81c30fee182446040c590c20184062892b109621040e18297151a02e403e4841924a20a42cbc6ef1209031600780610912118443080c51b8e0cfc424800f1d1a20fc07286530fbd0316420885700ba003c062884913c6134c72188451086182c6b08dfe818b0174211884f001e165c12385ed01d220fc0628de710a1278e0ec81d7055e09824eac3d31bc5218643088471082235a430c0610912275443080fb11b5218674680e110c1275646b800f00720abc47388d700ba07640eb826109a6390c3058d6111ce22ec45384bf104104be6a2812f1bd1263669c8dc892db091c16f48fb8ce2361c66b48ed9aba1a921a8c2c106060d42475c829032223023f1c2fd0c11018623c847b00c21f8c468c85d11ad1f8e33c892510ba1f8a467c5f71b6d2176329800e80c319e423c892508ee11ec230806111ae1f8e48288ad11821974414406190ba249436a857f0b9a15c42f587e305fa0c74030887b87ba0852030c2d7115222f40308e1e90bb24940fd81f903de07f43f687f31cf61f943ed865d8322197436146d5801e075c0ee85bd0da91e26351842f0b450b465e582d117911d8e0ab801a8e8b0e042e545d58baa19d44c9897b01ae26a2399c9e309ae277a247c48f06811b0621486c08ceb19d4561896c8ceb03bc06e896a8bf7399473045f9965217e45c842f185e2006a29fccdb15ad10561ea83bf14290f16184853e85a30f141e08bc6857b119c0c9876284ef0f1c15e424f807203f4074898a82cb0594127827701f22dca127c1650bf5092618484231c7905960b2824912d603a44bd424981c236420b2c0f704ed033656d80cc82c705940b14111879239e201cc733178600e4088867d00790446124803902220b5c645802f06220a5c20a82d0849300e43998bc3022209242ca803c84931e243998bc3007204440e6818b04921bac1f7824e8493062c124403982221ccc5e180390cea2bd43a2826f00e20f243c489d5008a010405b802f06a6322c16b8347007a062c3c180f907e6323a33ac0390e662f0c08886748e8b1d14645802f00720444020474591f61ccc49f8bc2807300e401e811105ae2dd464540398e662f0c49f826f007201c43c481111aa600fc20c81cd031632543ea8b7508c6322c1a38784807300bc6458039005601c43c48353068e062c392836708361e1a399c78913aa1ccc3a28c8e8f1304446b6476790ba2dd23a3c11f0ea11cce08880f31ada27520bec42f05e5044643d803d0e8e05f40888c8f00d2275407c8af50172039c5af8085131a025a0bec111191e2f0c3b3878914ea044464785eb178603745af833d1aba23444678c4d0e6601c45ea8381192a172c215817c8e670444647887b007a1e242f48a7506da0b5c5848c8b08561ccc1898c9490f70444647806d00ee27540798bc28f1329d443d8bc300ee00f417e8111191e0f4c3c4831c90f723ac43d89d491d729d40888c8f00da00f417e8df70f1307343c48bd690f704440798c8e8ecf03bc57a41118ece00f40888071078e21ec64a8d5b039921ee3b3803d0f130b5c33c8c8a82231d9c01e8747022227543c4833906ea234402788cf062237723c4c311022227543b3803d039a0ef402788d1119e240c6ad8c948ecf044403689d48223014c088807717861d1619f80eb15e904464ea803d11a2233c19f8af500fa1d1416b8c8b0672037c5af837b0222) (ReplayFast.packedGroup 6 0x181407b80df003a03ac121816500ba06ac06080a102a2080c2ca82a3839a28e413781d388de0bf41ee8a8882a301d41fa84eb056e053c1f682851cad028607b80df01d6090c0b2805d0356030415181d300ea0fd40a78151026a028472b41d381be03ac121805d03a60b5c3368b8283a703dc06f80eb0486059402e81ab01820a8c00e82ef03a50a8e15582a307db219430242ef81be03ac121805d0cde18420e9c2ef08a2074c03a83dd07da0fa4143865b08c22a22228c07502ea11ec0e58451083d0fb6388870f0a621bfa177c0750e0a149423d80750e0a14f41de851f1512074e17e82fb148501761f6816501d6037c121801d01ee0bbc02e83bd07d2074c5ce8b9716a611d417c837983ca16f20e9c47300aa04b44b6857e80bb074c02e42ef87ea0bbc02ec05d039a21e419442ef87ea074e23980550afe091c16b82ef03b6074c1c842ef96de219c434832883b70ce417382ef06f20b340ed849687ef0be41e6812d80aa04b46db43ed81be03ac1218165018228dc17e80f700722da44318329077a0fd45a582150b7a11bc0f2432986720ddc73a839082cb044406f80f9170a0ca45b2816508e62e42194c0f901be03ac1218053011e04445c2887310e228fc2fc85130a462e4a0b2c0f901be014c0478111170a00742fc80550afe15dc2e6824704ea186c2f5816505ae2df20b2c86f0cf22e4c51f8e430c461a6429084b8822303ac06f824301f204441948b65098203e408880df06522d94075824300a6023c1fb83ed172a2e3c0b282ab00ee21cc438848502ea184432d80b7017a17e40c68b5116b235e470f84291726357423186170cc10ca607c811101be03ac1218053011e01dc439887106520fb45c78a3f057e125c1988e0916fa0d1c0148d530a522e4c2fc84670e110ca651f8077013215dc2c1832906160c3c5be86251725165e2c184230b82002c66a4111822203ac06f824307e603dc03b893f1aa6156c2d582e71c9e39c46c68597173e2de45cc83c90dd209742bc4597865e121403085970672124c01c88631ce9165e51c88170b2b13a46cd457385ce0ca2088c0eb01be090c1f98077127e354c2ad832905ce393c5ce8b9b172e363408842cd895612a4166456d89a60bd2294c0f9003a037c23c8b9300aa34f466a452389de2d62258c3770c9507d60fa81f102450e5e1cb877f0a3a1df21cbc5290a461e52170c7990f0214c43cb429d87ce12c2108c211072d09ce1b684d7160d043e139829d021e0b842e4427b84f6048a224c4f70cc211241718405073e0d0c728452d86da0c146ce451986ea009a289c47b02ea01d432b817089df108c17e819b0c12000c000898d1a2d124e62d860b0c26160c16e8cd500020152241c619066a125a0a9c1531a6910f60c98df484872cdc1218b4684e30db435384d7078616bc3074243887a2d04138824288ff0654239860b0c26091c00385e3065a17b431181b70a5a378a138c2711676316c3058d61090510f621e898504e22cec16d847f167d120e6ff8b38887b10f45a48679167e09c459d847f9466197459c443d84e22cec1aac5bd0afe091c62d427183aa09c45a08b47166e261400f80550afe091c720824385ae090a04ec09d017d0c6e156855e84e3092c59f82c1168e216c03c8a3300921c745a4842304e20cfc5a1848502ea352c197832b008a00b41de830d016218345a284ad17a60d1c2f8836884e3092c42d871d00f212140ba8a871a95092e242807919bd090e59f8679169108be117805483f70a14357416382c6010a056c0ad0f8507e6198831a83b30bec234880882e305c4016802b0d9505c601f804102e21af20e8c2fd05f6259a092c423061204ca082c19b019b007c30440c18116018406280c1019601e438e8cdf06560cfc1868677019a049408280f311410496079888a820b032c060806100f20cac18680c50cee04141218347113504160ee81d90196018403c8e4b06560c340fe81f901821c7466f8677024603542498519092a151c0fd840d0376041440c88591135041606080c50cee090a066c1fd03f2048c2498519092a151c0fd840d00c2225449c8909024a04140dd40cb8182032c33b800e8197030406680cb10d503360fc81fd03b207743f080cc81970314060833f03a1030606080ca839303dc01e40c1818a092c060884b00ea279a065c0c50496249406088ad02ea212c00e882900a6011c0f781fd1a9619ac0228023120a02fc46082c1060607240aa8429031a345c355819d0b5a04042b6885f019621aa060c0c500a6003c02e80c103920634138842906aa210c40e801d0fc50d5602e859d1c3d09c616b88bc839305d403a80610391092e030807919be018403c81fb03de12540ba8e670681090e07989e701b235cc438833f107d0416121810b020a20b436b8814848720bc49981030dae21d20ebc0fd00790746073891e824b0d1c49940c5818a07543fb8079018a07543fb8061092607ec0fc849503fa337c23f832b1c961fcc405840d06aa0c3440085191bb204946e5834703771d543ab843d0ea5031600780570a250306336800e8117229c060808b03860612045c8d30116239c06285850375070603b85948377208466988ba818b20846ae808b11ce12fc45d408b81160614060408b80c22344187808a8187149431687be8183031447080c111ae))) (q (q (ReplayFast.packedGroup 6 0x38c4c747bd93ae1f8c64d468f87920f7465346878d1e1a1c0d6868a8f3f27645b180df15f11c6628f8e6f14a114be3e6852f0f9d0f8e1f189ed079a2fd238bc99b00ba2b32168c2d1079e381a29ac7150e32147438b452f8a3a1f42294c0fb00790b96172805485ab12ac16a452581722a32131c263007903a6137852501d2283a292c0fd01ca2e5207dc52513fe03ec4bc452581fa03dc58f42639caa1e7c4ff40e981d2266a061c525018614d4294852f0f7908661328263043207a241ec22d094520b64f981d719d9209619f89789043039c5ab481d803a2b8a40bc2fd02160f3c1d042b982ce08320f9c1f3057120560c8810b0a7102a6054808290130bf4510480191e61cb23f6c3c702c91f8e07c8af68f87194451e47bf81f231ba3dcc23704c117661a385d88f57007c00e8ae48f4703844bc479f81d226423cec453083d147e085851e8f3301740728ac68eef1ddc02a47978ca22d8a37fce0d0dfe03523cac0e701e6090a3c0cdbd0b39093628484fd07f90836028820c8193173402a80031aba04840ff8da9049a0322117c5cd1aba08ba3bfc0f301d62ca23b4c0f10ea91d5e07980eb16551d560758b0e8c9703cc0788cdc8b930c541ba85c90956192a3a9c96b021a25f23a7c23701a11d262f581211a8a270a39dc46508d2286239cc6bd1ae91cde5a9865115cd151e07b80708a2b0f6423781648a2711ec0d580c102ea169c289433b8b92145419d81170a8d1c460bd8c088e1f007c23a83d902c91c1607c8ae68dff05dc6bb45d98bb217fc165839f080a1bfa1bec37d092d0eee09086a682fb0c540be420981ea073208ec209040604741dd46ff89ea115a37dc4f507491be60c2878c8dab134436a805a8deb0ca473a86c3846e100427e839c8cd719ac36146d787be356a36ac2370305163e239858e8d9703bc4c046af8d3217ac6ae8dff139d1aae05880428d37363c299466b832223b42c2465b8c8a1aa232bc237092d191619e862d913a125a2dcc09f00b5121e1b68d6f1cb9102604287b8837b18940ca81bc8567064c68b426d8522121a11cc04b1b1105b613682d7134a18b4527888d001e05d40b6864508f62f9419f8ba715aa07642de83390afe125c2b885b903a62fa4272855709fa0e7422b80df08121044121855f04720acc1528e191b7d191616b826d134a2f9c5f28e8b174d05b616b826d134a2f840b680f915a905b616b8ba7011e0b5c5f28be10c5a09b44d28a4f035616f42bf82470b3e15c45da801f085205543528197086e34d40ad84dd09be05b2316c2d7149e0bf413689a5178a2f940bd8bb48c2b08dc1ce45f189fa158a087c22d0be1026e04d810e8bef13bc5dc45f181aa090a2a0c4ef17410e26661899e83b3007c00e8ace831f19744cf40ff9ca617dc0ec40c99aba04840ff80c91aa2345c6d48389031e03fa136cd6d00d615042f882d7149e2f943168be7176a11cc52782fd111a003c30a826d0c9e2f8a316c473111211fa307c421086517c62f885408c1b330c5d945f18be20b5c5f08be5176a17e61e986268be3293c5298a5705ee29241e98dda8ba712a472645c986ea368a2e0c47308da30022dcc18d1c3e2ed22d6c19b131a12fa2d5c21b03d1112e22587390e9206bc3a7444b88961cdc0d8873a889706b40d9874c83cf38246f784130faa2a32091c05b06f6027e04285cb019e17f409181f5013e079c04b4267871e099a1d5cd9909c108f61bd8085089617f429d8d6d047a0e441d5814103ea268c091423b89ca0e4209bc13701b208ea09bc137048511fe211847f086516861a3859d8052174a2cac3710d01163e23289e08af31294253855e8a6314c40ca819314d514c62988a788a830b5c5e2453183363142055c54701560eda046c475011914661f385188a570a3429845298a5614a205ac2ff016914f618685b884fb09f42a0444d86261132299c5a70c1914c6292862c8a531184299452385f63a12290c2c11c4d147e0868242834b0a240d244f1860605ea1d9c4a90406081c25383b282fb0dfc0be416f82de3692266c5e90b0637140cd89ca89070df41a041dd932225e407189fe811b11bc2348cbc802f02e400b83e909e1005e0ee80b9016e005c18884f1014e0cd404681151bda38ac11884cd0905005e0ee8017017213c419a8375095e1a6a278c3350681128e08a8da688a30c1c1b6868087db119c22181950002358a1cbc28d08c206cc12f439388ce001c72142ef898e13c212dc21904b60ae2136c2f91c0903fe28b80ff0b1e1722109c1431a91057e136815f042616820a8c47309ae0f640a8417b8322128c2148003000205ec69c8de885c3108c12cc2590b790ade1cb82e085470f6446786a6846b130c276416585fa2a220a8c4b5025904462698392804f0fd4013405d8222017406f80f7007a0594075824302a20fa4436886b06510546088805d01be05445b1801d170e2e2411a8d8b171508d633c8b7b147a0bfc2518b5682a303dc088805d007a059407580df04860aac436886b0b2a184430280950672125c050c23504c1017606f80eb0486017403a80a10d620bbc15b40a181ee037c00e80eb0486059402e81ab018202840a882a3014203dc06f80eb0486059402e81ab01820544337807505560adc253887d07ba0e3c2bc42ef85ae21a215bc05d01d6037c12181ab0182) (ReplayFast.packedGroup 6 0x5414c8e13009e0cfc11282cb060e110c614883f0216318c0c88b711c3d110e1538399975219745db42cb86722a9c52888291056289c24b84b101ae13f4272839d147a08dc70d4225844a0b2c6148cf3107e042c69d8c628597068c1a387a7032a2fc4153c02902162cf42c2858902421804588845c844b2a4c5528347034614c43d3421f87f61be20d9c36d15260b0417f8d5914d506c654f865d18dd06b652880ef144d04ee0bd8c6e802b04ec2338299002a19e45028aa5060e110a0a1c6071521005600a80af93e626e401fc95f007719744e440158076005401f80b90f560a6409d8e1300aa15fc0c280af068e38cc61440af8dce1d6c0a181b30ef100ee01d803f8532005409d86e90112384c041803f008600b401580af0672125c0d68cf5054e0fd427285f0835b01141a381850eb61c940d983630ef205243c140af853204ec00a86e90106022401f8043005600b40118e13015e213c1a381ad1b7e06143ad81af03661d7c13c8778835b010c0118d77035a15dc2de8c3501fa02ec01e41ad85fe160c2eb82cb080a107c259821f154e398c4788b8c815f022470980830f561ac402a82ff0aee160c2eb834710be0b2c0318405036206bc20f875d054e0892044c5d3115e20ac483818d0e05020e41488ad120a1714381403f85320054709803f035a1c5201fc299002a384c09d86e9007e020c0bb8089050a0a242098456811305dc20d872d07f214140c2839906b60d9c39240838152020c0a08654807f005414c813b0dd21eac02a85770b06175c3588089005600fa044c2ff02ee217c1a380290ce20b2c0c6840508ae14143d9403f9c2600fc20d872d028202bc04483408dd3094c2338aa5088705ec63a41ad87ea195200ac13b0dfa110c01d85a70dd20cfc03e8041002a004404e81ef044608ac258879d03591ba637e80a307f601f40c286e706ae1ba201dc0a300761bb237ec07d007e011401583530ddb106c0c286e706b61bb232ac41b0e59110e2338bf108860cfc0758b2488872fc40798d0e833f1efc576413b8caa1bf433c86c5033e26e44af8a07140a06d405c87d51b660b9c3b3885d02760d040ee8335019d06d60ca8a8d02d606d422185b5001200042cd81588d8b106c54687d5082239420cfc6fd0cf219543628e510ece104c54680b9028a050c3d580550afe091c62d8439033e3472362c7d50dfa19e432a8299151a05ac3c286690d8a076c42e46c58d8a0db4422830702f60fb463a4845808e298455288450b791b1661a8a9f192e343a334c66906ce1b123d0c7a11a1d217e51380f9153d1bf614c885f13e60d1c70986fc8d631ac467646d18da20d74384485f8532384c37e8347109f2a4c2f3c5e702f6318a424ce130e551ece68880f9164d1cae39583670f911e1655383ed1a391c56553830702f631da37ec1850f09127624e87088df32fac67683cb1cfd195637c833f00fa19543b38e130e12127420d8015008a08ac04e449d86b61c5224cc49d09321eca2d5c0950b56010a37cc6fd17d60a641fd83cb0df1211618288f68dfb0a641df83fb0df11ac642289f28c6301f43b34547805e1ac419f8dd70c610a6642482990dfa151c16b88571939151e14c8849196e277416b8c9d0cf232e47458c1485330a6437e85471a5a24944a083f5109d151e37e865310920a642a386fc90b7371c01382af1c8a0dda2a3c47305ae0cfc42d81db0cf2151c42e8a15092634ba42ec3f5004e062c3c6836306ae1c9c3ea87848a8f2ad44b185471455216e4fb890b1a06243458b83770a8f009c2a3485780d21d9a14cc2990ca61bf22acc4070626156435147ff857e168a22dc1b51bd62a2a14cc8490532284468f82d719fe19e4695846d05f6216c62242999092215c33c885d05fa11cc14c89bb187e311c1e9845a853311cc42f87ff09260a623ffc2fd08e61bcc18e87ff072717b41c985e890bf284c69083d30de521762398aa912c62acc53282fb10b70f4c1bc485790920b5c4fb82f710ae2a5a37ec8490dfa2f2c65b82d7193a19e436b8cb88dfb212442d885d0cf234ac2368c4517f62ac46958195190237fc69d8d6102521bf242ec85b1092217452a889908e619e423f8bfc90bb212442d867910ba0f7c3138d5b1905217636b8ab290b721240b682d719fe0bdc16b83df1bb6319a42cc19515150e4e1c982750c3612e242bc17b18cd00c62e780310d4521460d187a8909f0ce411dc3770476125a424cd13194e30dc4278d151092316a427cc370cf233bc550865d18e1212e03e81850dd521263058d611bfe31c2092c58d02491e8607c8b248a6b30c41bc89fa8997030c0a4853481c7283407189988937126c28884cb05e511262f684490bd11c060c887a08c5718ac34c4447832610ac2238dfe8def0f7437944498c36178422446f3803e0592223cdf1088d0e5e184810d1b5e181c033425f8c0e36ba0d6c25f035a0e5c37941ad8e0206b437b47e38fc6210c02e8b1486fb0dfc1be413780a604da241c3750905192e3258de487c7146c1f145a38956168a2e2c8eb01810bde17b85c48973119c25c4449860a1122423c5791d0d165e024859682bf06b40af4163805a058a092c0490249068610381a0908b03e458941a1840606842e946f3835e1bca421c7e301ce017456243cd87b20f3467b483f82da2f7a3f1c9f512ee)) (q (ReplayFast.packedGroup 6 0x3cc4fc427b81fa0732108c005124a0a640058211005e1d9c034867908ae0cfc19c83c70d8a16ac21f846d0b8234c44a38b31092e035c2728b9b00b6060c052c2371bda368413080a504f510fe213805b03060e3c19c82410346126424f810b087e06543d6874d06b625d43d3443f928e321424b8191087d127e41a8ab714de125c0c9843e8933227c52b8c01092e065421fc4b70f361eb421f87ae88af19e449282cb07f61b14213846d0b8234944a380f501de03740e68b310c8a2e6a213c7cd07320d6c3ea87c084230014005829904220cfc0ed86790ece1b1403e842708da285c6988b3108a3009c226c0f70399109e2138b3315720f1c50c844b803a0592213c3f5004e062c3c8834586c21e32108c0050532002c33c821105960d14212c9bd0d5e285a1a2c299001600141088679068a11b42e080f31a490d1616582f906f231040798bae85970f041e78bf6842319e400580050532084450589bd142e0f0435742118cf208442368d250d8a03e459880b9156e06140d18c8503221c841b387648513159436482890299084633c82f903720b2c62041b985f20f046f383790bd631241178c0a80371c1462040058532002c17c8473000a006c1088653001e05b41e7848d05ae17ac2f685e90bde166c13a85830b320cfc19c8ddb084a0d140858b0b00ca00240118001084e06e4148816b0d5604e2213cc1d160a05660ac80b31c49109616b83cf009e22fc5758c6d1ab6374c06b849706ee39d4635842116aa13f411b839d05e50d1651280ed150909de52f86271809084600d800b08e60a6417c8e130422003c0b683fb04ee12343e082d71bb617bc2cc8345084a2a54662835d02160a4409c442581ea11321a2c2d708963192108c6530009006e0028299001600bc3b3806900360cfc33c86c50b560be41e38db70bd217842f581211bb611cc22883451ab608421a2c3870482356c21c843314e2232c463849905c6109c2128817068a138a228cd5b177d084663080ed15e5006e002876700d200bc005847305320be433c84511b6e17ac2f481210bc21b141fd87cd08ae023c134801b0f6208447148d5b08662fe455682e306b6205a22bc34106620d6c3e0445188e60f041e78bf9112611fc529444d85ae3164225c2d701ba03bc45f8b550c8a2baa002c00b08e6001442541c99bb6271a002c2990016072400282d7078e257421ec627138d072636283c708e607221ccc73106ce1f320e4c1850f1a1bac3c881450391032631389d2800b049c23982f905ae0e641e383791b6e04b42f58005003a0324602439988e60be41e38379025a007433c838b07320cfc531849318850e6617c8db70bd604b400e8005024e11cc0648379008e0db43da8c0c871728842498ae885d305ec63242cb878e0de2119c789089908960bd8c7e80170a640058927124a346c1198bef044a33c417f83cb068e0b2c19f8aa306ee2c8c19c810b1aaa125c2c3858909ca17942aa86010df61412165ccf1068e2fbc686859d1545089661c8bef154619e468c84e10b0a357411242a7870616e2119c6530016280c61c801f046633c412acaa30eee31ca119ca03187208a62de857f0ae219e468c82259bfe31ca10fc6c704c107261b38726838721241a389f2836b044c11980d08367061434a4015802a27fa0d8c35b0e6906b670981eb0edd024e1bb80928277039c5bd4093804e072200ac13b153d002e14c801500160b1c0e188570cf200bc36281ad070e0efc1fd81b1036a09a400d81b308ce2fc4496810b01ea00f432281a318ea047c0c8874a8037013c04a8093003506d61df802f0cf20b1c2d581b308ce2fc40778b2483671f343d882d90bba127a0d8caa508ce108c62d86bb0d723a0a0d6c7670cf2215c0d881ad067e0fec5f58c351a1e0f2c0858467032a1d640da88370f5106b60d8802f0cf2215c02781b308ce2fc408581ad15c23944209821f151906ce183867910ae06cc5708e51080a104c546822517522fc421e8bb6844b013c085821f8346055c04e81f50446112a0d9c02f035906c6017867914c22a942338305035a3944202843d14d506b602782290faa006e00d816302ad002e00a8653053206cc2338e1303620e1c1df83fb035a0cf410f830700162fcc448888f17e220fc24b861f068e13f43c1822509a6137c2ae8563007a104412a854509a108961b6838b0f8a17d426384c50bc2172c38c8a9080170c1c1b685a11852318c228842902aa0644005819c843f0cf41c383fb077e384c528882910560a9c24b80f5007a227438c8746835b06b410f82cb107d087e183836d0596087c6318009001610a411241b185d20cfc61a81b119d90ba600a82990366384c23382e9060e115c1cc8c29107e2c4c010810b18c610a40c88d950b1601921ccc29907320c1c0858d550b0a161c2c481210bca15543008347079611741d282e306d613d421b84d30a0a2b9432e8aec8a0b0f2c059813906d20e4414684ad0abe100222bc3fb19da2fac58f83470796042c05987510e52110e0fa8d7e85d3013c5538a51105220ac54f8a27154a0ddc258833901ae0ba424b8a3d09ca13f436a42cb860e0db41608029043e2ea45db842902aa08960c8819c843f03bc2288aec83670a64709822507f606cc10f42a7868e2a4a0d9c3bf0d760db40d983071ab22edc1538c62844b) (ReplayFast.packedGroup 6 0x26444af89f3060600a419d89ff06e21a044e4413b801604ec68d8aa706d62c9c3288b8d01ce0cfc688436b80ba0264251857f045a31dc2b88636827704ec1db836b1a31109e0b4817287db039407b8b890ca22c8a1dbc13b001615141db8a9f0a32141401e43b7801604ec22e854506220fbc213856d045e0fb40b583b700ba149457643b7876e137c2bf80988adb14646874427807a039407b856d08ce108c0ca8309084e018c000805506be15fc12887128adb2e2c3288b248a8b15b42a24579822a053a2b6c0f901ce137c5c5822f16ad137e3288b25045e2bb21dbc5710c36128c1c08115045a0edc31b84f50c4631d222ec4df0ada00f422e8519153d117615783ef0a32343c22e8cec8adb15b4282c0e501ee14122b6c0e50ada0cfc724456d81ee2c945898563884e189226fc1d709be151607c80e70a0b1f0c51344df855e0fbc07c80e709be2e2c22e8b7a89bf128c328822d09bd131e2498cf2827704ec0058679098e0abc32c84eb0029131e01e83b90f320cec131413b801619e41dc8e5f07721414263813a8a0b0ee4268c0e71479131e1dc84f1104111760ca842308ce00a4312856b0b0a13d4090856d0ac5109e0ca84670b0a162c090827505ea09440db436b954608bc63942a786e20492140c2810dc100566868ca519da2a7c181801485130b5c67d427b85fa39a2117c195061210ac11786090b0a09ea10dcb8b01ce343a005c00b000a08540608ca90436194c5e6828911c60b5c64f833f03b62bfc19c80d7092e13445b442898ca62f3465888e3018203bc57f82a701ba2da210dc0050016086c65482d70c62327a10dc00b000a085410d89df05120cfc01c80f715fd086e0058005042a32c414c89df01f22bfc10d80e716d1086e01780b900861994731821b1ae219e436285f4853332a416b8c9e8017002c2bc8005042a0a64213836b018211741e38505067e076c19c86791ab623a4580849701ae13942638b6a8a0b0b5c46a833f06ee2bdc19c80d7092e13445b0445d878e0304443816d009e076c19c8d431ab62f3a1b5cbc714f20dac64c8a790216236402780c103b60ce46a1865519550dae5e383cb02160c1c46c80c11aaa0d1c2c385890bca1554300833f08ba0e9419c8af906d613d424b84e50a09109e2bc80050c920b5c168854507f6326c2ce86c5084d151600285790c920b44005866707f6151433c86c51502109e23284268a8b19242bc83fb05320db400282d10092151400586670ba6030433c80f500721a4406e8b6a8d2323a432280ef1601174e525804907f6174a333c2d7018205b446a866700b60e0c04f867181de2bda333c0dd16c119262bc800505322f1c6528a790216192464c8a7918a2304433c8d3b1955192616086488cab304469d8c508c93042c17f836d1aaa16146a88c508af3194c005455d85ae303a005c0050aba002c2bc82d70c62275a2bcc0050aba002c2bc45d3878e2f241b68679179e151623285448af301f43b382d702da159419f80eb15ed15960798c9a85130fd442d400b8532157400580050182085414485d30aca15e44ed895906da0f0402487670cf21b144f087b50a8a051433445d38532001410a800b0aba0a242dcc2d713ad0a2606082890af30abc27585790ba50a261448767018217c4303428981820a24303864914f62bec00e83c70b721672324c6790d8a192423280f9160119261b680470c92379c07c81450bd22c043348db88c93011c1b683c101f21514580460785ae1ef2144c2af017217c433c86c5051217d43248cb3077a29ec3038c128c930f040738a3716962dac303c01f0b7117d605c82af05120504017820d03da059c17381728be30b5c64d88d50bae17760738b608baf02e402880851c26190c05d81630c92199c39c455d800a27642ae8bc70bba157400285d68bbb0cfc0758af88baf2f1c4ec80f319491576002800b042a0a6446c80c10aba32942e9c3f5065115764ec855d14f219e46088cab0b7a15fc2b884bf18a1157664c89d906da0bfc1608c110aba16f22c7c2e7004d002e00282150532163c005803905ae18c44eb82d701e22f12005c58f0016030416b85d313ae0f1c0ed833905ae275c3f783f51ab627846a181870d21174e1fa80390ba60cfc0178679031616ac1e38d5b0ee230640f08b0085a712a416945d385ae00e419f85c581ee2bda2c7c00b0b1e00e44ec80f1178d163e4ec88d901820cfc0498af8801717142e989db07820db416b89d70cf2062c2c7800b13c1174e2e2803905ae03f464d859d08ca304c53d801f0fd917164ec803901fa32922dcc46502c9167633c8cb28acb19e42c7455d8aee355c62845458d761ed21d5c3cf075513f616b89c689c70b5c4ae44df95da0ac4589412f825e182c0048e2087570eac34c44578322321213dc00119a908460168532824b0494312400b8d2e1a4c3da400580160014492821104f6115c32982d702da2454683833f16320ce406b8377092e2dfc268c4e5098f016c0c184c58ca6029411b8d470b55115e22b816d05ae27e425bc33f093f03ac58c4457867e0b5c228c9f9122a341c58c837708a109ee1088005124a002c13d816d05ae33e448a80f501de03740e68457163109ee329800b000a084449282d704f627e224cc0f302d909ee16b8cf90fb209ec16b891501ce115e3228b7e887f))))) (q (q (q (ReplayFast.packedGroup 6 0x146c0448a8d03b6106c6a183291cea06c426583e90b5102263fc87f7018e146c19483e904ce070c5004083815e031c28d80ad0cde11c41cc801d00aa15fc123843909a604d43ea849d028a020c0ed8390810702bc05680c708e206cc1cc8293003a01542bf82470872134c09a8c5b0a3619bc041851b1a2a0c5c24d83c9099614ba041c0c708e20e6400e80550afe091c21c84d30a3619bc19c80890106385c19484970d7a142c26540ad815e031c23883990526007428d8055015a15fc1238d45180d02b619c81b30b7a15fc123843909a604d413381b11c260d3c54680ad02d6054a133c4a511e604c40f782a90652061413341b18e560d740d8429388e200f40c58345052613643c985510ef50e6601d8399077320944ff4399815e0cfc57287ab07310d1601e818b09b21e4c3c8838f06890e6619f80551c6215fa057c03b153e124c1cc8d0e807702bc07c89b9018e135c01d895f0cf22814723860b1b06272201dc03b12bd02be06380af01720ee2057c0c7015e0ee6572897906d70f541db40af818e11c41c3836b09ae146c13580af151a0ee44af899100920dc420d86690cf20f1450240af818e11c41c3836b0a36135c13583b9015d00ee01d89f287730e1c1ea8115076f135c238801f0b7a0d7c2be82e30b5d0e6633c801486d7146c01e84d905ab062c16a4365832a112219dc01d03a50bd61ee82fb06f10b56279879284d7194444e826b07f213b43e7424f86da27240ffcd570c1607fa118ce5f1405031e32980c683bb0b5c64d416985ae2a52064c19508da16f46b2857702d6160c021802319a9031e063800b019205a410a808b03ba238c16b8231193d07760b480c9018e002c10a808b05ae07743f7823113ad07760458215049e0b5c57b8a7705ea32842778c4e82d30324063800b02d2249416b81dd13f2201c50c8231805e0c440b982cf09060d2c11841dd83ba093c55c802f190e08bc1b5424f862200bc167834b02e6120c16a823199d6093a0eec2d71a0e2c6416b80f919f214642264169818e032400581dd04620c440b9840502d225a433c8a1b10b2185c30e8d5d0b1a335400482b313a505a6188802f059e0d2c24182d502e633ac33c8399062205cc0b4802f08e60cec4058365032a1a721ccc7db049d08c616b84730fe225744fe823108fe27ea118c2d708e60ee44c7823113ea146428789e5030e1f4c2c889c684630b5c1c3884283bb031c23980c9001607741188a31013215fc1238d4514e508c600580c70192077423982310622120c6758399013215fc1238d45103e0cea1ccc311005e0b3c1a582d502e62044127423185ae289407c8a950a3203dc54241dd85fa05ec0ee8231005e0c440b984050b9e0e6404c857f0c362164644439989262cd2118c2fd02f60b5c63641dd85fa05ec0ee831102e6120c2028ceb046202642bf861b0cf22164464833b862200bc167834b05aa05cc127c40b02ee1af4546423185fa05ec33c849315e5077616b8231049e02642bf8577048e09d430d82f50472146407b81dc85eb0ee402e424f85fa05ec575423185fa05ec16b80f915d5089616b81dd002e124c5c041dd85ae332c47784b905e9038672285668193031c00580b901920cfc0ee82d701c2326a0eec0c70016032410a81dd01720fbc157814d0232045c722808b0ca208c416b8b6101ce275a0eec0c90016194412740e98336270a064c0c7001603a419f81dd0192349c5078aaf05fa0892064c2d70192286455c8d0705fa00bc1e9833b08da0dae2e78d3086770de462540c9867625a41e980c88677194419d80e714890cee32882fd02f6039c5ae41dd867e1f8405c83ef055e39140a6811702320b5c0ee833b046233e219dc2d701720fbc157814d0232045c722833f0fc208c44fa82a7952a094617e82e883bb02e41f782af029a046408b8e450fc219440ee823105ae27e40738b7e83bb02e41f782af029a046408b8e450fc219440ee8231862227aa0eec2d703ba25741e9843c83bb0b5c07381dc81d3002c3288231067e03a2118c00b067e19441188251039a2e440728a0a84a308c406382d700160cfc05c847304a225844fa831102e62a3433c840502d628340ca845a84a3002c05c80e1018e0b5c1188473067e2a5408d82e88463031c16b800b07de02e4118833b13f22a3412882a686770cfc3288b0c81c30c4407042a787a6106c1cc4231818e002c23983ef031608c2128c46d0cf2285a11cc49319f508c61e9878c83bb28ec4c78b7f16aa0bf40bd40c78ca6031a08acc3501ce2d3a063c00b018e08544ec813b194a045428c803c822b039407b8114827703e407381158f2e2be2070c17308262a3200bc3ef002d031e005813b1406257c50383ef067628142338195018e077428c8375062200f419f897901c2264408a862f1bd90776502842307de27fc1b582af0462077400bc633022a005c71a42318622257c5028309017219440a689910202046403285850472109c34f40c792be0654211846707de1fe43fb89f300520a9c1188991018e0ca401e40c7818e1e8a118c3ef022a1b7c053823109ea15aa063c95f032a0b04184842308ce19444c881250c4a031c2c285390242094421a42a792be27fc15381dd094608b415889c8854f0b044af8651054e26421b5c2630ca214a219dc67914060a741dc81dd0ca2) (q (ReplayFast.packedGroup 6 0x25744fc814913f506e60dc81ad05ae0f641e08d0283af281c50189f313fe28044af84d705820c0c12741b39c6e33c46768cef19ea0f0c1db41ad85ae06b41bc8c2a82a70b5c0a941ad85ae0de407c8ae2833f2a4c2f38cf0828b1eac3bb819e81330b5c4fa4007811a001c01c80990ca60cfc0a282d70b8a275a0b5c2d713ae06cc607414593b203dc57c4099800e0264329800705ae326c01c82d701fa275a04ccca50ca600e407e89d8800f001c046c01b08322a3405b840f005e07e4728400780360264244808d000e0514329833f04aa0b5c51280f712b9051600d809909120234003823881270f1c14a40078a36018423082d70126194c19f8451000e124c0a28cca800f0b5c4fd87f1000e39020a2c493023703dc58d40938a36118408d865305ae03ec0498ccb11de33141c98e0081f70b5c68289f919f206541e9862a81270b5c04989fb0fe227d41c989d481270b5c07e8144811b00f40468093153e194c19f895f01ee289a049c653011a075c4af408d807a006c04c848902d603ec32983f50316105c0f581ad011a194c00d848907ea105c0d6806101260fb45918c391a26384c128c1e1068e1dba0d6c979137207843b983610ee1024e249892d01262c9207dc0fb02d7194c19f882d067e194c04c803d02d628144ff8281140505ae01e816b01fa34320b5c03d03ae158c6874099835a05ac128865304aa006c23b846105ae2a644ae8099153908e612a8653047109460b581ad0ca60cfc12a823989c60b5c07e8a9482d706b400d847708c2046c16b82510472194c0c581eb02d609bc0e689e50c76074a0b5c65305ae097c4fc89fd12ee26dc0b581e10d19097e16b825f01322c641ee844a81330b5c26c84390c260b742de809915c5097e07b8b1c8473006c230811b08ee0b5c11c801b08ee118408d825104be0226329808884bf0b5c3ec82d701fa33f419d8b1484a30b5c19f8239067e194c16b808904a203f467c4251867e194c16b808901fa09420d6c03d0036018412f8263070e194c0c58417067207ac13383b90ff226e430f81e10ee61a341ad86390359099e01e847708c2099c2268b2284cf1eac02a857f048e10e426c80f7164d098e12f80fb81f600f212fc33f0ca6006c23b8263017219447318e1307f2200212ac2d7150903ee32980fa81130b5c4fe808913f108e6662826f054607320e1c1c31a0d045616b811484530be413d41e5803e1dda0e8ce1d0979072602287b719c906e616b8cfd18560f341bc414985fa379c1b685970bd1051611c8cf8822b2a5416b8cfb019230aa063c4f7088d030e12f8aca811b131c67840698b7a30d407c8ae4807716f408a401b818e00ec00d8ca900d2215c4ef8a7f01860cfc57f83dd0cf2007404640c3818e00ec00d8ca919620f640348a7f10ae277c60b801f0cf20236046816480d300ec14c801b8076031c03481c9003611d442b86790372285c4b2819507ba030c1f48850818719e450b87670a361b1450884f711fa05240a2838f036216a406141b98cf211d40dc8a6705ea2ada0dcc67908ea0f743798c49045e302a00dc0c7039201a442b803b08ea0f7433c84250372006c0e88a6680371bcc00d8c41011e039c39b41b983721bcc0e8c37905f62ada0dccc450372310200dc6f30035072601d8c3900d2215c1148a0280d3194c0638069007611d416b8a9913f21bdc61741c385ae27e454c8c2f0e1e33e2034c03b19e201a46b6803b1872070c6784069807630e403481c39406007c12a408389d239d42d184a91ca100ee32980c70076020c0e1895905fa0f7423787490639070e0e180c7010600ec19f81c914ba0cec56f41c988de16f42bf85cd048e17ac16f86dc8387031c041803b038607244ed80ff0cf227820e4c0830076031c28d887b03860724609867901fe30620e4c46f003e059453d84d7003e16f425a81e48387020c01d85b9010600ec2ae80830076031c0d9c51b10f611bc00f8165015f0b5c53b40838076031c60889d9010602bc33c82e1195502be23186791955020e01d89d911b2022c063851b010602bc2318cab067e2be41bb8339092e03dc01e832904ce385c3cf8e73046e05c435e81410dfd02be01d89d9182216f4041803b13b20cfc57c80f7007a3264063851b0afe15dc12385e105be10e421984d305c604d41338e13194e1a3c1a3839f0a3a1f22041c03b193227646088ca5018e0f542de857f0aee173412385831ca632ac53c83030052018c0c680830276329a041c36d0bb100ee063803b010602bc33c81d107ba376c6ad89d0815f02bc041803b018e11c40d9816b87ba0b5c3fa87f31ab627ec32682f7039102be041803b018e02bc238816b12c20bf41ee831d0bd617b409082750c3619e450681950602390a0b5c2a30cf20742057c0830076031c044c2d7011227d2041c03b018e11c40d980af010605ac19f8679071602642bf82471c823514606416b87ba0b5c45588a9067e2b8c00e8d5b07ee30c43268c2c8107031c01d80af0106298c17e87108107031c01d8471015e146c26b808305460b5413582fd01ce28d20a9c0e7169902be2de857f048e11c416f83dd06f1022616b82a305fa2572041c0f910120a8a01dc03b018e11c40d980830fee1fe44ff8293011202b604a80a186720ca424b8e75028a051c050817081130ce43fc87f7018e) (ReplayFast.packedGroup 6 0xec0a98c43007603840a98d2117f22ab408583cf12761ab450681cf045200bc2de85770afa160c2aa8107167a37140ba8009008602c409c815f1a69054e01d86ad01c2054c0cc85f714a5066623284231ba631e42778aa882a7119450489a912c2042c266848c807703840a981cf0452067c0798a5917fa228c5d8836d01fa039c5df85bd0afe15c41238577085205540668da91aae10dc0cc803a833f1ab44d7800f005e04543b3806b01ea27bc07780dd130219144cc415381c205246ad83c117762eb456c8a5482930f6c6ad40e1829203845fc83df155a003c0488a0d02ee32cc0178311059e0d241a5834302e6045462185bd003e15ec0b281d30bca1184694840b02ea0a9402180b10372125c27f855f09ce192a070c31101220c640a9819f029200bc18882cf06920d2c0b9800f012204540e18a59177e2ec417e842902aa16f400f83d3019a15fc0b28515031a15c42308c031b5205bc2058175045a082c1528507038e0a2c0c483a901c1070e079819e837312b41b4419f829202440cf41a981ea27ba0cfc9af005e0c440b98167033d05be1888173081600bc1678349069604540f881a9096605bc0c48497076a13fc18d419f81ba266410686ca829306e46ad814909de067a0dcc09102a2356a0bbc1ab037205dc18c81b300160f8c6ad41bd8a36002a0dcc177045206ac18c81b300160f8c6ed82a318f906ce0178419081e010c3ea8e50835b1f54021415187a605420cfc3d307be2ee20bbc091062206ac0b5c31902a701f442a415187be26a2048c02f06220b3c1a48173009e104c1a0804302ce0242097c191025e35120a6c4d30a5505261ef83d314a5051615f834108620ccc179414188ee002a09ec1ab0632118423a8004827711ec09e40218092055425f80210add04d60818d3a825b030401941258a06018a009cd6d1bda18fc6c28da112ea004c3b64119840608fa08bc9bb1c3e273208ac4ab05a5043639d8a16820b2adc2348ab881f71184234800a81930c64230846f001500ee26e803a817710ac082403381760c4c1668032817711ec18a86a3080e0b341a4878908aa142424b403388f600cc1194093809e1a8c2ac817d0b4502361c08408807f0db4584403b89aa145c16282c30915009e23386e1032a184c19681de80370c440b9802f0571005e23381bc800f006c03080070ca6023400a8417002e1224013821500760b5c0b58c9e8077006c003808d002a018420b80170912009c19c8419067e194c46c83770652125c01d879e804f018419c803f082e005c19f865308c2009c17b82d7012602244ae89f90c4e13f2044c379011230ba049c2d7077a0f7448e832881130de440e812c807f0dd409a83e9062a12bc73a40278ca6009c0cf89f2804f194c01389b9007e280a013c0270672106419f8061124e2c8c1bb8329092e037c5c4803b839205043a74027867e1eac23080550afe091c6a28a6b08c20cfc3d580550afe091c6a285770b0635544618101067201841bb84970e9e2d5c0868c70802f0abc275802707ea15842538376802b02343298015002e16e44ec4017802a0234329801709fa0b5c4fa895d0bf227e200bc01500760234329801b08c2280c4f989ff12be272416083030852005c50384d70d0607fc30583711ac2264441e8634802f00540038653011a27cc01d895f060600a44e489ff1406005c2ca8990802b0054046808903ba00ec003801b0126122400b808d002a022416b85dc81270054044801b08ee0854046865302d60a62044c015007604ec652406985ae0a9c67c4015802a0b5c00386530076023400d80690912005c3f1801705ae194c12080b9022a054c2de85cd0bd6022454d83d30d3102262de857f0c3609d412385770a3603ec073822480d3023400a82d70ca6006c230847703860b5c0348c2b152a1bdc67e406985ae01a452f8a9d003e0542034c2d705fa0a8c1e9837918650056046801519da0234678801b185206cc23b836b19e90056034885f00d21eac3bb8653011a005407c8aec80d300ec328806909a22a7a034c03b011a194c04480690029022600380b9003601842448145055e0fbc0a68117023205dc6df8d77017501a601d86510ca608c400d847700760c5405c806100d20df420c804300220cf4314406992620dac457403b811a194c01d80690b7201a4329803b011a022400d846105ae07e2034c093011a194c00d84610112094c01d80690c0d024e04680070ca6006c230808904a600ec03480610be101a616b8069017206b41e38cf701f22c5a034c09300d20452049c2d701260de452f406985ae03ec0348d01019230b2034c2d7078e052429a403b811a0224329803b13b2280c4f989ff1402257c50282c106da049201dc089011a011c01d8c99195230446528cab194e108c00f89011b7500ee044808d036600ec42f80690aee21043d041b399e2131c549403b800e006c044808d00c20b0401d8aa115462a7c1b68844807705142eb81b30aee00ea0d9c5830c4a086a0a2c92d0926249a044c08d0ca605140d985b90366051400d8477011a02220d9c08d028a0bdc00d847707f2118412781b8828b006c23b808d0ca611840eb801b08ee0fe40468145194a384c07c8af9017208e20a2c25510be05140d9425587f2093e05c8e1304731cb420e88f31aee025a0fcc9f713ea))) (q (q (ReplayFast.packedGroup 6 0x1ac01d83190016032c019816d013203d416b89e48077002c33c83190196002c01d8ea505ae1fd4035816d067e25dc19c861f092e39d406b898f17aa33a43618de080d7144c005403b8632032c0058513067e05b401d806b05ae045201dc17508f6169c19f85131a96353402280110056027425881f10456088c20f84530275002e005803b01f60c6401d800700de05b416b8ca11a0a0f7c63586271535002e01d8319000e002c19f806f015a296451780ed151d02b6005803b067e01bc17e80ad021a03b45988b0108e604bc579410d85fa00ec03781cd007211cc0978c60815b0bf401d8319000e01bc5e78c010b8204bc5df403b801601bc056833f0076043452c80eb145d043618c80cb023602b4005806f05ae00ec0a4833f02ce2b745988ae907be007c0e98165166a1184086416780de02b401d816701d630020b3c00b00de046c05682d700760c64065814902ce00740e9816b08c204340758c0282d716f42bf824700de05946a283df177d059e0758bb08293002c19f806f02da03ac58d403b801601bc08d8ea5015a0b5c19c833f0632032c4d789fb101a05244c0802f0106125c2d580d7133200ec11b81bf04c102b608d8319019601bc00582d700ea1d9c30889190159054e05686108237075408d806f00160cfc0a9806f0236059c3aa8bda82cf046c03780f701e22b720a9c9af02a327bc07689808237002c19f80750ca601bc16b81490ece046c66541498ece27ea037c2d700dd02060e6814912fd00860408020822b25dc07689e481ff007c40e406f80de03fc0058319000e05b4007833f0672045448a8c2f16322a6424b80ed01ae07345bf82371bda088463441158632001c36b816c81ff1d9c18c800700fa1aa407dc00b0ece0c64003800f00fa0ce40178115092e020c1948013036606f42004013809e076c19f802f062205cc16782f302ce133c1788013066d01be03783190196002c19f80ff02da194c308809501f624544fc8b190142113207dc65302a23a2c07d8a5e82a3308c011895d136e16b44e340ff80de0bec36b81d5153227e407f8c2e80df1ab43b3807500de0bec0a98a57175e05444d6415382a63a2c2a08a4682a711942118953133a10cc083c60b1ac2041625f899e80df041c037846508c2002c19f831901961d9c03a81050eea043619c802f022a125c272833f0b560ab442386c5043e0c6a083c06f08ca002c19f802f0b560ce408a83190196125c356810d12ca26f44bf80d7132e041c0e68149939e038607084be820f139415687b880df002c03783df067e0bec0758d5b145a2b9c05d8af080df1ab436b82fb12ca26f44e7819b1a7637d408584051a66284201dc23704c9002e005803b0512002c01d806f02d103862ba86da80df00ec00582d719f2319456c8c2a8077002c01d816d0632005416b80e115363414037865313f501be16b8c3105fa0b5c00f85bd0a2a15dc6848583184601bc72b40e185ae002c01d816d01c22a64083865313f1041e16b8c2f05ae0bec07fc0bb18d10386005803b02da194c16b800b01c225741e982d71bc617ac2e685bd14bd03861e9800b007605b418c80e1002903ee2778c0481c3378c2f4858305f6308c011867700c6063472b80ff05ae27f407c8b1c807700ec1ed800b05ae03846508a9b1a0a189c63540e185ae00ec1ed800b0292327c54c8699075603742f48cff16fe160c35f810109f202c60778b1880b309dc607403b8076002c16b80f313f601ac02c818101ea332a01dc1d50076119400582d7087d00ee005803b00d601640c082d7016203d454240b185f60f6c18e85e90b0617ac09082d700d60bec6a5802300c639040cd8c688077002c17d83db063a17ac6ae85cd05ae03cc4ae89b70076066c05d8e1f13f100ee2de89c6801702c408380e101f600ec6928cb117ee347c18c8aab09c206cc2c1800b0bd2148a07dc0fb01620384083803b06322fec5e68c01059606cc2368699000a0d9452b40fb81620384083803b01f632f4695813d091a2adc2f4810b0b06115c6e240fb820e038407d81a302a503ee18c80fa82a7041c058803b07b6038418c876700fa06cc00580dd0a360ffc3d4815305ce03bc02d816b013e047c201875882d728b40ca8afe82a700bc0b982cf082606b2083c0b101c20244188816a81c302c401d810717ee041c07080b1007634945558d1f0216310469d8c7a820f02c401d810702a603cc600415382de041c0708229016200ec0a9416f81e6041e35680b1007626b435680b10076003c083415f89ea1852083c02f022a03744cb80ef01ea25fc32281cc81c302c401d80e11a4a0384058803b180202c401d80e101e61ab450b40e181c2041c058803b05f6310455580bb18f5041e35680b10076282a070c0b10076038408382fb02a7295c5d7815181762ef2083c0f301c1041623482fb020a321c05d8c4a81c302c43568151062200ec070802f062205cc058803b08c20b3c1a4834b0d5a003c08a840b092e104439d82a509fe05bc2af84e705de07340c48d710489038617d8173080a0c742f6861b139e2594215819b088902c601783191846005201dc0e1045205dc18c803b01920b4418e85eb0a9604840d9800b0162146c6598caf14f62f241ff84f702161d643b587d081630c640d9800b016209cc65c40b1863206cc729800a8077) (ReplayFast.packedGroup 6 0x38e44d8846b032a0c246f784050011069612582ae8223254c4d283891339002622286170c3a35742c68cd500120acc4cf40e983ce37bc1f2840f0e8101be0ba8079090a352c022802d00561a6a033c65300ce01bc1f9893f17ba01dc4b4895d0b76258c1e483471c261c1a033c06700dd020621d81a3030a02040ca80e881031d841b183610e4219bc3b2406780ee0fcc1978419008a025402080230b762f74709833f090a01842308573127e10ec0d280670142053c3fa880f1cda200a033c18b03c20204184843b05c20654143810100ce0e440888584850f1cf4143839485c308546de827d87921e0a0f0c97d00e207843b883570edd06964dd89c10fce26dc1e480a1068e062c3c1406f815e001c33b806f0461053e1f98e4f034a09f40a7400b801614a216fc00b0f550b76005853085b3002c29f42d78016198a16ac00b1a310b4e005892685a3002c490403d801600f2167c00b0fed0b360058a048597002c50142c980162412162c00b17e10b0e00588c08573002c49542af8016269a156c00b13210aa600589c8854f002c50342a3801624b214cc00b12450a5600588908527002c415428f801630e2145c00b19e10a260058c728503002c689427b80162fba13bc00b164509d60058ca884df002c16c426b801632aa133c00b1949099600588d884c7002c4ff425f8016343212ac00b123d094e0058d0a849f002c500424580162fb2120c00b15d908fe0058b208473002c592423380162c7a118c00b12f108a6005884c844b002c56b422380162be2110c00b1a29087e0058d0e8437002c68e420f8016329a105c00b178d07fe0058bf283f3002c5f541df8016230a0eec00b158d076e0058b5683af002c51e41d380162e220e7c00b1715071e0058b4e8387002c5c341bf80162e120dec00b16f506e60058b628367002c62841ad801631ba0cfc00b18c506660058c70832f002c63b418180162eda0bcc00b14d505de0058c7482df002c679416d80162c4a0b5c00b13e505a60058cec82cf002c64c41658016241a0b0c00b1821056e0058c3c82b3002c5d441498016301a0a0c00b186904f60058ae48277002c4dc412b801630ea08dc00b1159045600588ae821b002c4ec40ff80161fe207dc00b144d03360058aa48197002c52840c980162982061c00b153d02c60058828815f002c4af409d80162a8a04cc00b154d02260058a7880df002c00386530fee1fe44dc8611012a028401e80e1139101ae1e480c280b30f24164403f8622191a01dc67d03cd009633e89a8801f002c0038bc680170b5c005802501322a62005c09900160c6401d800702da03cc16b802501962a52005c31900760094005803f05ae0164027806b001e0bdc1518a9d08ee0012007c025063200ec003816d05ae209c007800b02fa078c0778a2480d70b5c0128a95063200ec003816d05ae0f7c012800f0016209c32782f71bb629a202cc02509c500fe01d80af004b026401f8319001600ec003816d05ae00944fc8c9f00b204f423a8d07053a03cc67c406981e2073202cc3190076001c0b683df007e0b5c01289f9193e0bf418e85eb0bd217346ae858305ca31a2012c03f05ae30bc01f83190076001c0b682d70016016467c804f122a327c0078025027a05f40f180b0804b01a4120803f063200ec003816d05ae016467c8913121e327c17e8df701ba17ac2f685e91aba09d42c18c69032205546f481b71c061a940bc828f004a10b42e34069863200fc0e6803b000e05b416b805901ea33e202cc3190076001c0b6803f00160b5c48a800f067e193c58c833906ee035c24b8b7f00b6016473a84c480b300ec0c1403f813200fc035805900de03cc034406f807e01ac16b803b0aca016603583df007e0b5c17e805908e60cfc044405985ae00ec607803b00d600641ef803f0632001c007800b003e05940e980c90b92085201fc09900d60f7c16b82fd00760c64005809d00de032418e85eb0bd2016401f862707760504636403f85ae32743eb803e80b301ac1ef82fd007601bc064831d0bde16642f485830bd6166c09082d7019a189c02c8c6718ca042c59e80650012000419f815915d5033601d8d45189d01be03583df05ae0bf4005806f019a11cc3138db701ba17ac0908b550c1e1a82066c06f00d60b5c01d88d50016013c0be8319000e003c0f1867080df01ac1ef82d7019a189c0378c64819b0b5c01d806f1935027603583df05ae00ec21e89d680df0b5c18c803b000e003c005864f11aa189c45f406b863200ec003809902d900ee0058679007601bc005867900760b5c035809d02da12dc67c409d801619e401d806f00760274035816d02d20b5c065c33f01d6289204ec00b0cf20274035816d01e600ea04ec00b0cf2032c214806b02da00ec16b82fd0356027423780fb1856007c2de80cd0afe065c123859f0ae2043421b40fb80760b5c035816d01960bf404e846f085206ac19f80ff00aa18242bf8197048e167c2b8843701f604360aa81611b52056c10785a5097503ee16b80eb15c50276214809d0865032e035816d00760b5c632833f01d62baa04ec2fd048e17b46d5812b0639026633c800a80df002c2898498807700ec005851300de3a9418c80cb006602640b682d701ba263c0198ea502ea11ec2d380ef013902b60778976813b19144bb406f83aa)) (q (ReplayFast.packedGroup 6 0x1f62035cc45188222cc4588c4b00d603e40b88b5315ce044c33f4075804201040a4814b022e0304024803b127e08540ad8189036e070403a8c9e83830db410a84f707920c240248347073e17fc29088f518a906de658842308c609620c4ccaf11be03e407e8afd0072039c3228b6682b7304c60a8c0f182e02ee1df82c10175045e012804900ee00ec49f841502b6062408b89f704e227e208bc46b032a0c24014811706da0d1c27b8397073e17fc301854b0be609cc26d8805100e265c0e68171070606d208bc1951422394c3058d61022d06261848049143228541b685c3058227f20adc9dd13be275c3998423058214b20a5c67d004102ee21180ba80eb01d47294149804210ec03dc03b00f61844472848502ea19bc10840bb89ae14b203ac2b504e5008601082af01760562010c0070cee0104010822503f203e41574021800e01040d580c1004204f41198229061205d403a800b04ee108c14b87b702e209040b686430336055416083af03b900860a480f9008205240d580c1029601d40ba82d11a960a5c3db80230c0a05a416081970c8606b401081be829703e40a041498082001c012813b059608c4005807502ea0b3c07f82970f6e05c40b582a90c860d44156403f890a23940ba824b00f200b401f804482331a243124041867e0102072c423061238f40a440418012039408c804101d2052c0ad849317ca18942c28d5d097e2ef20adc60d1789052e5d18493175d01061f98077065e01842b9855b127e056c21d8419082e384c0228041012a00b43dd80a1029e080c0d3814b032a124c1cd894a8297085446a8e6d11bd04660078007092609ea072c009087606ac06081b70232089403a822902ea308c30286110f6e052c04a80a1031200f40e280e5050a18640ee41b782ea12141258079038104660db81ab0182002408c800901770c2405d8180823319b403a8175032e0aac0f98045039202541c780a1023209820f9c197055601d40ba843b00ba01441bd8579062e1edc069823708620bca0dbc1b7159e04f41f984c0836f07cc0db800883e701e403a8158836f05d421d81b7090a092c0e0c045065e00fc1f98204836f06ac060811502b2184404a80a1032f03dc01e415b97ba001a0a6c0ed007904a600a801300490426666827903e502967468339067e125c73a823719d237b41f281f503d20292070c13503a5004e2278339067e049c0ea81c102120a3c1698925051209dc69d849708560384085866b007a0a041458e750025042619f8339032a0c242338017007a04240a68d830c1616cc21c81b719ae134c0ad81291a75056e1bd8e8d022a056c24b8d85098905361bd8e8d03be125c73a8237098a37b46c28101032e0a6c29c410988ce0c24097814c802f0a440ca830908ce005c0db85390b6a16cc08581090242178c21c862309b213ec32085db04dd070619c81270182058413284970366330c69d816702160acc107414d8482035c0ed4025804a258400a81c113b6282c0ff814d141107fe505819504c614f45078cd70b66360c4e541c1804a07040128263002a079c0ff421986162af20ffc263090a1fec3fe8127087601e40ba8d4b00de0cac197802d0056307c1fe82a50a66078c0e5854303c3153c13f839c8383098c0d2c30d028f121403c832a81070fc473b40818216040c4ca4067890a0a7a012c025002a019c074808112b2259423387dd0fb6049c21d895d067e253c19c80b3092e020c4b18e1307960d1c06b8951016e25a427b80ed12b608dc1948ded075a07d46bf872e816f12041f887c081070f9429e896907c2256421d8957034606140c98760810303a405b80831c72020423584671431020671c8195010227e40a38a18810338e40ca814d010227dc0a38a1481030f9404041478536370a041c339067e06541868e13028e020c2358467143227e44bf8a1107e20d1c059810b07961ca43d28751106e1c1a041c30d034a27e450883470796020c384831f0e0d06960a689f70cba27320a6ccd109c1051e0ca87e7136e1f944de896f0052005c24b842308ce035c4da84e90ad6057c4c340b781d21fbc04583770672125c19f8973003202dc17984c3099e03b40c28219007102de21d830d1b7a384c0d189c3030a066c3af408386460c843e04067867e009403c8015024e10ec125848502ea0114102803f8a6608ac7334025802a02bc19f823102760b3c07f833906ee125c15480e11a7600f408081030e9e0ab200ac009004a113c0fc80570029009600489a9004a00ec1314025801226a4131893f141e25845058463007e276c505826300ce00945044067832a118c2118661199e185a01fc263127e283c03b89f50c2212140ba80b7017a07046ea83531412051c1a384f7039635ec3e5400980ce00240d282db050e032c10581950612020c01f82450246147c0ac8d3b030100fe01782690416223c14a804f08760c4401f8db302e610841a4840504f61c3423383e7074e11140ff84890262185c30e8121065a388c0a681b681070894065888f052a0ddc0ac8339092e0acc12281e1007a020c0c084c50a3e34ea159c04f0622130c009428785660a1c06542b3861612141d14287867e3a941128159007a07860708180834b0024227883f03aa082c13d80cb02b2044632e8180801326b40888953034a268421182af0616) (ReplayFast.packedGroup 6 0x277433c878113ad0236187808b0fde0cf430f837d05e500b6005802d011a0754131408d800201cc38e8a0c805b002c000802d011a075416540e181ba074a046c0730e3a285a016c021005a3a9408c402d80160084016824f00020b3409685a102d500b6046800b00020b34060812d02d604ec07f837d01c2355401685850e8a35741168e5905510386080810303da0ab2046c00b022501e618a808c80df03740e7403f80f2354c01f40218e3a00aa00dc17d03c5002e0058021003601ba062c71d061e11e42e881a11205006e38e801b0e3a0cfc09b407588fa0ff2037c02100de000407586b680df0cfc00080f315910086005802100de1c7418780c100a201d41bd82f30672187c23c81a080eb03cc38e80e080df008400580f301d60004580803f16550086010800b061e0304028871d067e0cf407988dd0c3e0e0c179402788f2068432240218016000419f8021067e00aa010c0f31965002e03a800b01d6088a005c075001603ac06c81dc801701d4060805105be05d4013802108f6169c02a85770b06002c0378d55020205246f683390cad002e16f80550aee160c029803d020a00a459e80c50c9a002a082c0f702d9031607b823e8043000401040ad81b2073a03ac075067e03cc12f4075867e02b403a8679067e15fc2bb85710b0603cc0b48141035a052c6aa815502b604040838da8815b16f40624075867e0004079821e80df03ac0b64027800200cc010c0eb04710006010844f00de000403a820b030209ec23381591bfe358446240218002008200dc0d901d62b0200bc58104b6025a009c6e502121b8a000c0130002113c00b40138002006c0138195002e10ec0098091015a041431285851aba03bc16b410586120a2c233812f033d02b613b86ef02d9009e00b806f02c2004c0488167198606ca00dc001003610ec0ca8017009e01bc03a801307f60d041988027062e0512013c0a90d8a3944396840f004e00141f087a88037005c037822300de004c0778266802f006c00b8025070e0d041988e09020a045c0568024802f006c0828017092604a470480e91ba1005e00d810503ce005c01284930253127c31285850b9a03ac2de8ae6802f006c08281e701e6005c056c6ef0159005e1eb8a1113f20d1c00b4105803601bc00c808b087604140128129061a14f424182f3042a0f840708339053e0f9420784af092e068c0c284c90ec21e2c220878e826b382407487fe825301bc0f380eb15fa2bdc0a38ade824b35f42de410580de039607980ef12e503860758afa804f08140d3820103e202fa00dc06f003601bc086827500de041200bc3090216050c2704001802e113c0008027004a01d419f8493126a24dc5ec86450bf5009e19e8075004e038407280f3132e26f409a89ce81cb22746b9849701e6201a070c209004f0cf41848467004e124c09780dd01c226243f587e90c5903862338309025e124c4e24017824a014c00080e501c2050412f82d104aa005c0f1803d113a06b409a81be81c301bc03a812903060a3c070828883070c24233812f01ba076a094c30900b635cc0c1864505a6077c233812e824b0004037801b80ea01f40ca843b003500b606e80f30559006e0d1865e8003006c22780008037000400d806f0059006e03782650116037432d81b88003006c012806f00020cfc658400180de000419f8c52805b0cfc133401b80de03cc4ef842301ba262c01689c31366330c00d89d6805b01bc086830913ba079c01689d6820b00040d940e5870e04a2062c0f30281000e2478341066a38ea000c309033609240018001024901be06280e500ea10ec015c17500f206ac060802b052e01ba062c0e5018a041407981410a4e06b20adc0d9037d052e0b48e5d04a5052607582d881cb10ec01f80e5018a041419f814901d609da0a4c0c5003e041412480eb04810396062828f01ca0cfc16f414780521c6c2de4105820a031204dc37106de026a08cc0f50079045e077897e820f08b46d340c5822e041c0a4838700ea10ec062802a805b0b0402484868057121403c814702ea239466f832f061a01142d3802d0056078c1fe8c1f0a661404152821d02320e720a4c107022e0754010813b0552330c0b58d3b01ba042c156801b049d046613f81ca822f045c03c807508761d9c0374117820e0754010811381de08c2083c1d50049041602980208153118422c800480eb049c329802080d70e14262404185fe359a002c1ab0009008e07c8ad080430104010802300d6041403a81e7020e10ec054811317ca04645e6411381fa124c07c80c10072221c5698645026d02a670981ab090a01e40a3817500de2394060832f0152169c60f81e3005a0ff415285010a6607840e5407583ce01d45fa8897112a2f841a38485087601e40a3892902ea01bc70988e51c960cbc05482eb183e078c01683fd054a07c4280840d039607ec2fe851f0375041e5d5887f110203f407c80e7174a2b3c3228242820b008c010806b004a26744d5836d061201240f389ad134a108c16081330b620412035c02100460104035830d028e01d40838493045e2ef2083c0c1110e03e407e8ad3026e191401c407597ee124c5e4406b8042008c012899d0a7a26c44d681071ca5008e0a480210082052c08b8075032a01dc01d893f092601ac2de85770b0633543128023116a)))) (q (q (ReplayFast.packedGroup 6 0xb54005812b004e086c0bb842903221a942a98cd6806b000400282cd01d608e4056802d051a000400282d50016009c29d821b02ee040422c805e805b0004002802d007a00d407a821e806b00b401e8001000a036c01a802d047a0004002802d01fd00d6005802d007a0a440d5807d007100b6002800b03560004006802d0912086c14d845903461c040bb400d800a000410f806f0002001416a821f001600d40bb800d04420e0401b85cb045a0ac4048816e806f0004002821f01de08e201ac001000a03cc166402d805a000400282b905460ca2016c0050002009c0e782d500160f9c110812b02ee06440aa8d231a722b2a013c4eb1b0a0004002800b0356009c09181a302ee061403e854c804f000400282b9054608e419c80eb00d60b32002c02d0de200d4013802d000a002c33c81ab067e0fac13682bb0a9205f41f581ab030e00dc072877d03de04c201cc1ab0b6d00de1ad83670ef218843914035806a002c0138226806b002c0138005067e19e401a8071006e03c4508403780e203d461f8cf70cba31e201ac00b000a009c33c8e13067e06ac0c58037039a00d4148803919f100de00581ab004e062c00286791c260cfc01b8291007203d418382e913e900e603983470a6e1de201bc10b006e168407989e4806f27a46628125184100d62d0843e801b0644085830706da01940068584804f00b4227803501e6001401680350016009c33c803701ba265a01bc03907d6037401b403981ba263c2d08994806f2624360899a806b00b4002800b067e009c01a85fb141500d633c800b000a00b4013833f006a03645be84f116b100d619f899313ea040c33985890c0202d450483eb141e0a6c238805f1395009e0d58d73004d00b601a802d001619e401b80e101ba00e201ac005005a01d402d8d73006a00f403c809f070a03d416881e2806b001403a8d7300162274062889d00b635b4042874504ae025c0f18035040e055c10640c59ae6016c0d5809f05ce0bb41d981e2806f097c01b816880eb002c0168075018a03cc16540c5801600b403a867901e60aa409d865d02d501d6131825f0cf201d201cc1bd03b619740e34037835a19740a0402d867e001200dc30f00710016016844f000a006c4bf80370efd006e016801b000a002c01b83eb06820cc470480c501aa13c407640d581e62c52062c98312e21b044bd4037805a022c00dc005003625fc01b80f3165100de002801b165a042c429802d00622c641a380a5018a384c08f867a803700b4002800b006e0d041988e090036043421480d4821b25c4076c0f315dd0356278866b12dd00de0168005001619e4052811f06720d3400d803712fa1d4c3ef83470cf6031201bc30302f6036455f401b962e0c1c00d402d800a002c13b867902da04f432e8240800b00143788036800b0014016800b0cf203bc0b480d501ae06fa06ac6a1084206b4335814080eb05a427881ac800b00b400280d500ea03bc0758a0a81ab03bc12f4005805a02cc005803700ea19e406a80ef000a05a206ac0ef04a500de016800b01da0d041998335021a175418780b303560144179816301aa11e46a9818502ae1c8439382f1035e00dc38f40d59ad6382c06a410d805a03b42ea820506820cd40288d53006a1d8a076c0ef01d6098a01cc37507ca12bc3278061053d00b601c844f0072022c01c802d001606ac33c8e13014a047c076818500e603ac50840ed81d627e201cc02d05a6249401c864f124a0b4c06b80ed03a600f4084c33900d701ac24b403981d60b2a016c039089e00e4045802c81030f941ba85bf1bf900b601c84a1001606ac33c8e1308f20614052811f005a01cc0848103010213c45ad41098e86035c238871680e7042c1a3873e805b01cc075802c814b014474680c480e703ac4fb4039801600e40398375062a19e4086811d022501ce00580390cf20ce405280730212035c0e1410981660012039c33901663a34002829900e5001601483030796042c1a38b3d0b0a162409085550c020f441d0800505c61a12052c0a501ae06f201cc1ab00fa00e42a3829d01d605ac1548109054d00e60d5807d0166151c7098115022e00e4127411782160d1c36c84430d9d0456075816a8227193c08d82c30cba0b22086c6791d1a193c0ef81650cba0452084c19111f50296746816500e7125c0a6806b89d201aa01cc4f1033100b618389c713f200b414d84711029006e5758b1902f625da005c001003601cc0058039067e2c0201cc00101ae2dac474826b01da029401c408b87ca1742005c00b089e002c00d80730116099432780730036083c33c816702120cfc1114109868e0c1c08583cb04ca006404580d7037235542c480ed0c0200f419c84b1074a125c73a815e8017006c039800b021a00044f0801901160312082c00101ff053411c4073820a03fc00d807300023a9401e80ed020f0cfc11c40db81b6073a082c0ff0036002c000803f059903fe0ea801b067e1c740058231003603fc0608339092e187c06b82ad00a21a8425880ed011b1bd401e402d8cf227f200dc00b000200b400d826719661bc44ed401b805a0004046826b0036083c33c85a102cd006e000826b020a022c1328019003504160778222811b113c046407580da0c3c69f80750c79039623c81a103c502360168019001600044f080e5011a) (q (ReplayFast.packedGroup 6 0xa404481790192001c065829301620b746ff8d61065216cc1f38cd7013100a600081d5015e00a401980c3067e00d607580fa806700040ea80af01e600a2002c001070e0012014c001019600a4018c001000900a60008653015e00c401e833f005100c600082930162054a005c001001600b4230846b08ce3854018832f064e01b4173839114ae2ae44b284eb00d100c6000846708d60fc455c400b800200b40058461067e00c41f8821508c629fa018c0011c2a292c511832f00da03ac4ac400b8002208c060800b0b7601dc5258019001f0c341f280e90672003c24b400b800229f400582151c7224fc1858a4b14ee0f2c1a38e13016d002e0f3800114fa0f2427b830514ee0d1c0058031146e012c1b9839f0bfe148453f400b800229f453b834709ee146c21d876b191a1f2c3e383f3064a07d419f8d7f001500c6000844f12b229f4000853b14460dec53b83470a3610ec06886190506029c3e383f301d6292a016c001005a29ec21d8001018600ae03d802a805b009c00080c3089e0004531835512c1009e0008aaa801f12441bf800f01560ec2007c37f11fd001600780051d4a001400780c3007a015c07a80ca800b030c0578027000900a607b80fa804f009c06180af01620a4c07e86450079009e05780c301ce075a007c0c3001e03ec00380ef0195003e05882930186001c065800f03ae191408c400f8186001c06e80ca800b03e407d4001800a194c0078005000200b401d867d00ee384c01980291a0a34ac598834701720114013841b0e1500a60198037000a003c016803b0cfa384c03b8001127e00a45978cb91a5e02e4238804508321b42014c02d000a01dc000800f006200dc0198035127e00e405c804508360c1c01d867d1c26061401483470e4a0d9c3c3403996562c041388b34806b19f450989e1141a24fc1388a1a806700c400780010066285c07c8d24806700b4018808f006e0014007803b0cfa384c000803303d6062c01a800f000200e465c8c8309e2340201cc30701f200e40144033805a00c404783410666125415f848f006e001403b867d001e000449f817109da14440f882a1036a04c40248185056e00ca024c00f0002038a01cc00f000231f42788cb28053003c0008029194100de002800f00f600b2019c0f91a5100c6002802d00ee0fcc197803b0cfa384c01880330316105c1ac403593f6284c4df825113dd00ce002802d00ee0fcc19780611c22003c01d867d1c2600042c78329081e24644a68059128500c601f802d801e00140008007005a19dc11c402d8002003c166802d01f2087a016c00f0002041c0cb8001001e023c002800705720a8c30281f10c2207a4050402982f631aa011c03b000d003e002800f003701dc6a94017880e0862007c00f000e0012007c5130009003602884b0800b0014000800f058a003422789ae801b0014000800f001a22844528bf901fa039c07c8bdb0486191456e40138ba20c3c0f1842f049a117a007c00f0de2003c38e800d000a19e423c81a1005a004c00d8017177a2f940f28bae802f003c1878005002e0c0c01484f111062e842de857f0aee091c2c186a700c62f040c6855703c6008a00dc049179a2ecc5d18bc50852055400f85bd05820c0c01480fd0afe15dc2b885831202355c2b48da90136355200bcba7176a007c0e8401397722fdc5e484f117c1003e0098005111e024c00740138026001400681f9055e09ec14a888f009219e41be883f02b20b041818029003e16f42bf85770ae2160c6aa8101030205546ab85691b520dc403f810e802700141228307055e09ec0098005001a07e4122836d060e0abc13d888f006620fc0ac82c10b7a15dc6ab8180801b005c0028001058a113c0064017801a005c002801b111e0a543274017801a113c018800d000a003e13d883f02b20754088800e801b0004002800d058a26bc4508017067e019c09a8bcf177e2f9c2788c00802f0004002800d135e2ff41838017179e30040bd8bbe802f0004002800d007e0b12009c20b02f60602006c005067e19e40098243002e1c74045802d03b22ddc0148055001a15dc3bb858311e22eea016c9ad133a26940c789a0802f0abc02e822480270ce419f8051014a223c1578295044a37e424b84b101ee0232006c0df15a5002e20c8044800b003422780050016004c00b80010c95005e00580050002005a009c33f0025005e0d48a0c8027002c00280010ed2002c002800102a1002e006844f0026002c0028001002e03740798998802f2b245064013801a113c0098d73113a002c002800103c62034079893c802700342278001000a002c00b8012804f079c0228e1308361b3c1ad86d2802f1d5c0778a0c802700046e78b2a80170034227833f000a00040058b3101d6285a005c0050016000400b8013000a000407580d71331004e00680050016000400b80130536020c0758a1a802f37344c0817b15e5004e746800d000a000405980eb101a004c1f2832880270034002800114260f2c08581390b26160c6aa808713f50036006802d000a002c0d58001004e00f4009803500b6036c1bd80850bfa005a01ac005004e0412009c001000a002c013802d051a06ac03e8177030e06440094027805a0a34000800505aa002c01a8027039e040c02d825d02ee017c05484591b0a086a013c001000a) (ReplayFast.packedGroup 5 0xc3431e8002806f001c0178033061a0f941ba84af0ba200dc03c80990c7a003c0c2806f0346064c345403981d6000a016c02d00e900de242874080630d1c0598724805f19f40034025927e001a00ac44f0005001603b830b061a00140518044800b0c2c1738077024e00941de80050112005402287b7017a02e406580df01b233a40698131042e0d62012c05f061a01a41a380770e0e01dc02280b901961edc173813f089e033c02e8002800b0efc002802507aa01a449f8025077e0f5c035402b801a000a012c387061a00c2009c04f000500362278006800700e40018097004a0e1c006802b012100360418039005e022c709807f0006025c012836d014a0d1c17f82c108ce170c13886b30902024a001c00d019a000c043400d807217441878037011e0cfc1f980e101ba035c00680a88007016c0aa804d007217441de8d53005e0294045807f05fe0b0401b808f070e0db40418429033a177c099818d0bfe16c403b804102fe004c080822d000619d2045c039061a03bc048853d0126020c23880ed012e11e404580cd09ae061434a82350f2503b602d80ef012200e4041853d012600940768e5281df069401c40ed8c1635846ff8086805f00e41858173080e025c01788e50122020c0c2840f010e068c15e400180022932074c0011cd50396000883281c7000441a40e18002253a06ec00112a5036e000882e81b3000452240d580022a62068c00114f5033600089608197000451840c9800228b2063c001102103160008a288187000451540c18002287205ac001143d02c60008a22815f000440940ad80022a6a055c001151d02a60008950814f000453640a58002257204fc001144902760008a208137000452d40998002292a04bc00112cd024e0008968812300044ac408f80021f72046c001148102260008aae810f00044ab4085800228ba041c00112c901fe000896280fb0004540407b80022aea03cc00114b101d60008aac80e70004529406f80022922036c00114f901ae0008a5480d3000455a4065800229da031c001149d017e0008a9c80b700044aa40598002291a02bc00114bd01560008a628097000441d4049800220c201ec001103500e600080ae806f00043ed4035800220e2019c001103100a6182846b018d001e0008029000e032c01980af006a03cc0614035800200a40038033015e0cfc0008035019500ce0008029000e0014061803703ae00e414980b10066048c0844033800200cc01cc0010052001c00280c301960cfc000814d01f500de0008029000e032c00280c3067e035c07d403380660334000800501860a4c058864e8067000400280c3013a))) (q (q (ReplayFast.packedGroup 4 0x12424b40118016014402e80128017001400385d1061e38e423c800f002e02bc06380c3013e032c06483470e3a02c4709890308e21ad2004c3f3061e07dc48181fd03de02fa002c007001e079c002800900c6027c00680388013003c7098011000e00241c3803f013a002c064800d084609640014011800e005419c8005001e00641a38011077a0f2c1e4803d006608ec04d401981d601aa008c00700120014007838701d601ac01f80590132002c05b809b005201ba004c005000e01e4042844f007100160038005001200ec05640098012001402b80190045002600c80050046049c004801f00ca027c06a800707e6108c233835f09a633a402e40058022049c00482c7000e0fcc007800501b6012406180771c2a05c4709841703e21cb40f480f7014201c2002c011024e00241638019001e384c00383f300ee15cc70a8e11068e014c01a80770d9a10640c5827d000900d603b83f30b1e053c20c8e6d00090046163800707e6049c0078085009600d400880031c26385420b872d01ee025405080aa803300fc00340118ca601e2007c00707ca17440268053006e001c18683e506ea12bc0338339053e018409a81a30102003c00c830d07ca0dd4257829f00c20ce42dd806702ba106424b800f030a143400886870426010a026c00707ca) (ReplayFast.packedGroup 3 0x6c03d400581e6009401e803300060e1c000c0010c8a1e52001c009000a00b4001802f00e6031400386f100710026001802f000e002400a4003800a002c016800d00061bc4003400d800a002c01380c5000e007438e80d1014e074402a400b8016001c378801b0012000a005c00b001a030a005c00b001a0322005c00b010a003600380f90029002e1df836d000e00141a083350666079c0068003008e03e4073809f0182148406785ff02020102004c0f301f202d2002c007001e00142e8800b0022002400385d108f2005c00383f3061e0ce4709838d05e610bc07480130e3a113c0d08185120600c4019401381b6)) (q (ReplayFast.packedGroup 2 0x1433b8002800b001c000838700410006000800301c6039407e80e7039a1914046400181e60e1c0018005001200cc01e80008013001c0238003005e02e44f88077008a384c004806d00ca02ec00d807c8013106c238841903610016003800301e6011c0028215013600bc4f8806900be0db416082ff0b86) (ReplayFast.packedGroup 1 0x1833f0056001c0008027005a1c740688055003e16f42bf8e1d014d000600380150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24434 : (runProg 6 (evenMask 217) (s24434,get4 s24434 0) p24434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u116 (R u114 (R u98 Z2570 98) 114) 116)
  have u118 := (R u116 (R u114 (R u98 Z2579 98) 114) 116)
  have u122 := (R u116 (R u114 (R u98 Z2581 98) 114) 116)
  have u82 := (R u116 (R u114 (R u98 Z2583 98) 114) 116)
  have good : Claims4 f s24434 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6082,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1388 91),Z7011,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2486 u108 108),(R Z7486 u118 118),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3754⟩,⟨⟨(R u1 Z411 1),(R Z6296 u82 82),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1591 91),(R Z7116 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2902 116),(R (R Z7624 u85 85) u118 118),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z4242⟩,⟨⟨Z724,Z6529,Z724,Z724⟩,⟨(R u37 Z1970 37),Z7236,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3241,Z7789,Z3241,Z3241⟩,(R Z4855 u8 8)⟩,⟨⟨Z1135,Z6915,Z1135,Z1135⟩,⟨(R u101 Z2317 101),Z7368,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3380,(R Z5463 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6122 u71 71),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1425 91),(R (R Z7039 u71 71) u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2700,(R Z7516 u82 82),Z2700,Z2700⟩,Z3833⟩,⟨⟨(R u91 Z546 91),Z6342,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1635,(R Z7147 u71 71),Z1635,Z1635⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7658,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4442⟩,⟨⟨(R Z774 u71 71),Z6608,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z2046,Z7267,Z2046,Z2046⟩,⟨Z3267,Z7835,Z3267,Z3267⟩,(R Z4952 u22 22)⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z6934,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2404,(R (R Z7398 u82 82) u85 85),Z2404,Z2404⟩,Z3508,Z5538⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z6174,(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨Z1500,(R (R Z7065 u71 71) u118 118),Z1500,Z1500⟩,⟨Z2824,(R (R Z7554 u82 82) u118 118),Z2824,Z2824⟩,Z3883⟩,⟨⟨Z618,(R Z6418 u85 85),Z618,Z618⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7176,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z3132 121),Z7687,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4670⟩,⟨⟨Z812,(R Z6680 u118 118),Z812,Z812⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),Z7299,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,Z3294,(R Z5215 u22 22)⟩,⟨⟨Z1242,(R Z6958 u82 82),Z1242,Z1242⟩,⟨Z2437,(R Z7422 u85 85),Z2437,Z2437⟩,Z3575,Z5819⟩⟩,⟨⟨⟨(R Z322 u8 8),Z6246,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1549 u78 78),(R (R Z7087 u71 71) u82 82),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2859,(R Z7586 u85 85),Z2859,Z2859⟩,Z4078⟩,⟨⟨(R u14 Z677 14),(R Z6482 u118 118),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u37 Z1881 37),(R Z7204 u82 82),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z3180,(R Z7724 u118 118),Z3180,Z3180⟩,(R Z4795 u8 8)⟩,⟨⟨(R u27 Z945 27),(R Z6895 u71 71),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7334,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,Z3313,(R Z5424 u22 22)⟩,⟨⟨Z1324,Z6980,Z1324,Z1324⟩,⟨(R u44 Z2454 44),Z7455,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3663,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6093,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1392 91),Z7022,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u116 Z2627 116),(R (R Z7495 u82 82) u85 85),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3763⟩,⟨⟨(R u65 Z447 65),Z6313,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1598 91),(R Z7122 u71 71),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2909 u118 118),(R Z7632 u85 85),(R Z2909 u118 118),(R Z2909 u118 118)⟩,Z4286⟩,⟨⟨Z732,Z6578,Z732,Z732⟩,⟨(R u37 Z1974 37),Z7242,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3251,Z7796,Z3251,Z3251⟩,(R Z4879 u8 8)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6919 u85 85),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u14 Z2339 14),(R Z7374 u118 118),(R u14 Z2339 14),(R u14 Z2339 14)⟩,Z3386,(R Z5487 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6138 u71 71),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1429 91),(R Z7047 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2710 37),(R Z7531 u82 82),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3860⟩,⟨⟨(R u91 Z555 91),(R Z6366 u82 82),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1644,(R Z7158 u71 71),Z1644,Z1644⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7664 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4538⟩,⟨⟨(R u14 Z780 14),Z6621,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R (R Z2059 u100 100) u102 102),(R Z7280 u118 118),(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨Z3271,Z7842,Z3271,Z3271⟩,Z5029⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z6940,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2415,(R Z7403 u82 82),Z2415,Z2415⟩,Z3517,Z5568⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6190,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u14 Z1506 14),(R (R Z7069 u71 71) u85 85),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2831,(R (R Z7564 u82 82) u118 118),Z2831,Z2831⟩,(R (R Z3990 u8 8) u22 22)⟩,⟨⟨(R u14 Z628 14),(R Z6442 u85 85),(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u36 Z1773 36),Z7182,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z3142 121),(R Z7702 u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4722⟩,⟨⟨Z823,(R Z6706 u118 118),Z823,Z823⟩,⟨Z2207,Z7305,Z2207,Z2207⟩,Z3299,Z5224⟩,⟨⟨Z1250,(R Z6963 u85 85),Z1250,Z1250⟩,⟨(R u44 Z2441 44),Z7428,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3595,Z5832⟩⟩,⟨⟨⟨(R u68 Z390 68),Z6260,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1553,(R (R Z7098 u71 71) u85 85),Z1553,Z1553⟩,⟨Z2867,(R (R Z7602 u85 85) u118 118),Z2867,Z2867⟩,Z4107⟩,⟨⟨(R u14 Z681 14),Z6488,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u101 Z1896 101),(R Z7213 u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z3194,(R Z7731 u118 118),Z3194,Z3194⟩,(R (R Z4806 u8 8) u22 22)⟩,⟨⟨(R u91 Z980 91),(R Z6900 u71 71),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R Z2246 u42 42) 44),(R Z7340 u118 118),(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,Z3317,(R Z5430 u22 22)⟩,⟨⟨(R (R Z1357 u82 82) u122 122),Z6986,(R (R Z1357 u82 82) u122 122),(R (R Z1357 u82 82) u122 122)⟩,⟨Z2465,Z7460,Z2465,Z2465⟩,Z3689,(R Z6050 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6102 u71 71),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1398 27),(R Z7028 u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u116 (R u114 Z2675 114) 116),(R Z7504 u82 82),(R u116 (R u114 Z2675 114) 116),(R u116 (R u114 Z2675 114) 116)⟩,Z3816⟩,⟨⟨(R u106 Z489 106),Z6320,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1620,(R Z7127 u71 71),Z1620,Z1620⟩,⟨(R u121 Z2940 121),Z7638,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4342 u22 22)⟩,⟨⟨Z751,(R Z6590 u118 118),Z751,Z751⟩,⟨(R u101 Z1995 101),Z7247,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3258,Z7807,Z3258,Z3258⟩,(R Z4887 u8 8)⟩,⟨⟨Z1151,Z6924,Z1151,Z1151⟩,⟨(R (R Z2379 u78 78) u102 102),(R Z7385 u118 118),(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,Z3465,(R Z5503 u22 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6152 u71 71),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1470,(R Z7052 u71 71),Z1470,Z1470⟩,⟨(R (R (R Z2748 u85 85) u113 113) u118 118),(R Z7537 u82 82),(R (R (R Z2748 u85 85) u113 113) u118 118),(R (R (R Z2748 u85 85) u113 113) u118 118)⟩,Z3868⟩,⟨⟨Z565,(R (R Z6390 u82 82) u118 118),Z565,Z565⟩,⟨Z1649,(R (R Z7164 u71 71) u118 118),Z1649,Z1649⟩,⟨(R Z3074 u52 52),(R Z7675 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4622⟩,⟨⟨Z787,Z6628,Z787,Z787⟩,⟨(R u121 (R u106 Z2093 106) 121),(R Z7290 u118 118),(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,⟨Z3277,(R Z7852 u118 118),Z3277,Z3277⟩,Z5038⟩,⟨⟨Z1210,Z6945,Z1210,Z1210⟩,⟨Z2429,(R Z7409 u82 82),Z2429,Z2429⟩,Z3525,Z5634⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6214,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u14 Z1516 14),(R Z7074 u71 71),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2850,(R Z7570 u85 85),Z2850,Z2850⟩,(R Z4018 u8 8)⟩,⟨⟨(R Z668 u78 78),Z6452,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7189 u85 85),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z3155,Z7707,Z3155,Z3155⟩,(R Z4747 u8 8)⟩,⟨⟨(R Z829 u78 78),(R Z6885 u71 71),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z2220 u108 108),(R Z7314 u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3303,Z5285⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z6969 u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2445,Z7433,Z2445,Z2445⟩,Z3614,Z5849⟩⟩,⟨⟨⟨Z394,Z6270,Z394,Z394⟩,⟨(R u27 Z1560 27),(R (R Z7105 u71 71) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2874,(R Z7607 u85 85),Z2874,Z2874⟩,Z4190⟩,⟨⟨(R u14 Z685 14),Z6501,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u101 Z1903 101),(R (R Z7224 u85 85) u118 118),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z3209 u118 118) u122 122),(R Z7773 u118 118),(R (R Z3209 u118 118) u122 122),(R (R Z3209 u118 118) u122 122)⟩,(R (R Z4812 u8 8) u22 22)⟩,⟨⟨(R u116 (R u68 Z1025 68) 116),(R Z6904 u85 85),(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u37 Z2285 37),Z7345,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3326,(R Z5436 u22 22)⟩,⟨⟨(R u91 Z1379 91),Z6991,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2475,Z7466,Z2475,Z2475⟩,Z3725,Z6065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6110 u71 71),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1421 91),(R Z7035 u118 118),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u116 (R u114 Z2686 114) 116),(R Z7510 u82 82),(R u116 (R u114 Z2686 114) 116),(R u116 (R u114 Z2686 114) 116)⟩,Z3823⟩,⟨⟨Z512,Z6329,Z512,Z512⟩,⟨Z1625,(R (R Z7142 u71 71) u118 118),Z1625,Z1625⟩,⟨(R u57 Z2947 57),Z7652,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4374⟩,⟨⟨Z760,Z6596,Z760,Z760⟩,⟨Z2011,(R Z7262 u118 118),Z2011,Z2011⟩,⟨Z3263,(R Z7815 u118 118),Z3263,Z3263⟩,(R Z4900 u8 8)⟩,⟨⟨Z1162,Z6930,Z1162,Z1162⟩,⟨Z2392,Z7390,Z2392,Z2392⟩,Z3475,(R Z5508 u22 22)⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z6162 u71 71),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1489,(R Z7057 u71 71),Z1489,Z1489⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R Z7543 u82 82) u118 118),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,Z3876⟩,⟨⟨(R u68 Z602 68),(R Z6398 u82 82),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1653,(R (R Z7171 u71 71) u118 118),Z1653,Z1653⟩,⟨(R u57 Z3106 57),Z7680,(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4657⟩,⟨⟨(R Z802 u8 8),Z6666,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u106 (R u98 Z2148 98) 106),(R Z7294 u85 85),(R u106 (R u98 Z2148 98) 106),(R u106 (R u98 Z2148 98) 106)⟩,Z3288,Z5197⟩,⟨⟨(R (R Z1227 u8 8) u22 22),(R Z6951 u82 82),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2433,(R Z7417 u85 85),Z2433,Z2433⟩,Z3551,Z5749⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z6234,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1535,(R Z7080 u71 71),Z1535,Z1535⟩,⟨Z2855,(R Z7579 u85 85),Z2855,Z2855⟩,(R Z4042 u8 8)⟩,⟨⟨(R u14 Z673 14),Z6464,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),Z7196,(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52)⟩,⟨Z3173,Z7718,Z3173,Z3173⟩,(R Z4776 u8 8)⟩,⟨⟨(R (R Z906 u22 22) u50 50),(R Z6889 u71 71),(R (R Z906 u22 22) u50 50),(R (R Z906 u22 22) u50 50)⟩,⟨(R u44 Z2229 44),(R Z7326 u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3308,Z5294⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6974,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2449,(R Z7441 u118 118),Z2449,Z2449⟩,Z3644,Z5872⟩⟩,⟨⟨⟨(R u68 Z398 68),(R Z6284 u118 118),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u91 Z1584 91),(R Z7110 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2891 116),(R Z7618 u85 85),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z4210⟩,⟨⟨(R u14 Z689 14),Z6510,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u37 Z1960 37),Z7230,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z3233,(R Z7784 u118 118),Z3233,Z3233⟩,(R Z4823 u8 8)⟩,⟨⟨(R Z1063 u22 22),Z6909,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z2310 101),Z7351,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3373,(R Z5456 u22 22)⟩,⟨⟨(R u91 Z1383 91),(R Z7006 u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2482 u108 108),Z7477,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3746,Z6072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6084,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z1389 91),(R Z7013 u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2487 u108 108),Z7488,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3755⟩,⟨⟨(R u65 Z434 65),(R Z6298 u85 85),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1592 91),(R Z7117 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2903 116),(R Z7625 u85 85),(R u116 Z2903 116),(R u116 Z2903 116)⟩,Z4246⟩,⟨⟨Z726,Z6531,Z726,Z726⟩,⟨(R u37 Z1971 37),Z7237,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3245,Z7790,Z3245,Z3245⟩,(R Z4856 u8 8)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z6916,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2320 101),Z7369,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3382,(R Z5481 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z6124 u71 71),Z88,Z88⟩,⟨(R u91 Z1426 91),(R Z7041 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2703 37),(R Z7517 u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3841⟩,⟨⟨(R u91 Z548 91),Z6343,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1640,(R (R Z7149 u71 71) u118 118),Z1640,Z1640⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7659,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4486⟩,⟨⟨(R Z775 u71 71),Z6612,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z2047,(R Z7269 u118 118),Z2047,Z2047⟩,⟨Z3268,Z7836,Z3268,Z3268⟩,(R Z4955 u22 22)⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z6935,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2406,(R Z7399 u82 82),Z2406,Z2406⟩,Z3509,Z5540⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),(R Z6178 u82 82),(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨Z1501,(R Z7066 u71 71),Z1501,Z1501⟩,⟨Z2827,(R Z7555 u82 82),Z2827,Z2827⟩,Z3891⟩,⟨⟨(R u14 Z619 14),(R Z6420 u85 85),(R u14 Z619 14),(R u14 Z619 14)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7177,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z3136 121),Z7697,(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4710⟩,⟨⟨Z820,Z6684,Z820,Z820⟩,⟨Z2170,Z7301,Z2170,Z2170⟩,Z3296,(R Z5218 u22 22)⟩,⟨⟨Z1243,(R Z6959 u85 85),Z1243,Z1243⟩,⟨Z2438,Z7423,Z2438,Z2438⟩,Z3578,Z5820⟩⟩,⟨⟨⟨(R Z323 u8 8),Z6248,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1550 u78 78),(R (R Z7089 u71 71) u82 82),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2861,(R Z7597 u85 85),Z2861,Z2861⟩,Z4090⟩,⟨⟨(R u14 Z678 14),(R Z6484 u118 118),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u37 Z1885 37),(R Z7206 u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3181,Z7725,Z3181,Z3181⟩,(R (R Z4799 u8 8) u22 22)⟩,⟨⟨(R u91 Z964 91),(R Z6896 u71 71),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 (R u36 Z2241 36) 44),Z7335,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3314,(R Z5427 u22 22)⟩,⟨⟨Z1330,Z6981,Z1330,Z1330⟩,⟨Z2455,Z7456,Z2455,Z2455⟩,Z3666,Z6042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6094,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1393 91),(R Z7024 u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u116 Z2630 116),(R (R (R Z7498 u82 82) u85 85) u118 118),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3810⟩,⟨⟨(R u65 Z450 65),Z6314,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1603,(R Z7123 u71 71),Z1603,Z1603⟩,⟨(R u57 Z2929 57),Z7634,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4314 u22 22)⟩,⟨⟨Z733,Z6582,Z733,Z733⟩,⟨(R u101 Z1985 101),Z7243,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z3252,Z7803,Z3252,Z3252⟩,(R Z4880 u8 8)⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6920,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R Z2350 u38 38) u42 42),Z7375,(R (R Z2350 u38 38) u42 42),(R (R Z2350 u38 38) u42 42)⟩,Z3388,(R Z5489 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6140 u71 71),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1430 91),(R Z7048 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2716 37),(R Z7533 u82 82),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3861⟩,⟨⟨(R u91 Z557 91),(R Z6368 u82 82),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1646,(R (R Z7160 u71 71) u118 118),Z1646,Z1646⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7665,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4542⟩,⟨⟨(R u14 Z781 14),Z6622,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R (R Z2060 u100 100) u102 102),Z7281,(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨Z3273,(R Z7846 u118 118),Z3273,Z3273⟩,Z5032⟩,⟨⟨Z1201,Z6941,Z1201,Z1201⟩,⟨Z2417,(R Z7405 u82 82),Z2417,Z2417⟩,Z3519,Z5569⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6202,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1507,(R Z7070 u71 71),Z1507,Z1507⟩,⟨Z2836,(R (R Z7565 u82 82) u118 118),Z2836,Z2836⟩,(R Z3994 u8 8)⟩,⟨⟨Z631,(R Z6443 u85 85),Z631,Z631⟩,⟨Z1791,Z7186,Z1791,Z1791⟩,⟨(R u121 Z3143 121),Z7703,(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4726⟩,⟨⟨(R Z825 u78 78),(R Z6708 u118 118),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2214,(R Z7308 u82 82),Z2214,Z2214⟩,Z3300,Z5228⟩,⟨⟨Z1252,(R Z6965 u85 85),Z1252,Z1252⟩,⟨(R u44 Z2442 44),Z7429,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3596,Z5834⟩⟩,⟨⟨⟨(R u68 Z391 68),Z6262,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u27 Z1554 27),(R (R Z7099 u71 71) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2868,(R Z7603 u85 85),Z2868,Z2868⟩,Z4110⟩,⟨⟨(R u14 Z682 14),Z6490,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u101 Z1897 101),(R Z7218 u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z3200,Z7732,Z3200,Z3200⟩,(R (R Z4809 u8 8) u22 22)⟩,⟨⟨Z989,Z6901,Z989,Z989⟩,⟨Z2276,Z7341,Z2276,Z2276⟩,Z3319,(R Z5431 u22 22)⟩,⟨⟨(R (R Z1358 u82 82) u122 122),Z6987,(R (R Z1358 u82 82) u122 122),(R (R Z1358 u82 82) u122 122)⟩,⟨Z2469,Z7462,Z2469,Z2469⟩,Z3690,(R Z6052 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6104 u71 71),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1399 27),Z7029,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u116 (R u114 Z2677 114) 116),(R Z7506 u82 82),(R u116 (R u114 Z2677 114) 116),(R u116 (R u114 Z2677 114) 116)⟩,Z3817⟩,⟨⟨(R u106 Z495 106),Z6325,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1621,(R Z7137 u71 71),Z1621,Z1621⟩,⟨(R u121 Z2941 121),(R Z7640 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4353 u22 22)⟩,⟨⟨Z753,(R Z6591 u118 118),Z753,Z753⟩,⟨(R u101 Z1996 101),Z7257,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3259,(R Z7809 u118 118),Z3259,Z3259⟩,(R Z4888 u8 8)⟩,⟨⟨Z1152,Z6926,Z1152,Z1152⟩,⟨Z2382,Z7386,Z2382,Z2382⟩,Z3469,(R Z5504 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6158 u71 71) u118 118),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1476,(R Z7053 u71 71),Z1476,Z1476⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),(R Z7538 u82 82),(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,Z3873⟩,⟨⟨(R u44 Z578 44),(R (R Z6392 u82 82) u118 118),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1650,(R Z7165 u71 71),Z1650,Z1650⟩,⟨(R u116 Z3096 116),Z7676,(R u116 Z3096 116),(R u116 Z3096 116)⟩,Z4633⟩,⟨⟨(R u14 Z789 14),Z6654,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u121 (R u106 Z2096 106) 121),(R Z7291 u118 118),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,Z3279,Z5039⟩,⟨⟨Z1219,(R Z6947 u82 82),Z1219,Z1219⟩,⟨Z2430,(R Z7411 u85 85),Z2430,Z2430⟩,Z3545,Z5647⟩⟩,⟨⟨⟨Z247,(R Z6222 u118 118),Z247,Z247⟩,⟨(R Z1522 u22 22),(R Z7076 u71 71),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2851,(R Z7572 u85 85),Z2851,Z2851⟩,(R Z4022 u8 8)⟩,⟨⟨(R Z669 u78 78),Z6458,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7190,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z3158,(R Z7709 u118 118),Z3158,Z3158⟩,(R Z4748 u8 8)⟩,⟨⟨Z830,(R Z6886 u71 71),Z830,Z830⟩,⟨(R Z2221 u108 108),(R (R Z7317 u82 82) u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3305,Z5287⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R Z6970 u85 85),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2446 44),Z7436,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3616,Z5869⟩⟩,⟨⟨⟨Z395,Z6272,Z395,Z395⟩,⟨(R u27 Z1565 27),(R (R Z7106 u71 71) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2875,(R (R Z7609 u85 85) u118 118),Z2875,Z2875⟩,(R Z4194 u22 22)⟩,⟨⟨(R u14 Z686 14),Z6502,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z7225 u85 85),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R (R Z3210 u118 118) u122 122),Z7774,(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩,(R Z4815 u8 8)⟩,⟨⟨(R u116 Z1033 116),Z6905,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z2291 37),Z7347,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3327,(R Z5440 u22 22)⟩,⟨⟨(R u91 Z1380 91),Z7001,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2476,Z7467,Z2476,Z2476⟩,Z3727,Z6066⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z6112 u71 71),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u91 Z1422 91),Z7036,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u116 (R u114 Z2688 114) 116),(R Z7511 u82 82),(R u116 (R u114 Z2688 114) 116),(R u116 (R u114 Z2688 114) 116)⟩,Z3824⟩,⟨⟨(R u27 Z524 27),Z6330,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1626,(R Z7143 u71 71),Z1626,Z1626⟩,⟨(R u57 Z2950 57),Z7654,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4394⟩,⟨⟨Z763,Z6598,Z763,Z763⟩,⟨(R u36 Z2028 36),Z7263,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z3264,(R Z7816 u118 118),Z3264,Z3264⟩,(R Z4902 u8 8)⟩,⟨⟨Z1164,Z6931,Z1164,Z1164⟩,⟨Z2398,(R Z7395 u118 118),Z2398,Z2398⟩,Z3489,Z5517⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z6164 u71 71),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1494 u85 85),(R Z7059 u71 71),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2806,(R Z7544 u82 82),Z2806,Z2806⟩,Z3880⟩,⟨⟨(R u68 Z605 68),(R Z6402 u85 85),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1656,(R Z7172 u71 71),Z1656,Z1656⟩,⟨(R u57 Z3112 57),Z7681,(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4659⟩,⟨⟨Z808,Z6667,Z808,Z808⟩,⟨(R u106 Z2150 106),Z7295,(R u106 Z2150 106),(R u106 Z2150 106)⟩,Z3291,Z5204⟩,⟨⟨Z1231,(R Z6954 u82 82),Z1231,Z1231⟩,⟨Z2434,(R Z7418 u85 85),Z2434,Z2434⟩,Z3564,Z5750⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),Z6236,(R (R (R Z298 u66 66) u78 78) u102 102),(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨Z1537,(R Z7081 u71 71),Z1537,Z1537⟩,⟨Z2856,(R Z7580 u85 85),Z2856,Z2856⟩,(R Z4046 u8 8)⟩,⟨⟨(R u14 Z674 14),Z6470,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u37 Z1878 37),(R Z7199 u118 118),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z3174,(R Z7720 u118 118),Z3174,Z3174⟩,(R Z4782 u8 8)⟩,⟨⟨(R (R Z908 u22 22) u50 50),(R Z6890 u71 71),(R (R Z908 u22 22) u50 50),(R (R Z908 u22 22) u50 50)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7327 u85 85),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,Z3309,(R Z5319 u22 22)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z6976,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2450,Z7442,Z2450,Z2450⟩,Z3654,(R Z6030 u71 71)⟩⟩,⟨⟨⟨Z399,Z6286,Z399,Z399⟩,⟨(R u91 Z1585 91),(R Z7112 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2892 116),(R (R Z7620 u85 85) u118 118),(R u116 Z2892 116),(R u116 Z2892 116)⟩,Z4222⟩,⟨⟨(R u14 Z690 14),Z6516,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u37 Z1961 37),Z7232,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z3234,Z7785,Z3234,Z3234⟩,(R Z4825 u8 8)⟩,⟨⟨(R Z1065 u22 22),Z6911,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z2311 101),Z7362,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3375,(R Z5460 u22 22)⟩,⟨⟨(R u91 Z1384 91),Z7007,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2483 u108 108),(R Z7480 u118 118),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3747,Z6078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6090 u118 118),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1390 91),Z7014,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2594,(R (R Z7492 u82 82) u85 85),Z2594,Z2594⟩,Z3756⟩,⟨⟨(R u65 Z437 65),Z6302,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1596 91),(R Z7119 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2904 116),(R (R Z7630 u85 85) u118 118),(R u116 Z2904 116),(R u116 Z2904 116)⟩,Z4250⟩,⟨⟨Z728,Z6570,Z728,Z728⟩,⟨(R u37 Z1972 37),Z7239,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3246,(R Z7794 u118 118),Z3246,Z3246⟩,(R Z4858 u8 8)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6917,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2322 101),Z7371,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3384,(R Z5484 u22 22)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6134 u71 71),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1427 91),(R Z7044 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2706 37),(R (R Z7519 u82 82) u118 118),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3854⟩,⟨⟨(R u91 Z550 91),Z6344,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1641,(R Z7150 u71 71),Z1641,Z1641⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7661,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4522⟩,⟨⟨(R Z776 u71 71),(R Z6618 u118 118),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z2057,Z7270,Z2057,Z2057⟩,⟨Z3269,(R Z7840 u118 118),Z3269,Z3269⟩,(R Z4958 u22 22)⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z6937,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2407,(R Z7400 u82 82),Z2407,Z2407⟩,Z3510,Z5559⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),(R Z6182 u85 85),(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,⟨(R u14 Z1503 14),(R Z7067 u71 71),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2829,(R (R Z7558 u82 82) u118 118),Z2829,Z2829⟩,(R Z3974 u8 8)⟩,⟨⟨(R u14 Z621 14),(R (R Z6438 u85 85) u118 118),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7179,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z3137 121),Z7699,(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4711⟩,⟨⟨Z821,(R Z6702 u118 118),Z821,Z821⟩,⟨(R u44 Z2171 44),Z7302,(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z3297,(R Z5219 u22 22)⟩,⟨⟨Z1248,(R Z6960 u85 85),Z1248,Z1248⟩,⟨Z2439,Z7425,Z2439,Z2439⟩,Z3591,Z5821⟩⟩,⟨⟨⟨(R Z324 u8 8),Z6252,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1551 u78 78),(R (R Z7090 u71 71) u82 82),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2862,(R Z7599 u85 85),Z2862,Z2862⟩,Z4094⟩,⟨⟨(R u14 Z679 14),Z6485,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7207 u82 82),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z3187,Z7726,Z3187,Z3187⟩,(R (R Z4802 u8 8) u22 22)⟩,⟨⟨(R u91 Z970 91),(R (R Z6898 u71 71) u118 118),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z2242 44),Z7337,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3315,(R Z5428 u22 22)⟩,⟨⟨Z1345,Z6983,Z1345,Z1345⟩,⟨Z2463,(R Z7458 u118 118),Z2463,Z2463⟩,Z3668,(R Z6046 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6096,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1395 27),Z7025,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2646 u113 113),(R (R Z7499 u82 82) u85 85),(R Z2646 u113 113),(R Z2646 u113 113)⟩,Z3811⟩,⟨⟨Z455,Z6316,Z455,Z455⟩,⟨Z1606,(R (R Z7125 u71 71) u118 118),Z1606,Z1606⟩,⟨(R u121 Z2935 121),Z7635,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4318 u22 22)⟩,⟨⟨Z739,Z6584,Z739,Z739⟩,⟨(R u101 Z1986 101),(R Z7245 u118 118),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z3253,(R Z7805 u118 118),Z3253,Z3253⟩,(R Z4884 u8 8)⟩,⟨⟨Z1148,Z6921,Z1148,Z1148⟩,⟨(R u106 Z2356 106),Z7376,(R u106 Z2356 106),(R u106 Z2356 106)⟩,Z3390,(R Z5490 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z6146 u71 71),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1447,(R (R Z7050 u71 71) u118 118),Z1447,Z1447⟩,⟨(R u37 Z2720 37),(R Z7534 u82 82),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3863⟩,⟨⟨(R u91 Z558 91),(R Z6370 u82 82),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1647,(R Z7161 u71 71),Z1647,Z1647⟩,⟨Z3052,Z7666,Z3052,Z3052⟩,Z4546⟩,⟨⟨Z783,Z6624,Z783,Z783⟩,⟨(R Z2061 u102 102),(R Z7284 u118 118),(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z3274,(R Z7847 u118 118),Z3274,Z3274⟩,Z5033⟩,⟨⟨Z1206,(R Z6943 u118 118),Z1206,Z1206⟩,⟨Z2418,(R Z7406 u82 82),Z2418,Z2418⟩,Z3521,Z5581⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z6204,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u14 Z1510 14),(R Z7071 u71 71),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2837,(R Z7567 u85 85),Z2837,Z2837⟩,(R Z4002 u8 8)⟩,⟨⟨(R Z665 u78 78),(R Z6446 u85 85),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7187,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u121 Z3144 121),Z7704,(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4730⟩,⟨⟨(R Z826 u78 78),Z6712,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z2217 u108 108),(R Z7311 u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3301,Z5231⟩,⟨⟨Z1253,(R Z6966 u85 85),Z1253,Z1253⟩,⟨Z2443,(R Z7431 u118 118),Z2443,Z2443⟩,Z3602,Z5847⟩⟩,⟨⟨⟨(R u68 Z392 68),Z6264,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u27 Z1558 27),(R (R Z7101 u71 71) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2869,(R Z7604 u85 85),Z2869,Z2869⟩,Z4114⟩,⟨⟨(R u14 Z683 14),Z6492,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u101 Z1901 101),(R Z7219 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z3205 u118 118) u122 122),Z7770,(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩,(R (R Z4810 u8 8) u22 22)⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z6902,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u37 Z2278 37),Z7342,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3321,(R Z5432 u22 22)⟩,⟨⟨(R u27 Z1377 27),(R Z6989 u118 118),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2470,Z7463,Z2470,Z2470⟩,Z3694,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6106 u71 71),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1400 27),Z7030,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u116 Z2680 116),(R Z7507 u82 82),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3818⟩,⟨⟨(R u106 Z501 106),Z6326,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1622,(R Z7139 u71 71),Z1622,Z1622⟩,⟨(R u121 Z2944 121),Z7641,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4354 u22 22)⟩,⟨⟨Z754,(R Z6592 u118 118),Z754,Z754⟩,⟨(R u101 Z1998 101),Z7259,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z3260,Z7810,Z3260,Z3260⟩,(R Z4898 u8 8)⟩,⟨⟨Z1158,Z6927,Z1158,Z1158⟩,⟨Z2388,Z7387,Z2388,Z2388⟩,Z3470,(R Z5506 u22 22)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z6160 u71 71) u118 118),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1477,(R (R Z7054 u71 71) u82 82),Z1477,Z1477⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7540 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3874⟩,⟨⟨(R u68 Z593 68),(R Z6393 u82 82),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1651,(R Z7166 u71 71),Z1651,Z1651⟩,⟨(R (R Z3101 u108 108) u122 122),Z7677,(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩,Z4634⟩,⟨⟨(R u14 Z793 14),(R Z6662 u118 118),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u121 (R u106 Z2100 106) 121),Z7292,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩,Z3282,Z5051⟩,⟨⟨(R (R Z1224 u8 8) u22 22),(R Z6948 u82 82),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2431,(R Z7414 u85 85),Z2431,Z2431⟩,Z3546,Z5747⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z6224 u118 118),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1528,(R Z7077 u71 71),Z1528,Z1528⟩,⟨Z2853,(R (R Z7575 u85 85) u118 118),Z2853,Z2853⟩,(R Z4034 u8 8)⟩,⟨⟨Z670,Z6460,Z670,Z670⟩,⟨(R Z1817 u97 97),Z7193,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z3166,Z7710,Z3166,Z3166⟩,(R Z4771 u8 8)⟩,⟨⟨(R u1 Z836 1),(R (R Z6887 u71 71) u82 82),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z2222,(R Z7323 u85 85),Z2222,Z2222⟩,Z3306,Z5288⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z6971,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2447 44),Z7438,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3620,Z5870⟩⟩,⟨⟨⟨(R u68 Z396 68),Z6274,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R u27 Z1572 27),(R Z7107 u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2879,(R Z7610 u85 85),Z2879,Z2879⟩,Z4198⟩,⟨⟨(R u14 Z687 14),Z6503,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1958,Z7227,Z1958,Z1958⟩,⟨Z3211,Z7775,Z3211,Z3211⟩,(R Z4819 u8 8)⟩,⟨⟨(R u116 (R u68 Z1034 68) 116),Z6906,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u101 Z2304 101),Z7348,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3341,(R Z5443 u22 22)⟩,⟨⟨(R u91 Z1381 91),Z7003,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2477,Z7474,Z2477,Z2477⟩,Z3742,Z6068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6114 u71 71) u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1423 91),(R Z7037 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u116 Z2691 116),(R Z7513 u82 82),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3825⟩,⟨⟨(R u91 Z541 91),(R Z6338 u118 118),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1628,(R Z7144 u71 71),Z1628,Z1628⟩,⟨(R u57 Z2953 57),Z7655,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4406⟩,⟨⟨(R Z771 u71 71),Z6600,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7264,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z3265,Z7817,Z3265,Z3265⟩,(R Z4903 u8 8)⟩,⟨⟨Z1181,(R Z6932 u82 82),Z1181,Z1181⟩,⟨Z2401,(R Z7396 u118 118),Z2401,Z2401⟩,Z3491,Z5519⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),(R Z6166 u71 71),(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R Z1495 u85 85),(R Z7060 u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2811,(R Z7545 u82 82),Z2811,Z2811⟩,Z3881⟩,⟨⟨(R u68 Z608 68),(R Z6414 u85 85),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1657,Z7173,Z1657,Z1657⟩,⟨(R u57 Z3117 57),(R Z7685 u118 118),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4662⟩,⟨⟨Z809,Z6668,Z809,Z809⟩,⟨(R u106 (R u98 Z2152 98) 106),Z7296,(R u106 (R u98 Z2152 98) 106),(R u106 (R u98 Z2152 98) 106)⟩,Z3292,(R Z5208 u22 22)⟩,⟨⟨Z1239,(R (R Z6956 u82 82) u118 118),Z1239,Z1239⟩,⟨Z2435,(R (R Z7420 u85 85) u118 118),Z2435,Z2435⟩,Z3568,Z5751⟩⟩,⟨⟨⟨Z317,(R Z6238 u82 82),Z317,Z317⟩,⟨Z1541,(R (R Z7083 u71 71) u82 82),Z1541,Z1541⟩,⟨Z2857,(R Z7583 u85 85),Z2857,Z2857⟩,Z4054⟩,⟨⟨(R u14 Z675 14),Z6472,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u37 Z1879 37),Z7200,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z3175,Z7721,Z3175,Z3175⟩,(R Z4785 u8 8)⟩,⟨⟨Z936,(R Z6892 u71 71),Z936,Z936⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z7331 u85 85),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,Z3311,Z5365⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6977,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2452 44),Z7443,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3658,(R Z6032 u71 71)⟩⟩,⟨⟨⟨(R Z403 u71 71),Z6292,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u91 Z1586 91),(R Z7113 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2893,(R Z7621 u85 85),Z2893,Z2893⟩,Z4226⟩,⟨⟨(R u14 Z691 14),(R Z6522 u118 118),(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u37 Z1962 37),Z7233,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z3239,Z7786,Z3239,Z3239⟩,(R Z4826 u8 8)⟩,⟨⟨(R Z1066 u22 22),Z6912,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z2313 101),Z7364,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3376,(R Z5461 u22 22)⟩,⟨⟨(R u91 Z1385 91),Z7008,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2484 u108 108),Z7481,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3750,Z6080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6092 u118 118),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1391 91),Z7015,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u116 Z2626 116),(R (R Z7493 u82 82) u85 85),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3757⟩,⟨⟨(R u65 Z443 65),Z6304,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1597 91),(R Z7120 u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2905,(R (R Z7631 u85 85) u118 118),Z2905,Z2905⟩,(R Z4254 u22 22)⟩,⟨⟨Z729,Z6572,Z729,Z729⟩,⟨(R u37 Z1973 37),Z7240,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3247,(R Z7795 u118 118),Z3247,Z3247⟩,(R Z4876 u8 8)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6918 u82 82),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2329,Z7372,Z2329,Z2329⟩,Z3385,(R Z5485 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6136 u71 71),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1428 91),(R Z7045 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2708 37),(R Z7521 u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3859⟩,⟨⟨(R u91 Z554 91),(R Z6354 u82 82),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1642,(R Z7151 u71 71),Z1642,Z1642⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7662,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4526⟩,⟨⟨Z777,(R Z6620 u118 118),Z777,Z777⟩,⟨(R (R Z2058 u100 100) u102 102),Z7271,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z3270,(R Z7841 u118 118),Z3270,Z3270⟩,(R Z4962 u22 22)⟩,⟨⟨(R Z1199 u71 71),Z6938,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2414,(R Z7402 u82 82),Z2414,Z2414⟩,Z3512,Z5562⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6186,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1504,(R (R Z7068 u71 71) u82 82),Z1504,Z1504⟩,⟨Z2830,(R Z7559 u82 82),Z2830,Z2830⟩,(R Z3982 u8 8)⟩,⟨⟨(R u14 Z622 14),(R Z6441 u85 85),(R u14 Z622 14),(R u14 Z622 14)⟩,⟨Z1765,Z7180,Z1765,Z1765⟩,⟨(R u121 Z3138 121),Z7700,(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4718⟩,⟨⟨Z822,(R Z6704 u118 118),Z822,Z822⟩,⟨(R u44 Z2175 44),(R Z7304 u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3298,(R Z5221 u22 22)⟩,⟨⟨Z1249,(R Z6962 u85 85),Z1249,Z1249⟩,⟨(R u44 Z2440 44),Z7426,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3593,Z5822⟩⟩,⟨⟨⟨Z326,Z6258,Z326,Z326⟩,⟨(R Z1552 u78 78),(R (R (R Z7092 u71 71) u82 82) u118 118),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2863,(R Z7600 u85 85),Z2863,Z2863⟩,Z4106⟩,⟨⟨(R u14 Z680 14),Z6486,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u101 Z1895 101),(R (R Z7212 u82 82) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z3188,(R Z7730 u118 118),Z3188,Z3188⟩,(R (R Z4805 u8 8) u22 22)⟩,⟨⟨(R u91 Z977 91),(R Z6899 u71 71),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7338,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3316,(R Z5429 u22 22)⟩,⟨⟨(R (R Z1355 u82 82) u122 122),Z6984,(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2464,Z7459,Z2464,Z2464⟩,Z3670,(R Z6048 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1396 27),Z7026,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u116 (R u114 Z2674 114) 116),(R Z7503 u82 82),(R u116 (R u114 Z2674 114) 116),(R u116 (R u114 Z2674 114) 116)⟩,Z3814⟩,⟨⟨Z459,Z6318,Z459,Z459⟩,⟨Z1614,(R Z7126 u71 71),Z1614,Z1614⟩,⟨(R u121 Z2937 121),Z7637,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4326 u22 22)⟩,⟨⟨Z747,(R Z6589 u118 118),Z747,Z747⟩,⟨(R u101 Z1987 101),Z7246,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z3257,Z7806,Z3257,Z3257⟩,(R Z4886 u8 8)⟩,⟨⟨Z1150,Z6923,Z1150,Z1150⟩,⟨(R u106 Z2367 106),Z7383,(R u106 Z2367 106),(R u106 Z2367 106)⟩,Z3456,(R Z5493 u22 22)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6150 u71 71),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1455,(R Z7051 u71 71),Z1455,Z1455⟩,⟨(R u101 Z2740 101),(R (R Z7536 u82 82) u118 118),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3866⟩,⟨⟨Z560,(R Z6372 u82 82),Z560,Z560⟩,⟨Z1648,(R Z7162 u71 71),Z1648,Z1648⟩,⟨(R u44 Z3064 44),Z7673,(R u44 Z3064 44),(R u44 Z3064 44)⟩,Z4550⟩,⟨⟨Z784,Z6626,Z784,Z784⟩,⟨(R (R Z2063 u100 100) u102 102),Z7285,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨Z3275,Z7848,Z3275,Z3275⟩,Z5035⟩,⟨⟨Z1208,Z6944,Z1208,Z1208⟩,⟨Z2427,(R (R Z7408 u82 82) u118 118),Z2427,Z2427⟩,Z3524,Z5582⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6210,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u14 Z1512 14),(R Z7073 u71 71),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2841,(R Z7569 u85 85),Z2841,Z2841⟩,(R Z4006 u8 8)⟩,⟨⟨(R Z666 u78 78),Z6450,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7188 u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u121 Z3149 121),Z7706,(R u121 Z3149 121),(R u121 Z3149 121)⟩,(R Z4743 u8 8)⟩,⟨⟨(R Z827 u78 78),(R Z6884 u71 71),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z2219 u108 108),(R Z7312 u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3302,Z5264⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6968 u85 85) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2444,Z7432,Z2444,Z2444⟩,Z3613,Z5848⟩⟩,⟨⟨⟨Z393,Z6269,Z393,Z393⟩,⟨(R u27 Z1559 27),(R (R (R Z7104 u71 71) u85 85) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2873,(R Z7606 u85 85),Z2873,Z2873⟩,Z4118⟩,⟨⟨(R u14 Z684 14),Z6497,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u101 Z1902 101),(R Z7221 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z3206 u118 118) u122 122),Z7771,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩,(R (R Z4811 u8 8) u22 22)⟩,⟨⟨(R u116 Z1022 116),(R Z6903 u82 82),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u37 Z2284 37),Z7344,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3325,(R Z5435 u22 22)⟩,⟨⟨(R u91 Z1378 91),Z6990,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2471,(R Z7465 u118 118),Z2471,Z2471⟩,Z3696,Z6056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6108 u71 71),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1401 27),(R Z7034 u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u116 (R u114 Z2684 114) 116),(R (R Z7509 u82 82) u118 118),(R u116 (R u114 Z2684 114) 116),(R u116 (R u114 Z2684 114) 116)⟩,Z3820⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z6328,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨Z1624,(R Z7140 u71 71),Z1624,Z1624⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z7642,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,(R Z4355 u22 22)⟩,⟨⟨Z757,Z6594,Z757,Z757⟩,⟨(R Z2009 u71 71),Z7260,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z3262,Z7811,Z3262,Z3262⟩,(R Z4899 u8 8)⟩,⟨⟨Z1160,(R Z6929 u118 118),Z1160,Z1160⟩,⟨Z2389,(R Z7389 u118 118),Z2389,Z2389⟩,Z3472,(R Z5507 u22 22)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6161 u71 71),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1483,(R Z7056 u71 71),Z1483,Z1483⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z7541 u82 82),(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,Z3875⟩,⟨⟨(R u68 Z596 68),(R Z6394 u82 82),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1652,(R (R Z7170 u71 71) u118 118),Z1652,Z1652⟩,⟨Z3105,(R Z7679 u118 118),Z3105,Z3105⟩,Z4654⟩,⟨⟨Z796,(R Z6664 u118 118),Z796,Z796⟩,⟨(R u121 Z2106 121),(R Z7293 u82 82),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3283,Z5194⟩,⟨⟨(R (R Z1225 u8 8) u22 22),(R Z6950 u82 82),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2432,(R Z7415 u85 85),Z2432,Z2432⟩,Z3550,Z5748⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z6226,(R (R (R Z295 u66 66) u78 78) u102 102),(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨Z1531,(R (R Z7079 u71 71) u118 118),Z1531,Z1531⟩,⟨Z2854,(R Z7577 u85 85),Z2854,Z2854⟩,(R Z4038 u8 8)⟩,⟨⟨(R u14 Z672 14),Z6462,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7194,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z3172,Z7711,Z3172,Z3172⟩,(R Z4772 u8 8)⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u113 113),(R (R Z6888 u71 71) u85 85),(R (R (R Z878 u82 82) u85 85) u113 113),(R (R (R Z878 u82 82) u85 85) u113 113)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z7324 u85 85),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,Z3307,Z5291⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6973,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2448 44),Z7439,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3642,Z5871⟩⟩,⟨⟨⟨(R u68 Z397 68),(R Z6282 u118 118),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u91 Z1580 91),(R Z7109 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2890 116),(R Z7611 u85 85),(R u116 Z2890 116),(R u116 Z2890 116)⟩,Z4206⟩,⟨⟨(R u14 Z688 14),Z6504,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u37 Z1959 37),Z7229,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z3219,Z7782,Z3219,Z3219⟩,(R Z4822 u8 8)⟩,⟨⟨(R u116 (R u68 Z1035 68) 116),Z6908,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u101 Z2307 101),(R Z7350 u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3372,(R Z5450 u22 22)⟩,⟨⟨(R u91 Z1382 91),Z7004,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2481,(R Z7476 u118 118),Z2481,Z2481⟩,Z3743,Z6070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6118 u71 71) u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1424 91),(R Z7038 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7514 u82 82),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3830⟩,⟨⟨(R u91 Z544 91),(R Z6340 u118 118),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1629,(R Z7146 u71 71),Z1629,Z1629⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7657 u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4407⟩,⟨⟨(R Z772 u71 71),Z6606,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z2045,Z7266,Z2045,Z2045⟩,⟨Z3266,(R Z7834 u118 118),Z3266,Z3266⟩,(R Z4937 u22 22)⟩,⟨⟨Z1183,(R Z6933 u85 85),Z1183,Z1183⟩,⟨Z2403,Z7397,Z2403,Z2403⟩,Z3495,Z5530⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),Z6170,(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,⟨(R Z1499 u85 85),(R Z7062 u71 71),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2815,(R Z7552 u82 82),Z2815,Z2815⟩,Z3882⟩,⟨⟨(R Z614 u108 108),(R Z6416 u85 85),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1658,(R Z7175 u85 85),Z1658,Z1658⟩,⟨(R u57 Z3118 57),(R Z7686 u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4666⟩,⟨⟨Z810,(R Z6678 u118 118),Z810,Z810⟩,⟨(R u106 (R u98 Z2161 98) 106),Z7298,(R u106 (R u98 Z2161 98) 106),(R u106 (R u98 Z2161 98) 106)⟩,Z3293,(R Z5214 u22 22)⟩,⟨⟨Z1241,(R Z6957 u82 82),Z1241,Z1241⟩,⟨(R u44 Z2436 44),(R Z7421 u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3572,Z5752⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z6242 u85 85),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1548,(R (R Z7086 u71 71) u82 82),Z1548,Z1548⟩,⟨Z2858,(R (R Z7585 u85 85) u118 118),Z2858,Z2858⟩,(R Z4062 u22 22)⟩,⟨⟨(R u14 Z676 14),Z6476,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u37 Z1880 37),(R Z7203 u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3178,Z7722,Z3178,Z3178⟩,(R Z4788 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z6893 u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z2233 44),Z7332,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3312,(R Z5423 u22 22)⟩,⟨⟨Z1307,(R Z6979 u118 118),Z1307,Z1307⟩,⟨(R u44 Z2453 44),Z7453,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3661,Z6034⟩⟩,⟨⟨⟨Z406,(R Z6294 u82 82),Z406,Z406⟩,⟨(R u91 Z1590 91),(R (R Z7115 u71 71) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2895,(R Z7622 u85 85),Z2895,Z2895⟩,Z4238⟩,⟨⟨(R u14 Z694 14),(R Z6524 u118 118),(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u37 Z1969 37),(R Z7235 u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z3240,(R Z7788 u118 118),Z3240,Z3240⟩,(R Z4852 u8 8)⟩,⟨⟨(R Z1067 u22 22),(R Z6914 u118 118),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z2316 101),(R Z7367 u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3378,(R Z5462 u22 22)⟩,⟨⟨(R u91 Z1387 91),Z7010,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2485,Z7482,Z2485,Z2485⟩,Z3752,Z6081⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24434 ok24434)
