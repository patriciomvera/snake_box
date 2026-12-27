import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s40211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 882802289357127728) (lf 57349)) (node (lf 11342766217) (lf 125353654517812) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 1116979577059967006) (lf 1925315) (lf 1925315)) (node (lf 136904835915977) (lf 1112519964609069148) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918820095555379338) (lf 3162439) (lf 1153051255569743952) (lf 918820095555379338)) (node (lf 132503030833321) (lf 1117015862219309152) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108003719927611542) (lf 954865381221548084) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13503584176538449985582) (lf 8707863076682223829000) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325083) (lf 94567664091180) (lf 12819325083) (lf 12819325083)) (node (lf 9298154428528259072156) (lf 1117024663345496150) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980549861) (lf 9445777877827245113356) (lf 16980549861) (lf 16980549861))) (node (node (lf 10625756950164884652056) (lf 954870333587488792) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695649) (lf 711652307498156056) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772459235) (lf 13288128563) (lf 15772459235) (lf 15772459235)) (node (lf 16980484317) (lf 129757942218856) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1597579) (lf 3375389) (lf 1071953475720052784) (lf 1597579)) (node (lf 1342130966160048162) (lf 1008911878976176192) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6375989319) (lf 8486340035802906968104) (lf 6375989319) (lf 6375989319)) (node (lf 1925227) (lf 8707493781512778776584) (lf 1925227) (lf 1925227))) (node (node (lf 1269907) (lf 3293521) (lf 1269907) (lf 1269907)) (node (lf 417827) (lf 136355549110392) (lf 417827) (lf 417827)) (node (lf 1549304248956272664) (lf 9150548933142830039098) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9372022478413690945710) (lf 130851279847436) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223397517) (lf 85771571781660) (lf 88521223397517) (lf 88521223397517)) (node (lf 138551351525532) (lf 1135002773273673774) (lf 138551351525532) (lf 138551351525532)) (node (lf 123710025162911) (lf 630578718045208584) (lf 123710025162911) (lf 123710025162911)) (node (lf 136905641238713) (lf 107762877497376) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 123708011454621) (lf 1135014318951071772) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 8265006119719660945432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497681093) (lf 15838576691) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881521099734106334) (lf 8707745992987516633114) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3309867) (lf 1153029265336959044) (lf 13355786375)) (node (lf 1941677) (lf 123158725222496) (lf 1941677) (lf 1941677)) (node (lf 14430150867) (lf 9150449846254446313516) (lf 14430150867) (lf 14430150867)) (node (lf 59930565189677) (lf 6493947543058389352456) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 84023517438318590189256710) (lf 3195235) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515671) (lf 1008889889079164952) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 9298167925027583557696) (lf 14832853147) (lf 14832853147)) (node (lf 958563) (lf 792710505600253964) (lf 958563) (lf 958563))) (node (node (lf 14832345229) (lf 107214867136570) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 123158725263456) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051153) (lf 1153057303420731400) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980599019) (lf 130853695766576) (lf 16980599019) (lf 16980599019))) (node (node (lf 11611218083) (lf 1144001176099864606) (lf 11611218083) (lf 11611218083)) (node (lf 127007083520135) (lf 1117024659184746520) (lf 127007083520135) (lf 127007083520135)) (node (lf 61029942616135) (lf 1044933531652653104) (lf 61029942616135) (lf 61029942616135)) (node (lf 14167680482238421467232) (lf 792721500716531744) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 8707854103567829532742) (lf 110512261243017)) (node (lf 130854635823270) (lf 1008922877850550356) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916741) (lf 837765192095268910) (lf 14295916741) (lf 14295916741)) (node (lf 132507057627309) (lf 882780299124572168) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2214797321) (lf 3285391) (lf 2214797321) (lf 2214797321)) (node (lf 8120639541) (lf 1134992877669023772) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 131956697792612) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1728691) (lf 9445624755439914237964) (lf 1728691) (lf 1728691))) (node (node (lf 855771900802187414) (lf 126456924602470) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11806492703664705568816) (lf 1135030261064368224) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6510223393) (lf 1112511163147206668) (lf 6510223393) (lf 6510223393)) (node (lf 14020088513050675347548) (lf 140750776959046) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15503532199) (lf 131952939196460) (lf 15503532199) (lf 15503532199)) (node (lf 127556839309448) (lf 131954818383900) (lf 127556839309448) (lf 127556839309448)) (node (lf 9076870067985174806694) (lf 1112510067527876678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224555201) (lf 999887084515360800) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 8707746005082144538672) (lf 155655)) (node (lf 11879653513) (lf 138551552344116) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226382986) (lf 9150422816960100646942) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132506789388489) (lf 1062977067421630568) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 97316510998665) (lf 3162443) (lf 9445732885811436437596) (lf 97316510998665)) (node (lf 106114751733905) (lf 1135030264486920288) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120885333) (lf 1135009369000722484) (lf 8120885333) (lf 8120885333)) (node (lf 140203907735783) (lf 9445795890026731372552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043492070650799079562) (lf 3416479) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953542829) (lf 963864887921655852) (lf 12953542829) (lf 12953542829)) (node (lf 69825498701911) (lf 1117024664016584800) (lf 69825498701911) (lf 69825498701911)) (node (lf 1040503) (lf 87971265249306) (lf 1040503) (lf 1040503))) (node (node (lf 123705863954589) (lf 131951596429336) (lf 123705863954589) (lf 123705863954589)) (node (lf 565315) (lf 8264898033328603856920) (lf 565315) (lf 565315)) (node (lf 59930430972003) (lf 655411) (lf 59930430972003) (lf 59930430972003)) (node (lf 115457138711704186634747998) (lf 140753327095916) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 873787397950750854) (lf 3490079) (lf 8781641067768174051376) (lf 873787397950750854)) (node (lf 1417261) (lf 1035935129564659776) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 8486511172588747358248) (lf 14966972615) (lf 14966972615)) (node (lf 893035) (lf 87970057289736) (lf 893035) (lf 893035))) (node (node (lf 14295441555) (lf 3277145) (lf 14295441555) (lf 14295441555)) (node (lf 169328549208114) (lf 138554572824700) (lf 169328549208114) (lf 169328549208114)) (node (lf 6241869907) (lf 9298167921729048674362) (lf 6241869907) (lf 6241869907)) (node (lf 141303419363561) (lf 8117261023746805940236) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1286299) (lf 107212988088350) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 139647641436212) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 12013600776) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153058410315284664) (lf 122056528871456) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123708011454609) (lf 837756401438113822) (lf 123708011454609) (lf 123708011454609)) (node (lf 954875284611965122) (lf 1117002668952191000) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 130307766132933) (lf 15973376110) (lf 130307766132933) (lf 130307766132933)) (node (lf 9408965512754617893054) (lf 8707755000186771390490) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3309873) (lf 9445723865418042146884) (lf 1122313)) (node (lf 3288719399) (lf 125357748936804) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 131954818514988) (lf 14430134419) (lf 14430134419)) (node (lf 1639370194860933164) (lf 8191047997842755108872) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14429659287) (lf 3359079) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 774704907478728732) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 1144046259633373248) (lf 14698569883) (lf 14698569883)) (node (lf 2023669) (lf 8707655913298387664908) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454295) (lf 13422952515) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325087) (lf 136352864796792) (lf 12819325087) (lf 12819325087)) (node (lf 8657838175) (lf 16577036300) (lf 8657838175) (lf 8657838175)) (node (lf 17114816731) (lf 120959433146436) (lf 17114816731) (lf 17114816731))) (node (node (lf 11544101026) (lf 1008898684836642856) (lf 11544101026) (lf 11544101026)) (node (lf 8486430125394151096454) (lf 6420241642551826022428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214755541699262988326) (lf 1112497972765573188) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002305) (lf 8781442900588476366880) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 900812294652502150) (lf 3350935) (lf 8781650087062056714310) (lf 900812294652502150)) (node (lf 35737416622121) (lf 1008923977362178134) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 8412553062806469427246) (lf 16443416773) (lf 16443416773)) (node (lf 9298240007368016167116) (lf 891787498379329544) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805780631) (lf 3391859) (lf 10805780631) (lf 10805780631)) (node (lf 3825541145) (lf 963857191340261406) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 138554572865660) (lf 139103053766869) (lf 139103053766869)) (node (lf 8121131109) (lf 1071933684510752780) (lf 8121131109) (lf 8121131109))) (node (node (lf 999903581619609750) (lf 136349106659448) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 11806492703664302850080) (lf 131956831551590) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 123710025212065) (lf 12013748250) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105067180253) (lf 15838576720) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15503515783) (lf 109964250431534) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 9371909845535072895004) (lf 876635) (lf 876635)) (node (lf 66527500754985) (lf 1153030368271532102) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303419248833) (lf 8560280130087163756576) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 8191246178216592326704) (lf 548883)) (node (lf 15637749897) (lf 1008908580441292858) (lf 15637749897) (lf 15637749897)) (node (lf 15906611405) (lf 1080987066475216926) (lf 15906611405) (lf 15906611405)) (node (lf 136905372803273) (lf 5682227753418909384712) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87970662154376) (lf 3342667) (lf 8781713150650979549278) (lf 87970662154376)) (node (lf 7084346957107568115856) (lf 131956697751652) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120885273) (lf 131955757334580) (lf 8120885273) (lf 8120885273)) (node (lf 132507191861423) (lf 96766418878476) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1286173) (lf 3383707) (lf 1286173) (lf 1286173)) (node (lf 16980074669) (lf 1135001673762045996) (lf 16980074669) (lf 16980074669)) (node (lf 69825364418591) (lf 9372063005305799114848) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089207) (lf 10335420442) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910161) (lf 1144021517937393688) (lf 106113677910161) (lf 106113677910161)) (node (lf 1614019) (lf 963853888912785432) (lf 1614019) (lf 1614019)) (node (lf 64328745918533) (lf 14764703795) (lf 64328745918533) (lf 64328745918533)) (node (lf 115457101795695841518534718) (lf 7231916395095520575514) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1105927) (lf 3326241) (lf 8117459212916736180292) (lf 1105927)) (node (lf 59926672416781) (lf 1116998270033264704) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580942) (lf 9371954888128416448552) (lf 184724396580942) (lf 184724396580942)) (node (lf 1007723) (lf 9127460872) (lf 1007723) (lf 1007723))) (node (node (lf 116558702772370) (lf 3244381) (lf 116558702772370) (lf 116558702772370)) (node (lf 516153) (lf 1144050654123114616) (lf 516153) (lf 516153)) (node (lf 8255168603) (lf 1008916280579457088) (lf 8255168603) (lf 8255168603)) (node (lf 132507057856689) (lf 720652911562194956) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14832345243) (lf 107213927612460) (lf 14832345243) (lf 14832345243)) (node (lf 8523358271) (lf 954868683783176256) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161194702) (lf 891811141637423112) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8523849851) (lf 140748226822176) (lf 8523849851) (lf 8523849851))) (node (node (lf 8265006124671624773776) (lf 109964250300446) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 9150539907251877609496) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 17181892736) (lf 15638241477) (lf 15638241477)) (node (lf 70927023841345) (lf 8191345245313766752282) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1188972293469052934) (lf 3473717) (lf 9445804930211334963268) (lf 1188972293469052934)) (node (lf 11142328850567662002214) (lf 16107765955) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241820755) (lf 9150593961442522431532) (lf 6241820755) (lf 6241820755)) (node (lf 132507057873069) (lf 8117288043145546956808) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429708439) (lf 3539303) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 109961632940060) (lf 1368215) (lf 1368215)) (node (lf 68725718605909) (lf 1008923977697722454) (lf 68725718605909) (lf 68725718605909)) (node (lf 2007219) (lf 8191237151226128269324) (lf 2007219) (lf 2007219))) (node (node (lf 10551960982613844549654) (lf 117657408987222) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325151) (lf 131955623592020) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329633) (lf 882803942651101196) (lf 70925010329633) (lf 70925010329633)) (node (lf 2072701) (lf 130855037943876) (lf 2072701) (lf 2072701))) (node (node (lf 15302230184) (lf 131954482937896) (lf 15302230184) (lf 15302230184)) (node (lf 110514274869385) (lf 963856087936040988) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407277777063) (lf 1112510067393658948) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358904033) (lf 8560172043696106668064) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1155085) (lf 3522881) (lf 9445804931310846591046) (lf 1155085)) (node (lf 1369129474381430824) (lf 1144031966183538774) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6376054855) (lf 1117002670428586030) (lf 6376054855) (lf 6376054855)) (node (lf 9298226494919463764140) (lf 8707754990291166740488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12416458905) (lf 3539315) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 783718703803252776) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218701) (lf 9150548947436481200212) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389566549) (lf 8707854071681992327180) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749213) (lf 139647641542782) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744801) (lf 1135043455203901560) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709958095008) (lf 16577200160) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224719069) (lf 127558113624156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 57727112241161) (lf 131953073414190) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794253) (lf 9150620974244193681436) (lf 1794253) (lf 1794253)) (node (lf 1621361843598295080) (lf 127555362160720) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482770506746634698944) (lf 8707863089876363362336) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 990888681219424304) (lf 1335431)) (node (lf 8560118009301034123400) (lf 1144021520219095098) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 1135039058096914462) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 630578719991365640) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 792721505079361672) (lf 3178833) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855301943827497287824) (lf 1144039659006836836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120967193) (lf 1008916280176803898) (lf 8120967193) (lf 8120967193)) (node (lf 9372026984762366017710) (lf 120955675049996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 51129505521677) (lf 3539327) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123805) (lf 1026916382216585262) (lf 16980123805) (lf 16980123805)) (node (lf 123710025195735) (lf 1117024664419237990) (lf 123710025195735) (lf 123710025195735)) (node (lf 8121131113) (lf 129752707727386) (lf 8121131113) (lf 8121131113))) (node (node (lf 106113677893785) (lf 1008913529384468508) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 8264979098121896673304) (lf 1613893) (lf 1613893)) (node (lf 13134604257418583777348) (lf 14899634270) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 141304358887615) (lf 8560081968405024210970) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764917767) (lf 3522857) (lf 9445624786226239815748) (lf 4764917767)) (node (lf 11879686285) (lf 1144019867797536832) (lf 11879686285) (lf 11879686285)) (node (lf 22549364817) (lf 9298275998224501112872) (lf 22549364817) (lf 22549364817)) (node (lf 16040943843) (lf 129751499767816) (lf 16040943843) (lf 16040943843))) (node (node (lf 1237015) (lf 3211615) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 702645114417414168) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 104576584825608357357961242) (lf 1144024269400817728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1085498367919587504) (lf 8707583855704349605900) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805813389) (lf 9664815156) (lf 10805813389) (lf 10805813389)) (node (lf 4228243487) (lf 131954281414720) (lf 4228243487) (lf 4228243487)) (node (lf 9371954918370892693662) (lf 990866690986631176) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8523833435) (lf 120958090969136) (lf 8523833435) (lf 8523833435))) (node (node (lf 319523) (lf 131954482855966) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 8412724187497681911832) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 98417028759584) (lf 16443547845) (lf 16443547845)) (node (lf 70926889590881) (lf 8707863086577828479002) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261111943) (lf 3408183) (lf 1071965570347958342) (lf 110512261111943)) (node (lf 1071961176731410598) (lf 138551888470140) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7852499029) (lf 1144046258291195948) (lf 7852499029) (lf 7852499029)) (node (lf 132507057823949) (lf 7231916385199915925512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 18143619768329) (lf 3244397) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515577) (lf 1026906486611935260) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 131956429357152) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056403) (lf 8117459182130410602508) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326807) (lf 123158389719136) (lf 122606352326807) (lf 122606352326807)) (node (lf 35737953509409) (lf 1026943870007279712) (lf 35737953509409) (lf 35737953509409)) (node (lf 70925010313297) (lf 98415686582284) (lf 70925010313297) (lf 70925010313297)) (node (lf 68727329366109) (lf 122059079008326) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6912598055) (lf 109964250415148) (lf 6912598055) (lf 6912598055)) (node (lf 110514207752328) (lf 7896071240443822080028) (lf 110514207752328) (lf 110514207752328)) (node (lf 9076870068535266394310) (lf 1153029268759904324) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751841) (lf 891800692518862880) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1206988891270258692) (lf 3227973) (lf 1071977664975962192) (lf 1206988891270258692)) (node (lf 132503030849705) (lf 1035951072684589152) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211661586583) (lf 9150593962542034059310) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438324271) (lf 8191345235418162102280) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269787) (lf 3424633) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 1035920282936459304) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976811344076) (lf 9150593984532266614870) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 7852433461) (lf 8707863078881247084556) (lf 7852433461) (lf 7852433461))) (node (node (lf 53330676293663) (lf 878304192119652376) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953460897) (lf 7084252369413516525592) (lf 12953460897) (lf 12953460897)) (node (lf 6913040483) (lf 13153894451) (lf 6913040483) (lf 6913040483)) (node (lf 17249050845) (lf 127558247841886) (lf 17249050845) (lf 17249050845))) (node (node (lf 10920724719606218145800) (lf 1135014320159031342) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794255) (lf 8264898036627138740254) (lf 1794255) (lf 1794255)) (node (lf 128108608659625) (lf 140749501890640) (lf 128108608659625) (lf 128108608659625)) (node (lf 3318163) (lf 8781695102167609573408) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 8117450194722365145136) (lf 155653)) (node (lf 15637749927) (lf 125357412614196) (lf 15637749927) (lf 15637749927)) (node (lf 1925339) (lf 7822257243650597011486) (lf 1925339) (lf 1925339)) (node (lf 136904835915945) (lf 1153042462899437660) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891648401546) (lf 3211591) (lf 1153052355081388112) (lf 918828891648401546)) (node (lf 106114751766673) (lf 1117015860944044099) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553853078) (lf 1008908577555300404) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13503584176538181550126) (lf 8781650052977196253192) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10404369013426366930962) (lf 3219847) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16845889723) (lf 837764098355052588) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976408625308) (lf 9150612004428334268512) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980549845) (lf 8781713105571002810380) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625756967207516225564) (lf 963877532842246168) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197630113) (lf 6862900447727854010392) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 13289021510) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131228) (lf 130857453863016) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3391773) (lf 8191345257408394657840) (lf 1335443)) (node (lf 1342130966965370924) (lf 1008913531800387648) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449731143) (lf 1008916278968844328) (lf 7449731143) (lf 7449731143)) (node (lf 7449976939) (lf 8781280757807751200776) (lf 7449976939) (lf 7449976939))) (node (node (lf 1728659) (lf 3342673) (lf 1728659) (lf 1728659)) (node (lf 1532083) (lf 136355548954691) (lf 1532083) (lf 1532083)) (node (lf 1549304248956256280) (lf 8486511182484352008250) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 132507192107241) (lf 140746884644876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805813403) (lf 85771571191836) (lf 10805813403) (lf 10805813403)) (node (lf 1135012671697289372) (lf 13422952500) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 140202833862863) (lf 806221308240166920) (lf 140202833862863) (lf 140202833862863)) (node (lf 141303956185273) (lf 108862389141536) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 106113677861009) (lf 1144021518205829148) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747322053) (lf 963880281621315608) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676963) (lf 15839158380) (lf 15906676963) (lf 15906676963)) (node (lf 9445881521099734106302) (lf 8781532969282489057306) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355901063) (lf 3440943) (lf 8191345268403510935620) (lf 13355901063)) (node (lf 15906218125) (lf 123158724870211) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 9298023798844391161900) (lf 14698586323) (lf 14698586323)) (node (lf 68726792478765) (lf 7305604282303086018568) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893331) (lf 3375461) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 131951597060120) (lf 2023609) (lf 2023609)) (node (lf 14967070931) (lf 9371954901322555981888) (lf 14967070931) (lf 14967070931)) (node (lf 1007715) (lf 8117360102938608271372) (lf 1007715) (lf 1007715))) (node (node (lf 1810589) (lf 105562781081664) (lf 1810589) (lf 1810589)) (node (lf 12953575583) (lf 125357748519012) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329693) (lf 9395658764) (lf 70925010329693) (lf 70925010329693)) (node (lf 16980599003) (lf 140749300564016) (lf 16980599003) (lf 16980599003))) (node (node (lf 15369314467) (lf 1144021518340046878) (lf 15369314467) (lf 15369314467)) (node (lf 127008023044231) (lf 1135039057694261272) (lf 127008023044231) (lf 127008023044231)) (node (lf 61029808136231) (lf 1062947930162167856) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002361) (lf 8117360113933724549152) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 756688309946753158) (lf 3391803) (lf 9445723866517553774662) (lf 756688309946753158)) (node (lf 1450033) (lf 131955623551060) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 109962840145966) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104127590605) (lf 8117450172732132589576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825475609) (lf 3309935) (lf 3825475609) (lf 3825475609)) (node (lf 4362543145) (lf 1144000076923781148) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 131956832010342) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9224480056518695862450) (lf 990868890010124300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999887088878043286) (lf 16107307147) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11806492703664705568800) (lf 1144037460319125600) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8657838113) (lf 1062947927746248716) (lf 8657838113) (lf 8657838113)) (node (lf 14020102025498824900700) (lf 14764703824) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 11745419427) (lf 131952938606636) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 1144024266984898588) (lf 745551) (lf 745551)) (node (lf 1908841) (lf 1112511167039520838) (lf 1908841) (lf 1908841)) (node (lf 141303956250849) (lf 1044923081460154400) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 286727) (lf 3178765) (lf 8781532981377116962864) (lf 286727)) (node (lf 15637815465) (lf 878307492936286266) (lf 15637815465) (lf 15637815465)) (node (lf 14832738501) (lf 131954818400286) (lf 14832738501) (lf 14832738501)) (node (lf 132506789388457) (lf 1153049059969204328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 97317584773261) (lf 3195211) (lf 8707908158857985982556) (lf 97317584773261)) (node (lf 132504104607913) (lf 1144037459983581280) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167513) (lf 16107765812) (lf 5839167513) (lf 5839167513)) (node (lf 132507192058031) (lf 9445804897225986129928) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618172539944263818) (lf 3441021) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953542813) (lf 1008900884195442732) (lf 12953542813) (lf 12953542813)) (node (lf 53332690001951) (lf 1135039062526099552) (lf 53332690001951) (lf 53332690001951)) (node (lf 974951) (lf 96767358402586) (lf 974951) (lf 974951))) (node (node (lf 88521357598865) (lf 131954482806808) (lf 88521357598865) (lf 88521357598865)) (node (lf 581699) (lf 1080958478769815576) (lf 581699) (lf 581699)) (node (lf 59930162520133) (lf 1466448) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634747966) (lf 140753461313646) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 872488965) (lf 3178785) (lf 8781650074967428808752) (lf 872488965)) (node (lf 3288702989) (lf 131954281373760) (lf 3288702989) (lf 3288702989)) (node (lf 16040714439) (lf 1080987067146305576) (lf 16040714439) (lf 16040714439)) (node (lf 7449960547) (lf 96766150443016) (lf 7449960547) (lf 7449960547))) (node (node (lf 14295474323) (lf 3490139) (lf 14295474323) (lf 14295474323)) (node (lf 1387172460663054386) (lf 139654084452478) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8255152219) (lf 9150620990736868098106) (lf 8255152219) (lf 8255152219)) (node (lf 132507192074417) (lf 8559982881516640485388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14832345243) (lf 92368641548328) (lf 14832345243) (lf 14832345243)) (node (lf 4362592315) (lf 109963646206010) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579599) (lf 16577003528) (lf 140202699579599) (lf 140202699579599)) (node (lf 1121531563521933496) (lf 127554087092256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7084274890716363292816) (lf 878304192522305566) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026932878649893058) (lf 1144024266716463128) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 16577839214) (lf 15906709733) (lf 15906709733)) (node (lf 2105473) (lf 999883785980477466) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740061028098481635332) (lf 3375413) (lf 8707863109667572662340) (lf 9740061028098481635332)) (node (lf 4228259887) (lf 126457260564582) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1080980470344876076) (lf 14698569875) (lf 14698569875)) (node (lf 1639378441399517228) (lf 6493974564656153624584) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 10671546515) (lf 3408231) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 783712106733486108) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 1008922878186094676) (lf 16846119067) (lf 16846119067)) (node (lf 2056437) (lf 8781442889593360089100) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121435) (lf 13423370384) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114325179) (lf 138551888052348) (lf 17114325179) (lf 17114325179)) (node (lf 6510338081) (lf 806229005090111500) (lf 6510338081) (lf 6510338081)) (node (lf 17114816699) (lf 122058944790596) (lf 17114816699) (lf 17114816699))) (node (node (lf 125355869667490) (lf 1008913530189774888) (lf 125355869667490) (lf 125355869667490)) (node (lf 8486466154191170060422) (lf 1080958479038251036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777123) (lf 107764152664132) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969585) (lf 882793493264105504) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 900812294652559497) (lf 3375425) (lf 9445732873716808532038) (lf 900812294652559497)) (node (lf 35737416605737) (lf 131955757768790) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364932) (lf 8486340039101441851438) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298240007368016167084) (lf 8117459179931387346952) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268893321) (lf 3424627) (lf 10268893321) (lf 10268893321)) (node (lf 8120639529) (lf 1008893187614048286) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928845) (lf 1144050658216755320) (lf 123709890928845) (lf 123709890928845)) (node (lf 8121131093) (lf 1152998479011381260) (lf 8121131093) (lf 8121131093))) (node (node (lf 999903581552459926) (lf 136352529252472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575601) (lf 136355549151352) (lf 12953575601) (lf 12953575601)) (node (lf 141302345490593) (lf 10737836064) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980599021) (lf 15972810832) (lf 16980599021) (lf 16980599021))) (node (node (lf 8486285992611741450374) (lf 1008913530592428078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486246157188972610) (lf 8486511165991677591580) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 66527500738601) (lf 1153057307581481030) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482770506747171700960) (lf 8707854082677108604960) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 548899) (lf 3293453) (lf 8560181059691454447664) (lf 548899)) (node (lf 101716705222793) (lf 1008913531397734458) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738445) (lf 9150611968144450551838) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803241) (lf 5903588682303826657288) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96766755176584) (lf 3359055) (lf 9445804944504986124382) (lf 96766755176584)) (node (lf 8855301943827497320616) (lf 1117018061242564708) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967253) (lf 131956428505140) (lf 8120967253) (lf 8120967253)) (node (lf 140203773452495) (lf 107761535320076) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143888236557) (lf 3408255) (lf 18143888236557) (lf 18143888236557)) (node (lf 16980074653) (lf 1144008873016803372) (lf 16980074653) (lf 16980074653)) (node (lf 105785658228184424664186958) (lf 9372081019704308629600) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2023655) (lf 120956614574106) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954577) (lf 878307490923020316) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630403) (lf 1116976278525083672) (lf 1630403) (lf 1630403)) (node (lf 13134604257418583777378) (lf 14765416540) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304358985967) (lf 7305703371390492999706) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1543577607) (lf 3375401) (lf 8191246189211708604484) (lf 1543577607)) (node (lf 1450157) (lf 1116999922857476160) (lf 1450157) (lf 1450157)) (node (lf 22549241934) (lf 1080989266169593896) (lf 22549241934) (lf 22549241934)) (node (lf 16040960235) (lf 120955406614536) (lf 16040960235) (lf 16040960235))) (node (node (lf 14228324498) (lf 3277149) (lf 14228324498) (lf 14228324498)) (node (lf 466967) (lf 1144050657881211000) (lf 466967) (lf 466967)) (node (lf 6376087579) (lf 131954818678848) (lf 6376087579) (lf 6376087579)) (node (lf 141303419347121) (lf 8117288045344570212364) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805813389) (lf 95667176431662) (lf 10805813389) (lf 10805813389)) (node (lf 4228341807) (lf 963875883037933632) (lf 4228341807) (lf 4228341807)) (node (lf 8265145767599913156766) (lf 1112497968739041288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8389615723) (lf 107763951239216) (lf 8389615723) (lf 8389615723))) (node (node (lf 8265006124671624741008) (lf 1008893187278503966) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736550504854511682) (lf 8265105198911463276568) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 134706081079493) (lf 98416626106394) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023808609) (lf 8560280126788628873242) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1188972293469052932) (lf 3506485) (lf 990900775847329862) (lf 1188972293469052932)) (node (lf 131403519221927) (lf 136352864755832) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933445) (lf 9298167914032467279916) (lf 5704933445) (lf 5704933445)) (node (lf 139104127639781) (lf 8191075019440519381000) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429642887) (lf 3309929) (lf 14429642887) (lf 14429642887)) (node (lf 2023591) (lf 954848892573876252) (lf 2023591) (lf 2023591)) (node (lf 68725718605853) (lf 131955758268502) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 8560172032700990390284) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615255) (lf 117660831580246) (lf 88521357615255) (lf 88521357615255)) (node (lf 9371810785588751483038) (lf 1008923973939626070) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6510321745) (lf 891789696731340812) (lf 6510321745) (lf 6510321745)) (node (lf 70926889607277) (lf 140750642741316) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1368103) (lf 1116999921246863400) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1116978477548339228) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608413863) (lf 1112511166905303108) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358904001) (lf 8707745996286051516448) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 147336437276676) (lf 3547567) (lf 999920069864292432) (lf 147336437276676)) (node (lf 1369129474381414440) (lf 1026943869671735392) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839052823) (lf 1144024268192858158) (lf 5839052823) (lf 5839052823)) (node (lf 9298240007367613317292) (lf 8781541966586139164680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416393353) (lf 3252619) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 109962438246440) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 9150593983432754987092) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566517) (lf 8781641047976964751372) (lf 8389566517) (lf 8389566517))) (node (node (lf 53328528793629) (lf 139651064135806) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953526449) (lf 1144050654458658936) (lf 12953526449) (lf 12953526449)) (node (lf 1153045214564941984) (lf 11811577904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050869) (lf 129757136912476) (lf 17249050869) (lf 17249050869))) (node (node (lf 31339370061833) (lf 131953072824366) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925325) (lf 1117024659453181980) (lf 1925325) (lf 1925325)) (node (lf 132506789404901) (lf 135805256138832) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770504547611443392) (lf 8781650066171335786528) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 999895880608383024) (lf 1597575)) (node (lf 3959808045) (lf 109964250579008) (lf 3959808045) (lf 3959808045)) (node (lf 5436465223) (lf 6862972514117985091624) (lf 5436465223) (lf 5436465223)) (node (lf 8855486620552901755048) (lf 8117197971152999383048) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 3211601) (lf 1204243) (lf 1204243)) (node (lf 8855301943827363070096) (lf 131956831969382) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1549304248956272724) (lf 1144024268998164538) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8855513644349823500462) (lf 122055186694156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1279072873855819802) (lf 3309953) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 16979959965) (lf 1035923581471342638) (lf 16979959965) (lf 16979959965)) (node (lf 140202833862875) (lf 1135043461646352504) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658034793) (lf 130852219371546) (lf 8658034793) (lf 8658034793))) (node (node (lf 123705863938201) (lf 1026906486276390940) (lf 123705863938201) (lf 123705863938201)) (node (lf 1459221260487139394) (lf 8486340027006813945880) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 130307766132963) (lf 16577708126) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358756543) (lf 8707655920994969059354) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 990899676335702084) (lf 4765048839)) (node (lf 15906250925) (lf 1144021520621748288) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 9372080988917983051816) (lf 5839167571) (lf 5839167571)) (node (lf 16846282987) (lf 130851011411976) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 3277151) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 774702708455473176) (lf 1515699) (lf 1515699)) (node (lf 14967087323) (lf 1080981571198697536) (lf 14967087323) (lf 14967087323)) (node (lf 1153054011731837104) (lf 9445453618654073847820) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506840682637) (lf 9664225332) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341871) (lf 1116998270368809024) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 990866692798906376) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8523833403) (lf 122057602613296) (lf 8523833403) (lf 8523833403))) (node (node (lf 811043) (lf 1116979578335592478) (lf 811043) (lf 811043)) (node (lf 127007486189767) (lf 8486511163792654336024) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229124) (lf 1112496871911751728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889590849) (lf 8707908122574102265882) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 92919001391241) (lf 3424567) (lf 1153030364848586822) (lf 92919001391241)) (node (lf 130853696299174) (lf 139651399639166) (lf 130853696299174) (lf 130853696299174)) (node (lf 64327672045637) (lf 9298276000423524368428) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057823917) (lf 7305703361494888349704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2214797335) (lf 3260781) (lf 2214797335) (lf 2214797335)) (node (lf 4362543157) (lf 1035913685866692636) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 1117015866312949856) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056371) (lf 8191246158425383026700) (lf 2056371) (lf 2056371))) (node (node (lf 122608365609119) (lf 125353990381668) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862534705) (lf 1035951069262037088) (lf 70922862534705) (lf 70922862534705)) (node (lf 53332555735073) (lf 135799081926668) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658419804) (lf 127556637229126) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11342766243) (lf 1008900883859898412) (lf 11342766243) (lf 11342766243)) (node (lf 1044945627757707400) (lf 8265006121918684200988) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266394278) (lf 1153057307447263300) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751809) (lf 8781541979780278698016) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 95118293082253) (lf 3260741) (lf 1153042459476590672) (lf 95118293082253)) (node (lf 106114751783057) (lf 131956428857440) (lf 106114751783057) (lf 106114751783057)) (node (lf 122609976533143) (lf 9298167915131978907694) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826438291503) (lf 8707854069482969071624) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (node (lf 1116998273120665752) (lf 131952670801960) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8265136760400524181660) (lf 1080989269256601686) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980582645) (lf 8781650055176219508748) (lf 16980582645) (lf 16980582645))) (node (node (lf 35736342732825) (lf 878307490654584856) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559281) (lf 7895909108658213191704) (lf 17248559281) (lf 17248559281)) (node (lf 7181475939) (lf 13154803780) (lf 7181475939) (lf 7181475939)) (node (lf 139104664527069) (lf 129757271130206) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10920940896786848227366) (lf 107215269134388) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925327) (lf 9150341752166807830558) (lf 1925327) (lf 1925327)) (node (lf 136905372803303) (lf 140754065293392) (lf 136905372803303) (lf 136905372803303)) (node (lf 3514795) (lf 8781713116566119088160) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 8191237171017337569328) (lf 286725)) (node (lf 97318121824393) (lf 16107724852) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794187) (lf 8264979101420431556638) (lf 1794187) (lf 1794187)) (node (lf 128108608430249) (lf 1153057309057876060) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828892453707914) (lf 3227975) (lf 8707863122861712195676) (lf 918828892453707914)) (node (lf 132504104607917) (lf 1117015865977405536) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798001593970114710) (lf 1035930175722176564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192090855) (lf 9445732839631948070920) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856923) (lf 864785696119324716) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 1080990369439334496) (lf 1826911) (lf 1826911)) (node (lf 16443547861) (lf 9445795892225754628108) (lf 16443547861) (lf 16443547861))) (node (node (lf 10625756967207516209176) (lf 1008913529116033048) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9445602264933327044768) (lf 7895918115857467949080) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8634112179769926238370) (lf 13288529990) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2089087) (lf 140753058660456) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3359007) (lf 8560280138883256778800) (lf 1597587)) (node (lf 1342130966965354530) (lf 1026926277485690944) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449862223) (lf 131954818482216) (lf 7449862223) (lf 7449862223)) (node (lf 7315742819) (lf 9445363544462503018504) (lf 7315742819) (lf 7315742819))) (node (node (lf 10403111059) (lf 3211609) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 136355549569144) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1080987068354265146) (lf 1794139) (lf 1794139)) (node (lf 141303419363565) (lf 6493947545257412608012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506840682651) (lf 107212853870620) (lf 121506840682651) (lf 121506840682651)) (node (lf 138550948757660) (lf 123154966773812) (lf 138550948757660) (lf 138550948757660)) (node (lf 140202833862815) (lf 630578722608611336) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315284712) (lf 10738073632) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123705863905425) (lf 878296495940796446) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840344261) (lf 1008916277895102488) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789637) (lf 15838666860) (lf 15369789637) (lf 15369789637)) (node (lf 9445881521099733975230) (lf 9445615755937240875034) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 8707854102468317904964) (lf 13356032135)) (node (lf 15906218125) (lf 123158725681248) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 9371810775139363586092) (lf 14295916691) (lf 14295916691)) (node (lf 68726792429613) (lf 693629114774667272) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3391845) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 711654512695427100) (lf 1564851) (lf 1564851)) (node (lf 16846151899) (lf 1117024661869101120) (lf 16846151899) (lf 16846151899)) (node (lf 1007667) (lf 8191147079233580695564) (lf 1007667) (lf 1007667))) (node (node (lf 14832345229) (lf 107215269789760) (lf 14832345229) (lf 14832345229)) (node (lf 17114341567) (lf 126457260146790) (lf 17114341567) (lf 17114341567)) (node (lf 53332690051105) (lf 12013633548) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971))) (node (node (lf 15369347235) (lf 878307491728326696) (lf 15369347235) (lf 15369347235)) (node (lf 8486466157489772093634) (lf 6420223628153316507676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108203214782563847118798918) (lf 1071955129416925232) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304359002353) (lf 8191147090228696973344) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 900803498022609030) (lf 3440955) (lf 8560289158177139441734) (lf 900803498022609030)) (node (lf 26941189365801) (lf 131955624009812) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 7822257252446690033710) (lf 14832804037) (lf 14832804037)) (node (lf 139104127590573) (lf 8707745983091911983112) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410057) (lf 3482023) (lf 3825410057) (lf 3825410057)) (node (lf 4362543129) (lf 756691608480841758) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 1117019164847833190) (lf 123709890978005) (lf 123709890978005)) (node (lf 2007157) (lf 999876089399083020) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104918) (lf 16107307075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806492703664705503264) (lf 131956697333860) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 70925010214945) (lf 1112518859728715788) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224768221) (lf 14898937936) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15503515811) (lf 1116999921515298860) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 1080981568782778396) (lf 876623) (lf 876623)) (node (lf 66527500755045) (lf 1112518863621029958) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303956250817) (lf 1153009474127659040) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 891809488611885104) (lf 548871)) (node (lf 12416524425) (lf 109964250529850) (lf 12416524425) (lf 12416524425)) (node (lf 15906480325) (lf 8412724190796216795166) (lf 15906480325) (lf 15906480325)) (node (lf 136904835899593) (lf 1153057309863182440) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 97317584773257) (lf 3244363) (lf 8781713149551467921500) (lf 97317584773257)) (node (lf 132503030800529) (lf 1144037463741677664) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120967255) (lf 136352864600116) (lf 8120967255) (lf 8120967255)) (node (lf 140203907735759) (lf 84671790792716) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 8043618171440365453450) (lf 3539325) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123835) (lf 131952939237420) (lf 16980123835) (lf 16980123835)) (node (lf 69825498701855) (lf 1144046261780856928) (lf 69825498701855) (lf 69825498701855)) (node (lf 974935) (lf 107762474844186) (lf 974935) (lf 974935))) (node (node (lf 106113677910169) (lf 1116999920173121560) (lf 106113677910169) (lf 106113677910169)) (node (lf 680003) (lf 6862972505321892069400) (lf 680003) (lf 680003)) (node (lf 64328745951333) (lf 974928) (lf 64328745951333) (lf 64328745951333)) (node (lf 115457138711704186634616894) (lf 8560009910810986151962) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630585349) (lf 3211553) (lf 8707908134668730171440) (lf 4630585349)) (node (lf 7315267629) (lf 131954280783936) (lf 7315267629) (lf 7315267629)) (node (lf 16040845519) (lf 9150593959243499175976) (lf 16040845519) (lf 16040845519)) (node (lf 909419) (lf 107761266884616) (lf 909419) (lf 909419))) (node (node (lf 14295474329) (lf 3178845) (lf 14295474329) (lf 14295474329)) (node (lf 1387172460663054386) (lf 1135043454868357240) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6241869851) (lf 1117024661466447930) (lf 6241869851) (lf 6241869851)) (node (lf 141303419363505) (lf 6493974566855176880140) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537361549) (lf 107213659177000) (lf 10537361549) (lf 10537361549)) (node (lf 4362592303) (lf 1008908580776837178) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 806241099449761800) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153058410315186360) (lf 129753110380576) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8264866511433774596240) (lf 864777999202385950) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1026937276696404162) (lf 7896161310237346398232) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 134705812644037) (lf 17180917811) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023841401) (lf 1044919782925271066) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1188963496369373188) (lf 3391797) (lf 8781650085962545086532) (lf 1188963496369373188)) (node (lf 7449485359) (lf 16107765899) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 1080981569856520236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788191944845590572) (lf 7231844327605877866504) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642899) (lf 3424615) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 85771571068956) (lf 1564823) (lf 1564823)) (node (lf 9224371956933029675162) (lf 131955624050772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007267) (lf 7305793435686459179020) (lf 2007267) (lf 2007267))) (node (node (lf 52229017165851) (lf 116557897359444) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819226783) (lf 139651399680126) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 1112473779751305228) (lf 70925010329681) (lf 70925010329681)) (node (lf 16846119099) (lf 127556503011396) (lf 16846119099) (lf 16846119099))) (node (node (lf 15302197410) (lf 1026913083346157608) (lf 15302197410) (lf 15302197410)) (node (lf 8486466157489704943750) (lf 1080959578549895196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643271) (lf 990899676335603763) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969569) (lf 8117450185926272122912) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1155211) (lf 3408193) (lf 9445777909713082318918) (lf 1155211)) (node (lf 1369121227842879528) (lf 131955758227542) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 9150422825756193669166) (lf 1761367) (lf 1761367)) (node (lf 8855504637150434525356) (lf 8191246156226359771144) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954929289) (lf 3473779) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639513) (lf 131951999713310) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 8265105231896812109908) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131061) (lf 8191345237617185357836) (lf 8121131061) (lf 8121131061))) (node (node (lf 1318945) (lf 138548129915004) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 138554572406908) (lf 12953575585) (lf 12953575585)) (node (lf 141302345474209) (lf 12013797408) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980599005) (lf 17180917840) (lf 16980599005) (lf 16980599005))) (node (node (lf 1384489) (lf 1026916381881040942) (lf 1384489) (lf 1384489)) (node (lf 1695949) (lf 1080987066340999196) (lf 1695949) (lf 1695949)) (node (lf 1621361843598311524) (lf 120958292295760) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482770506747171700928) (lf 8781641058972081029152) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 8707755012281399296048) (lf 1138823)) (node (lf 128104984289417) (lf 1026922978950807610) (lf 128104984289417) (lf 128104984289417)) (node (lf 15906480269) (lf 9150620975343705309214) (lf 15906480269) (lf 15906480269)) (node (lf 132506789159081) (lf 7231754255613330292744) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96767761850508) (lf 3440975) (lf 9445795942803289505896) (lf 96767761850508)) (node (lf 8855234388183685070992) (lf 1135032459752079460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6510256153) (lf 136355548954676) (lf 6510256153) (lf 6510256153)) (node (lf 140203773452463) (lf 108861046964236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521691) (lf 3441023) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953428125) (lf 109962840899630) (lf 12953428125) (lf 12953428125)) (node (lf 105784551419033653416149022) (lf 1080990369707769956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2023639) (lf 122056126218266) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454623) (lf 109961632899100) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 900822190256504856) (lf 1728707) (lf 1728707)) (node (lf 13134568226422340206660) (lf 14764925020) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 141304358985951) (lf 792718202181648410) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2617319431) (lf 3408169) (lf 8560181070686570725444) (lf 2617319431)) (node (lf 11879686285) (lf 1135012668542779456) (lf 11879686285) (lf 11879686285)) (node (lf 184724396580942) (lf 1080990365681238056) (lf 184724396580942) (lf 184724396580942)) (node (lf 15906726115) (lf 122054918258696) (lf 15906726115) (lf 15906726115))) (node (node (lf 14228357266) (lf 3342685) (lf 14228357266) (lf 14228357266)) (node (lf 417831) (lf 1144052853146370172) (lf 417831) (lf 417831)) (node (lf 6107586587) (lf 1117002671636545600) (lf 6107586587) (lf 6107586587)) (node (lf 141303419314353) (lf 8191075021639542636556) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1319069) (lf 95667175841838) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 1008911879311720512) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161194654) (lf 98415418146824) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8389615707) (lf 108863462883376) (lf 8389615707) (lf 8389615707))) (node (node (lf 8265006124671490523280) (lf 1008913529518686238) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027664488512300269574) (lf 1080981568514342936) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 990890334647713818) (lf 16443613413) (lf 16443613413)) (node (lf 70927023808577) (lf 8707854079378573721626) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 84122371432583) (lf 3522869) (lf 999907975236288582) (lf 84122371432583)) (node (lf 131404458762415) (lf 136352865214584) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 9371954890327439704108) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104127639725) (lf 8707583853505326350344) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7895918115861830975622) (lf 3178861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 963856091828633628) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 1117010368754810966) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023635) (lf 9445615748240659480588) (lf 2023635) (lf 2023635))) (node (node (lf 105014166282395) (lf 123154967126112) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 131955757809750) (lf 1581121) (lf 1581121)) (node (lf 8657838173) (lf 891789700019830796) (lf 8657838173) (lf 8657838173)) (node (lf 68727732019293) (lf 13288210502) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3154452519) (lf 1135014319756378152) (lf 3154452519) (lf 3154452519)) (node (lf 128106595131529) (lf 8486340029205837201436) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407143526599) (lf 1112516664463523908) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358772929) (lf 8781532972581023940640) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 147337511018500) (lf 3178821) (lf 1044956066809086032) (lf 147337511018500)) (node (lf 106114751783081) (lf 1026943867054456899) (lf 106114751783081) (lf 106114751783081)) (node (lf 122609976631495) (lf 8486511175887282241582) (lf 122609976631495) (lf 122609976631495)) (node (lf 1957999) (lf 9445624753240890982408) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 3375481) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 1008898685172187176) (lf 12416524441) (lf 12416524441)) (node (lf 139103053717709) (lf 8412724221582542372950) (lf 139103053717709) (lf 139103053717709)) (node (lf 7852564565) (lf 9445723834631716569100) (lf 7852564565) (lf 7852564565))) (node (node (lf 35736342749209) (lf 878296495538143256) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526433) (lf 1144052853481914492) (lf 12953526433) (lf 12953526433)) (node (lf 140752589668512) (lf 12013928496) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224653533) (lf 130856648556636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57727649128457) (lf 131954482987054) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679499) (lf 1135039057962696732) (lf 1679499) (lf 1679499)) (node (lf 136904835916005) (lf 129754385449040) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482761497348356702400) (lf 9445732852826087604256) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204363) (lf 3162395) (lf 1044931877553176624) (lf 1204363)) (node (lf 7181033517) (lf 954870336271843392) (lf 7181033517) (lf 7181033517)) (node (lf 6376005711) (lf 837761893560385576) (lf 6376005711) (lf 6376005711)) (node (lf 9150634525732254580904) (lf 8190984947447971807240) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812127763) (lf 3244369) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 1117019164512288870) (lf 434227) (lf 434227)) (node (lf 1549291054145634328) (lf 8486457139288823463994) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9372026984762365821102) (lf 127552744914956) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1279072873855819788) (lf 83572548526104) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 105565599924380) (lf 131953073455150) (lf 105565599924380) (lf 105565599924380)) (node (lf 123710025162959) (lf 1144050660901109880) (lf 123710025162959) (lf 123710025162959)) (node (lf 8121032761) (lf 140747824168986) (lf 8121032761) (lf 8121032761))) (node (node (lf 106113677893777) (lf 1116999920441557020) (lf 106113677893777) (lf 106113677893777)) (node (lf 1459212463387459588) (lf 9150422813661565763608) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108474425541) (lf 15570722920) (lf 128108474425541) (lf 128108474425541)) (node (lf 140204578824415) (lf 7305793443383040573466) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 999906875724660804) (lf 10134560903)) (node (lf 130304007577741) (lf 116561655914580) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 900815594528817196) (lf 6107603027) (lf 6107603027)) (node (lf 1941613) (lf 140746616209416) (lf 1941613) (lf 1941613))) (node (node (lf 5838675991) (lf 3318163) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 864774701003046936) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 1080987068756918336) (lf 14832853203) (lf 14832853203)) (node (lf 1153054011731804336) (lf 7231916387398939181068) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14832378013) (lf 13087408180) (lf 14832378013) (lf 14832378013)) (node (lf 8523341855) (lf 1135012668878323776) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1071955126732570632) (lf 1843297) (lf 1843297)) (node (lf 8255135803) (lf 127555160834096) (lf 8255135803) (lf 8255135803))) (node (node (lf 1368227) (lf 1116999920575774750) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1080987066072563736) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 98418102501424) (lf 1892455) (lf 1892455)) (node (lf 70926889394241) (lf 7231916398394055458848) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110511187435657) (lf 3473719) (lf 8191345269503022563398) (lf 110511187435657)) (node (lf 130854635831471) (lf 139651400097918) (lf 130854635831471) (lf 130854635831471)) (node (lf 121510330785989) (lf 9372062976718496792620) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104396091597) (lf 8117360100739585015816) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1677910025) (lf 3309933) (lf 1677910025) (lf 1677910025)) (node (lf 3825639465) (lf 131951865495580) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 1135030264822464608) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1859795) (lf 8560181039900245147660) (lf 1859795) (lf 1859795))) (node (node (lf 122606218076311) (lf 125357412974692) (lf 122606218076311) (lf 122606218076311)) (node (lf 70922862469153) (lf 131956428898400) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010313249) (lf 990890333708189708) (lf 70925010313249) (lf 70925010313249)) (node (lf 14020102025499227619436) (lf 129755660517446) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 11745435815) (lf 1026915282369413164) (lf 11745435815) (lf 11745435815)) (node (lf 1044945627757707400) (lf 9150449837458353291292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076843046387410583718) (lf 108863664291910) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224686305) (lf 9445624766435030515744) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 112711552868493) (lf 3293509) (lf 1071978764487606352) (lf 112711552868493)) (node (lf 132504104607919) (lf 131956428505155) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951430) (lf 9371954891426951331886) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13503584176538450182222) (lf 8781641045777941495816) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1116985076229275688) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 1080990368768245846) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16712114405) (lf 9445732841830971326476) (lf 16712114405) (lf 16712114405))) (node (node (lf 53330676293661) (lf 109961364463640) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559265) (lf 8264843990133075312664) (lf 17248559265) (lf 17248559265)) (node (lf 106993846205060452603936802) (lf 13154312260) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 16980549869) (lf 130856782774366) (lf 16980549869) (lf 16980549869))) (node (node (lf 10920940896786378440712) (lf 13423370292) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695883) (lf 837756396002246686) (lf 1695883) (lf 1695883)) (node (lf 132506789404873) (lf 1112516666074136668) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 9445795903220870905888) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 8560172052492199690288) (lf 548869)) (node (lf 12416589993) (lf 136352529055796) (lf 12416589993) (lf 12416589993)) (node (lf 1925259) (lf 8486340030305348829214) (lf 1925259) (lf 1925259)) (node (lf 136905372803301) (lf 1112519964743286878) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 88520417976457) (lf 3293511) (lf 8781650099156684619868) (lf 88520417976457)) (node (lf 132503030833297) (lf 1135030260728823904) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510272597) (lf 1116994970222805044) (lf 6510272597) (lf 6510272597)) (node (lf 140203907735787) (lf 9445777875628221857800) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6862900449933387776138) (lf 3391869) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004372998078618) (lf 109962706681900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 9150621011627589025888) (lf 69825498701915) (lf 69825498701915)) (node (lf 991351) (lf 9445804899425009385484) (lf 991351) (lf 991351))) (node (node (lf 88521357631633) (lf 131951597019160) (lf 88521357631633) (lf 88521357631633)) (node (lf 1597507) (lf 6862945483724127797272) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 16577511494) (lf 1876069) (lf 1876069)) (node (lf 70927023726687) (lf 130857722298476) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597603) (lf 3440927) (lf 8707854091473201627184) (lf 1597603)) (node (lf 1342130966965370914) (lf 1026927930309902400) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 12322920488879407095878) (lf 8265105207707556298792) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 8255283307) (lf 84671522357256) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161207443) (lf 3227993) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 138554572365948) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 9150593969139103825978) (lf 6376104027) (lf 6376104027)) (node (lf 132507192107185) (lf 7231817308207136849932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10537361549) (lf 86871083409438) (lf 10537361549) (lf 10537361549)) (node (lf 138551351410844) (lf 16107307060) (lf 138551351410844) (lf 138551351410844)) (node (lf 140202699612375) (lf 1112466082901360648) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445854497302812360888) (lf 120957017227296) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454617) (lf 878297595452440606) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 131954818351128) (lf 125908377215173) (lf 125908377215173)) (node (lf 134706081112293) (lf 16577822828) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881518900173848766) (lf 891797393983979546) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 891803995751907463) (lf 3244337) (lf 8781641078763290329156) (lf 891803995751907463)) (node (lf 1433647) (lf 125357748478052) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 1008916279237279788) (lf 14698602707) (lf 14698602707)) (node (lf 1639378441399517284) (lf 8117261021547782684680) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268893319) (lf 3457381) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 756690508969213980) (lf 1466535) (lf 1466535)) (node (lf 14967070875) (lf 1135039060378615872) (lf 14967070875) (lf 14967070875)) (node (lf 111830139851395718072385586) (lf 8560081960708442816524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 13422952587) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 16107765904) (lf 12819325103) (lf 12819325103)) (node (lf 6510338129) (lf 9396215820) (lf 6510338129) (lf 6510338129)) (node (lf 17114816747) (lf 13153992772) (lf 17114816747) (lf 17114816747))) (node (node (lf 15369347241) (lf 109964250382376) (lf 15369347241) (lf 15369347241)) (node (lf 7896134315035445444742) (lf 9150341751067296202780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 1112519961656279088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002337) (lf 8707655924293503942688) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 900812294115631238) (lf 3506491) (lf 8707863110767084290118) (lf 900812294115631238)) (node (lf 35737416622125) (lf 1117009268907638868) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482325) (lf 8264979110216524578862) (lf 16443482325) (lf 16443482325)) (node (lf 130307497500845) (lf 9445615746041636225032) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428900450345598984) (lf 3359091) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120705081) (lf 109961767157790) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 136355549610104) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389599349) (lf 1044912086343876620) (lf 8389599349) (lf 8389599349))) (node (node (lf 999903581619609754) (lf 16107724944) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788228421268019740704) (lf 1117018061578109028) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 141302345490653) (lf 1153019920293822476) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249050875) (lf 15570108496) (lf 17249050875) (lf 17249050875))) (node (node (lf 15503581351) (lf 878307492130979886) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 9150548916650155622428) (lf 876611) (lf 876611)) (node (lf 57731273498665) (lf 1112519963132674118) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956119745) (lf 8191345248612301635616) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 8117459201921619902512) (lf 286739)) (node (lf 15637881001) (lf 963877535123947578) (lf 15637881001) (lf 15637881001)) (node (lf 13758931085) (lf 8486511167091189219358) (lf 13758931085) (lf 13758931085)) (node (lf 136904835899561) (lf 76974940848136) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 792721505079361672) (lf 3260747) (lf 9445804943405474496604) (lf 792721505079361672)) (node (lf 132504104607889) (lf 131956697292900) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510272537) (lf 139651399532596) (lf 6510272537) (lf 6510272537)) (node (lf 140203907735727) (lf 87970325725196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043618172539877081226) (lf 3359103) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12550774941) (lf 1116987275252531244) (lf 12550774941) (lf 12550774941)) (node (lf 69825364451415) (lf 9298276029010826690656) (lf 69825364451415) (lf 69825364451415)) (node (lf 2040055) (lf 108861986488346) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954585) (lf 1134990678310223896) (lf 123705863954585) (lf 123705863954585)) (node (lf 811075) (lf 837753097467363352) (lf 811075) (lf 811075)) (node (lf 59930430971973) (lf 2023504) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457138711701987074490430) (lf 8707583863400931000346) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630618117) (lf 3277089) (lf 8781713125362212110384) (lf 4630618117)) (node (lf 7315234829) (lf 131954483134528) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580942) (lf 9298167911833444024360) (lf 184724396580942) (lf 184724396580942)) (node (lf 876643) (lf 108860778528776) (lf 876643) (lf 876643))) (node (node (lf 10470228114) (lf 3195229) (lf 10470228114) (lf 10470228114)) (node (lf 169332575739954) (lf 1135043458626453624) (lf 169332575739954) (lf 169332575739954)) (node (lf 6376087635) (lf 9298276008120105762874) (lf 6376087635) (lf 6376087635)) (node (lf 141303419347177) (lf 7231844329804901122060) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 121506572230797) (lf 94567664803884) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 109964048859200) (lf 4362592287) (lf 4362592287)) (node (lf 140202699514015) (lf 1112485874110955528) (lf 140202699514015) (lf 140202699514015)) (node (lf 2056315) (lf 130852622024736) (lf 2056315) (lf 2056315))) (node (node (lf 8265006124671624773784) (lf 878307491057238046) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026937276964839618) (lf 8265096191712208519192) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443580645) (lf 17181335680) (lf 16443580645) (lf 16443580645)) (node (lf 70927023841377) (lf 1071941381092147226) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1188972292462395396) (lf 3424565) (lf 9445732872617296904260) (lf 1188972292462395396)) (node (lf 61027123601455) (lf 16107765827) (lf 61027123601455) (lf 61027123601455)) (node (lf 1744981) (lf 1080987067414741036) (lf 1744981) (lf 1744981)) (node (lf 139104396091627) (lf 720650712538939400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546503) (lf 3457383) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 864776900026302492) (lf 2023615) (lf 2023615)) (node (lf 1810525) (lf 1144030867007455316) (lf 1810525) (lf 1810525)) (node (lf 2007251) (lf 8117450174931155845132) (lf 2007251) (lf 2007251))) (node (node (lf 86441664369572614550798358) (lf 116561319952468) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 1008922874427998292) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 806241099718197260) (lf 53332689952801) (lf 53332689952801)) (node (lf 9372081034554964132026) (lf 129755526299716) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15302230178) (lf 1026927928699289640) (lf 15302230178) (lf 15302230178)) (node (lf 128106595147973) (lf 837755296490618908) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777095) (lf 990899678147739716) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969537) (lf 8191237162221244547104) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1269899) (lf 3440961) (lf 9445795924111591833670) (lf 1269899)) (node (lf 1369129474381430828) (lf 1117010368419266646) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839151175) (lf 1008916279371497518) (lf 5839151175) (lf 5839151175)) (node (lf 9298240007368015970476) (lf 8560181037701221892104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10805780617) (lf 3506547) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 1144001176435408926) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 1080981572540874836) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389566565) (lf 8560280119092047478796) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022470681) (lf 138551552508028) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691323553) (lf 139654084034686) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589668572) (lf 10738393120) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719085) (lf 122060555403356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26940786663433) (lf 1026927929101942830) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679555) (lf 9150611967044938924060) (lf 1679555) (lf 1679555)) (node (lf 1621353597059760168) (lf 122057803939920) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 9482770506747171569856) (lf 9445723845626832846880) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 8781541988576371720240) (lf 1204359)) (node (lf 128105521160329) (lf 1116999922454822970) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097415308) (lf 1117024659587399710) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136904835670185) (lf 7305541231908302716936) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96767761850504) (lf 3457359) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855301943827497320592) (lf 1135032463510175844) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120868889) (lf 138554572242996) (lf 8120868889) (lf 8120868889)) (node (lf 9372026984762366017742) (lf 9395896332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 51129237069837) (lf 3473791) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980123821) (lf 1008901983707070510) (lf 16980123821) (lf 16980123821)) (node (lf 105785658228184424664121374) (lf 1117024664285020260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2039929) (lf 127553684439066) (lf 2039929) (lf 2039929))) (node (node (lf 88521223381137) (lf 109964250284060) (lf 88521223381137) (lf 88521223381137)) (node (lf 1859779) (lf 7896044216647034552344) (lf 1859779) (lf 1859779)) (node (lf 13134604255219359170628) (lf 16577691740) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304358887647) (lf 8117360110635189665818) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 8781541999571487998020) (lf 4764803079)) (node (lf 15906250925) (lf 1135014321366990912) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 1117024660258488360) (lf 184724396580942) (lf 184724396580942)) (node (lf 16846266603) (lf 127552476479496) (lf 16846266603) (lf 16846266603))) (node (node (lf 14228357272) (lf 3162463) (lf 14228357272) (lf 14228357272)) (node (lf 516119) (lf 1144052856904466556) (lf 516119) (lf 516119)) (node (lf 8255135771) (lf 1135017070146060352) (lf 8255135771) (lf 8255135771)) (node (lf 1153054011731837160) (lf 8560009903114404757516) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14832378013) (lf 107214061830190) (lf 14832378013) (lf 14832378013)) (node (lf 8523341883) (lf 1026926277821235264) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 135798813491208) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8389615675) (lf 11811815472) (lf 8389615675) (lf 8389615675))) (node (node (lf 1335331) (lf 131951999082526) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 9150548914451132366872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 882793492458659872) (lf 15906676933) (lf 15906676933)) (node (lf 70927023611969) (lf 8781641055673546145818) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92919001325703) (lf 3359031) (lf 1044943972181082182) (lf 92919001325703)) (node (lf 104465417232550) (lf 138551888011388) (lf 104465417232550) (lf 104465417232550)) (node (lf 6241820741) (lf 1117024660526923820) (lf 6241820741) (lf 6241820741)) (node (lf 139104396091621) (lf 8781370829800298774536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 3195245) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 1008892088102420508) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 1144031966519083094) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056419) (lf 891789697402585100) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326811) (lf 123154966773827) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738356162593) (lf 1144031962760986710) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321697) (lf 1112497969007476748) (lf 6510321697) (lf 6510321697)) (node (lf 70926889492573) (lf 120959567364166) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6912548903) (lf 783720902490964012) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325892) (lf 9150422815860589019164) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407143297191) (lf 1112519962998456388) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751857) (lf 9445615759235775758368) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 147337511141389) (lf 3195205) (lf 1062970465587003472) (lf 147337511141389)) (node (lf 97318524493969) (lf 1026943873429831776) (lf 97318524493969) (lf 97318524493969)) (node (lf 122609976631447) (lf 1080987067548958766) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438324327) (lf 990866690986868744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 828750302635278472) (lf 3408249) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 1026913083681701928) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 1080987070233313366) (lf 139103053717661) (lf 139103053717661)) (node (lf 7852564533) (lf 8560289126291302236172) (lf 7852564533) (lf 7852564533))) (node (node (lf 53328528793625) (lf 837753102903230488) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559289) (lf 6862891440528599253016) (lf 17248559289) (lf 17248559289)) (node (lf 140752589652128) (lf 16577331248) (lf 140752589652128) (lf 140752589652128)) (node (lf 17249050861) (lf 140752253354076) (lf 17249050861) (lf 17249050861))) (node (node (lf 57728185999369) (lf 1116999921649516590) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695939) (lf 6862945487022662680606) (lf 1695939) (lf 1695939)) (node (lf 128108608659657) (lf 135805658841168) (lf 128108608659657) (lf 128108608659657)) (node (lf 3252619) (lf 8707908125872637149216) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3195163) (lf 1062946276331094064) (lf 1335435)) (node (lf 7181131821) (lf 963877535526600768) (lf 7181131821) (lf 7181131821)) (node (lf 7449747535) (lf 8264979106917989695528) (lf 7449747535) (lf 7449747535)) (node (lf 9150666052578913616040) (lf 8559919828922833928200) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1237139) (lf 3260753) (lf 1237139) (lf 1237139)) (node (lf 483379) (lf 1135033563021803622) (lf 483379) (lf 483379)) (node (lf 12691900407449786155032) (lf 8265105217603160948794) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 9372026984762097385646) (lf 129751768203276) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805813403) (lf 107212585435160) (lf 10805813403) (lf 10805813403)) (node (lf 138551351525548) (lf 1116988374764159022) (lf 138551351525548) (lf 138551351525548)) (node (lf 140202833862871) (lf 1144052859924365436) (lf 140202833862871) (lf 140202833862871)) (node (lf 113643749955258445950943288) (lf 96767761055776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123705863938193) (lf 1134992877333479452) (lf 123705863938193) (lf 123705863938193)) (node (lf 1459221259480481796) (lf 9297996766251510611992) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241507) (lf 16577790056) (lf 15638241507) (lf 15638241507)) (node (lf 140203773386943) (lf 8117450182627737239578) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 1071964470836330564) (lf 11208302727)) (node (lf 1417357) (lf 117661167542358) (lf 1417357) (lf 1417357)) (node (lf 6107619411) (lf 9371729710346070769708) (lf 6107619411) (lf 6107619411)) (node (lf 68726792478821) (lf 5903651732698609958920) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 109961364504600) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 9150593972437638709312) (lf 16846135515) (lf 16846135515)) (node (lf 1153054011597586608) (lf 7305703363693911605260) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1286285) (lf 102264246198330) (lf 1286285) (lf 1286285)) (node (lf 12953575611) (lf 1144019868133081152) (lf 12953575611) (lf 12953575611)) (node (lf 6510338141) (lf 1153019920025387016) (lf 6510338141) (lf 6510338141)) (node (lf 17114833147) (lf 129754184122416) (lf 17114833147) (lf 17114833147))) (node (node (lf 1859747) (lf 1134993976845107230) (lf 1859747) (lf 1859747)) (node (lf 118210990497927) (lf 9150593950447406153752) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731273482311) (lf 135801497845808) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926620958785) (lf 7305703374689027883040) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261177481) (lf 3522871) (lf 8560280150977884684358) (lf 110512261177481)) (node (lf 1071961176731410598) (lf 963886881576763476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832804051) (lf 9372080991117006307372) (lf 14832804051) (lf 14832804051)) (node (lf 139104396091565) (lf 7305793433487435923464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 31338296188937) (lf 3211631) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 1116978479159509020) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 1144037464077221984) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1859763) (lf 8707754992490189996044) (lf 1859763) (lf 1859763))) (node (node (lf 122608365592731) (lf 126453502009446) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806208975238511067168) (lf 1117015862554853472) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8657838161) (lf 1112510063635562508) (lf 8657838161) (lf 8657838161)) (node (lf 14020102025499227619420) (lf 130855172161606) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11342766215) (lf 1026927928967725100) (lf 11342766215) (lf 11342766215)) (node (lf 127556839325832) (lf 1008916278163537948) (lf 127556839325832) (lf 127556839325832)) (node (lf 9076870068535266164902) (lf 135802974240838) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224686273) (lf 990879885126402080) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 774704907479523466) (lf 3342661) (lf 1153043558988234832) (lf 774704907479523466)) (node (lf 132503030849681) (lf 131956429316192) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108007568553951382) (lf 1117024660661141550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13503516619794991923246) (lf 9445723832432693313544) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738740763) (lf 3539321) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 783720902826508332) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811278492) (lf 9150621006130030886998) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16712114389) (lf 8707908114877520871436) (lf 16712114389) (lf 16712114389))) (node (node (lf 53330676293657) (lf 109964250251288) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 1080949682676662296) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 16577495108) (lf 15504023779) (lf 15504023779)) (node (lf 16980549853) (lf 140752387571806) (lf 16980549853) (lf 16980549853))) (node (node (lf 11879653543) (lf 123158389325876) (lf 11879653543) (lf 11879653543)) (node (lf 1794243) (lf 1008893184392462366) (lf 1794243) (lf 1794243)) (node (lf 132506789404841) (lf 1112518865097424988) (lf 132506789404841) (lf 132506789404841)) (node (lf 3383707) (lf 7305793455477668479024) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p40211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2544aa8751080a0fd427c894d09aa158480c5175a32601b40b6809512aa250c3de8bb122ea05fc8cf891ca32705b40369193234e10148d8816d23520e141a282cf1e861d441fa806d236e04448d0850108ce025439489690f5a25c28dbd1b102da15dc0368143012a24828d4d1b11e860bcc178816d23524654036809512d224743d689710a3e46d62488950a35346a48c451578682455a8d8d19302da01b48d891a6a34301bc03691a11d4a46ce08c8f96a3631fa40b6806d235f02544b151ad853e03ec17f51ab853e0bfa8d4d19302da01bc03681630a4246a404a895112860d0c3f3816112d20314248891ca35305b48c9806d230e469e04a8942a34b01bc8d1c2c1057a05828c3c06f230d464e0b6806d23463d0c3d8919322a602544b85193a32646224d4c32b066226a442a89c0a3471eac8c9816d00de01b404a918922a6058c28289710e121cc48d183310f1a247448782e5122221ac1b051a382da467a8d0c113022a3b0a8cfc06f018a058419481630a0a25c484c87090e621e348cec86b23372444487519386aa05b40368147065e464c3d5809522e6456c0568939129a0b6c37c9199855644ec1b05193a32605b42bb519382da01b48c991990ace02547a191730f621eec4b1897112d21c448768611128d46668c99197a32a46260b6806d2311465679d806f029a3c2a8c9c16d00de01b48a981630ace02547a187b112e128c60b38a30a3231c3c17b8726a31f0b341c2509980de03140b08939068642644a14877920621da8c6d105073d462e0368092a3130254493518786860e141608160a30b42d44055183871245ee017917b00e543ee30b90faa30303448bfc441090145f61c4807522f70e748bcc81510d221fa8bbc06d012921c6438887312192ec60b6806f0042007c00a83fd22ea058c296835102c22ec44aa817f123945d6493817912a945ce4938175123945c6036805f0125213e47d884e950f2444430498f950e05fc4c7516f869a095a8b6c4f322b724848ad8926a2d70a3404a51698bfe458a71fc1171c7d459e1338932a2cb250c4b487b512e1458e0f085dc86bf21b41af51618682458289cc70f05ee44e28b0c1dd04ea095a8afc70f0c1e1c9a8a8c70f2271440614f833501f61c1c17680bb220145360ee8256a1f30d3c34d4a2b94f62a843df8a2a95172a2c87c5101829e0ae48808826951745345454855869645423fec7fd10a94576388873f0f41456e0b88942954f2a9c3dd8a2aa2b325b43dd8942906f239441b5157870a455615f8256a2a701bc2928162a2a301bc8a7c2a30e960c1a545ca390f7e2a2a47cc8fb11f145363d987b51441452e347825aa29320dc47288fca28f213447b416782ce2a1c3dd8a2082cf1ee43df8a3482c7058c1668166a28b06048a1c80d120620b28a0c7fd10e13ece7d98eef02263fa2467c8e5119d239e38786fd227a0afc39347ff8ffe239c363513f909a206289ec57f0bb944ee436884d92122132156c74b0f4907c616e829d03e2431415648578ffe215c15c48c99222232289cc6fb0e4d44de36d82d69037035416b47fb8ff6206a856c2a3215944d615187110e961b8a558c01f03992ab65568ab10f6228c2856c74b215944ce3de8aaca26323244888832a25f08bc896c6290c95097639f87a284b7096c165825ca25706f40f5512989820422893c7150192110423f51258e1e1bf45db511f8e1e447a861c2b9218621aa5d9c70f1765448e38981e50b06176a890d1211eee154c7b651218abe15547b1511f85ee1bfc395511d998a346c3d88d1ca23704dc88cc46509f5020609d8080a22f1c142dd47d58faa0d143d2511585ea0862889c133222301b4040510f81ee056c16b510d85e2063407b510ba1c2163c469c87d0bde1fe63fc88d2a21301b412184150105441e86f90e1220b236443cc8f310f1440e209814101012296179872c908721dc48188a484a3094415c8843220323ec42d43c987260f2287fc70f21f543f6036840f010543ee17b872ca1f32ac454087b7146143de17782f5036543d638a86870812111c293874908fe0b343d250f38d961b6423550f1846a020a877c2f5019203da5dfc2a7019642ba2efc1e10bbd2ede17b872a976303140618533080a00a25d7cbaf17622edc2438bbea1db0be43964bb385f21caa5d7cbad176612245d74bad891a124c5d650eb83ce15fc2ed50e98dfa1c92873c0d10a5a0d4423f86d90f49439603a826d21c7203448188449077240441d50e18712163c016839e8fef01d440787f710f20e7a86fc58f0c91437640890db91c222ca420c7f91081436607780aea1af130c37150d58ef61b8a41ec9031079434e2638408a1a300dc02750cf8c5a093411050cd8df61ca2865c2f10709432648488e89103240444050c78c521922862c2b91096430e4888856a1830d0413050bf8412019a85ec83b1202202a85dc21100cd42e61f28220a16f03b416b50b59202207215bc8dd117a204a159c2b3056e0d8a859c4d50de21d7a858c42d0d3d42be38981e105ad42b61a58306a157070c01450a9881e0eaa853c7110d2a42960f385e09a3334642f38c36a14707842ed50a183c218141de85dca13f0b6c155c29d05554276064847e99ff1c2c3868cfea1370cac1968c6ca1330b6c1b050978af2171a0e0c1c100512e4e16d82e51725) (ReplayFast.packedGroup 6 0x4432919c811105e0612918c46308ba48b28c0c715230148be17c82d6a2b712ec8ad483190d220c2916d22b081145fe38a917ea45718ec31c86e2a453091c1115227883a3d62912d22320b2109482a5223883e10748345221845a192a90fc55509b5487609b84faa43707d4027521980da104c0405217804a102290ac0d7016146ee2b591baa4271e7c29b52118f2e1a72907c5692237102c88d520d872e1b8a905c54309bd20ee41d88d4a41303cc16b520781de019240ac869102948160c1882f91c220ba901c84504dd480648188aea3ff1c5424051fd91ae240c8fdc89b23f3158421c51f78a7a10e28fac4bb0f2e159c29b51f38ab210e28f8c565087147762b291dca3df0e4420785b1075547b603780a1225147ae01591daa3d3157c21c51e780ee479640a8869114610e28f1c02b00e9478621c827323bf212445051dd913610e28edc3e5239147661f883ed23af1c543888530a3ab0fcc1f685cf0d561a6a890c20d00d1234e469839e903b01cc405880d1202240c40e8803020200240274417a3aa102c20b9120a3ab157c20b8f528e431c8437151d18056013a20bc41723a2154c205841b1ead474620b841b1e894686356869c882f105c8d0840b08263a4a8e5c5611d5d46868d3840f234147062a985611f9946ee3cb8536a34f154c74c4417a376469c20f853d07e20fb4038855323961e5c29b8531239a1c5406884750ac2474420b8f271b263dc47b9837d02b647541e185d50bae0ef416b87670fde1fc417b82f900d21ab47198f39012647023b3c7670ee61b8a8ead1cd1ee20fcc1f686a10d2e091c3568f390462439471991d380820f441e451d187e20fb43cb85310e2a473429b83f308161de4790837d02b604f43f787f109fa1ab488f86ff0e562ecc15f81b50126010403483bd239f095c35051cd87e60fb435485cf0d2d472e7a8840b1ee947268e18074a37746ec8d8437186e20e0416b51c787de0fd48e2c2a7054a00a28e1c2b70c9547060fa8af2a37f154c2b08fe6a377102c8dd51bd8aa63bb28ddc41d0aa63dba872c02b03ea43928dac5cf079e0f228d8c41d1e9546a608b8be0a34f104420691a18aa63d22424c8bd1091467e3cb87eaa333228c45a843107c613728cbd1972332151c2a99088a333465c83d853f20fd465e2a4855f0aaa41ca0edc393215e0b5c1e483cb03b60ff42148029089211fa10bc21701e601a28cac40b08ca0ea28c4c1d7212d461e2ad843891bb22f446e5133881e021229cc2f501ed14d629c83f90a692ad61fd84030a652ab6346868708112a9e066847e855b1c441a582ac8f4b1c443d24a81814200a251cc2f7043128d65568a81146a1eb451c4a818f6a1eec55a4a31954e2a820b3ca3102ce44cc54051739d5a045c7e1516d85820af40b55165a2b225a28adc56909fd454e03a90fb902a21a44518432912322441f550cd85fa0c8284cc389005e10c41ce8bb190ee226a4cfc02f123b01d4430c4311043205443488a28e531c3c39446eb8dd620840ce81a3133d2086375891d0342069c4cf42ff853e1cdc19a80fb05fe046e43089111042046a4cfc01d015d24764b6899f1e861bac20283f500de00744aa87af12e2258c42a914b127e24cc5d884ff1242135c7cb891d031a02ba5d8c315043624ba52bc70f21f527064798804937f25a43dc89548e5b1c3c17986110e5926ee38d896893671c3c396499f86fa1baa4c7c25703ce1a5a48ec927126624fc07d821b12420c5449746eb9e3e135626a894d12da247418c86ea923b263c4a686eb02da267c4d989bb0dd605b43e4891d232d267e4dd84d5080a0fd48cf899e9377253426a896d131e2534375816d0fc226ce8c38926931f253426a801d1366263c0b991a112da255427680b49367253437584d5063225b24c7c921129b05b48bb491d880a0ff429b91a90a611bae26a816d129a1bac52b898e921f240c46b46eb976205b437591a5129a26cc036809502da01bc202816307fa14c4068816106920ca42828955128625c449f817f0e121cec487891c93671eac4d68a8a929b05b4036809509aa25b44a686eb00de05b40b18521234a2ec44d98f430fb225a48da891c93671eac8b289ad8e1e43324a6cbb112e21bac0b6806f018a05841a4893f0e761c2426a896d06520b3c0b18505129a243e3c6890f122221ac84c494d8f5646dc8b246eb97621354375894d135a45b451a49ad9e8613540b6840507fa26b48ca853b136645dc4b849b382da1ed48bb871522e625a48db896c935b05b44e089bf0f6a26ec38791b722a525363758f43176210141fe8537232a26cc4d687b713811bae5d8840507fa1bac29b91968dd705b403691a723621eac26a816d00da02548c4915b12da0cbc3ec80ad12d2253449c82e70dd646628dcd13b055546c60b6915380da02548b9498f931e28d25d8c4d502da01b45d89153012a25b43e3916c94af25b48d88a56976305b40368095176145b60b6806d012a45b42bb51b785f243328d8c06d00ba023a8d4c06f0686464e0688160a2eb184c8c84bb19762250a4a8c3450fa60e1226ad19302da01b404a895522ea13544a8891c89ab46a405684d4a32f05b40378163232d2546036816d012a01bc0bb918906860584068848f12a146a6036816d012a464c3a8840507ea24848cfc4ff234113568c9806d02da)) (q (ReplayFast.packedGroup 6 0x2006400888107694bce45684dca5e34a9c03152ef846a01fa976c40f22214bae099807ea5d3100c34b52e7822e01da2e5c1bf0b954b9600b8019039a0e9c05952e39182232a970c11f06fd127e38b80d7093d4b7e01792dd88ae0e7296dc1bd00514b6623086e2a5af17542c252d587d2137a969c11f22e14b462d285b90dc54b3e26388f2a187430c1b152cda2821b1a965c7970fe103b60768204a59301041e88066802342d4256801102014b1e85a84ad02060046008885aa58b17041db52c385fa08921bfc0a102110dbe1b7837ea53b00ac039527381de018a91cc40b24714956017839ca493056416b52258c52216a911c3cf10d1484e21591f58b9e1a6a8ddc37f00c546de11891e2a36b03a407882d6a31310ac1e345cb8b3e172c2c25171814202c2887c4650816446c1d79235097a12fc2d286e2a203084403450f5804602ba109c5cf07910816102821305ad43c6205927c91a70e244695097818a443a5d6c68d21e9246e36992729223154c924490988364a72483c41b0865240e1c49254920308c48f548fb82de4402479c42d237523c6216921291df1c2c8c448ed80da43c2475c499175923a638590968b931c2c2e445c58e1617122e3c70b0b8d0e761c4839c87430e241d0439b87120e6a1cfc389073d1c7e383871e8f1b1c243c6478f8e121e3a3c4c7090f111e4638487908f171c243c543b387160eca1dbc38b076d23962f28ce6855f0a7415742a9853a0aa21dac38b0769238691288c78836488a45fc42b236921ce21691f4907321cc41c489391f6224a42cc8fb10b115f6481857c90bb240c42e44b9917e12e2213c8e5084d231647288c69183242447448bd9212241a45bc9091189218e484886290472424411488d92222232412c911104922ae45e891a8183238406048a991c222a2453c8f3114d2216479888490b7240442d4897920222da363c8f10d8d225647786c6912723ac363488f91da1b1a2bec8c10af912e645584b8884f225c213488d9126109a445c895084d0fae44783ea911322341f5485d91160faa42dc88907d50ae642e82b890b3216c15c481790b20ae2060c817018145a60378162a2c71c3c8db513380da44ca396c7e50e59457e1469170a27b1c4c8b14aa78e2645a2473c449154d0976388825c85ef0bdc8af45f58bea239a894c71322791f5638887d4a24b01bc89450e78e22439a876c70f21d943a638790e8914b1c3c4524bb78e1e2eda875c71321d5177e38985de821701bc085410780de041a086c06f0219043e037810e879b0e4c1e643c587260f123d0c7110f412e4e1738b92860f0a8c18347a98e221ea23d1c7110f4504260378108889b0e54226408580da021203fc06d00fd1cae387872a8e4f1c3c39347258e1e1c921d4c39107511e9e38887a68bbb1c4c2ee50a58e2642922f0c7130bc1176638985d8a13f1bdc84f50a38e26428a2edc7130bb50f2e1c983ca878f0e4c1e34585872e16121d6c3910759428638a90a0810701b4041509d8e2a427223ec71508f9121638a848488ff1c5423f44838e2a120a1d7c391075d26a619789a88c1f183c8924cff8e0e33fa854c39121514b0622784fa9177238445d52bf85ae03c405752bd90ee200a95dc20b03950ebe20584630b720eba95cc42b08114ade3c38d1ca51b12fc94652b5811a0104959c0ef2563082403152af87da0fe427d48e3917a238a92dc40b07570e441ef83aaa32b102c1c883b124b64652956c7870d0146561c89194a55704dc07781b4901b240c40652a181de4a821bfc37f254d203640692a8a54f00f495352a9845e01d28cac3df23290a661b78255053148660439218a54f00fc16b52a1a54202c2952c22f00f14a8e44d8903101a08bc03b52a1802e018a898d13103f54a7e8828648a53700bc94d529d80564a6a434c3912329202643488088103102c0368080a53743ec0395299842a01aa94bc03723a14a56070855703094a4e01b9274a1930ae436390c910b14a4610782d6a51f0bc4057528d897a1b8a3fbc02f0fed48969128421084641f2457c8af120620b40c1485f857221cc42f481f9206207a945c02301654a261ec861aa50f08440e8528583ea0142941c8032503240c406527f872a102293ec391075549ee0159264a4ef49dc0395279944628ec3d98a32916722cc470887aa1c712542704c3b8e921e9261cc02b03ea01d48718272903b00ac40e4c2f987230bc3d98c3aa4ef2034481880324eb038402652738dae18ec2ee86a0a4e32cfc59a87b3167549be2ae84dea3270d348c9526d8dc648ac1cb840889031c541ca8480a4d7001411048cd91f62332934c4410dc5499e35492668be3161c2f852678e461fb2932c1f521a123a647486c6801f003c0815263824e498605080b4a4bf00640e5525d80320722414c8bf1051496e23285b1075d2f662488bd8801f003c1125259800a089292bc39107aa465291cc39124714956017858f0fed494e2ab84dca4a30384028524f822649360a6854b249703840c0524987c6115c21c924789ba4916900889aa487226c8c348d791ae240c44d52418ab648fe08c91e6a47b00bc918d1e500e92016205923080a723cc402805180a60004028523b88ae460a881c06d2205463686f858f231948e623283aea4630e4491884f8a46f118c22e922aa46b0e441d7510d818a) (q (ReplayFast.packedGroup 6 0x640e754ad849a088a109c3d30082084aa55c39108161022a54c413027613eaa53c60f223e0eb2a52c7f30fe21bec5db47f787121fda26cc6f109b21d7a3e2c7310f1509763e2834f0d1e0972a51c7b129430cc41b1549f8d121e9aa4ec32f06c5526e55687a2a933227421954978c6619baa4ac73f0f49482e253920aa92712ec2168408a92310cca47c3e50c91523620f8432a87b0e2ca1e50b18f2e42c2a45c03729134b14a43d435120d521611a8084a9070464a19943e8f530d443d454818ab210baa3fc75109f151f631087510cdd51ee27d8503094a1d4442d88d50c952ad61fd8ab50a620d443d1547983720764110534f8c664d3c2045477906e21429f3d3e706fd51ce0fd94730b2551d6201866ca8e722dc41a5471880613eaa37c567260d51b60a08084a8d711a496c5469895a4feaa33c4c728cb049c1bf54638b62082c11a81d0a8c31584a2a9274a8bf516c410943ea8bb20548cc545b8056516608c8072a8af106c2b0929328ab50e42185307885a4c1a961c83d250218a4117885d00ea129400292c30219496641e92810c5208bc42e807700ea03f492c43eb87d6436c26d5453823e055c1bf534d8b564d32a28c70f0c314d7e105935ea89f1dd42b684ff289b100c3345447a502511c44d8430a89718dc31a8463289311743715447806e202c40788811382013424783b4a88b2374324544390b62262a20c08b222550fe2ad8430a87b4b143119400a877226421754399012228a868d0d1076d50de3ba84f8a75b16dc9d6525b8b6e496aa1ac885113950ce410807289c7491427154318c9250be46b8906a85b23744508432a85700aca14c907104201d2a13c4ad10b943462f390d0a24303cc89054258ace13faa11c429224d4fd61c993f4a843174c16b541f88520f228c6c389231950762638168a837022497752dd805a4b72a0cc6330d39505e22e847ea82b0124a02c869280a48e2a09c20d0402070404f82d6a823091c34d540f879e47baa06c0d7016522b642d88aca7a308b49e85253805a115c92988b30739502e211936ea81320240275407802e02caa02c5b107bd23fe42f88fea80712b49295401910a2222456c8ad24a548560169214a7ff480492953fd810a08d404b53fb8c5221729b3c3d526cd4fde09393f6a7f305049fbc23522654fd6215922ca7e718a41168220a7e318a411053ef91664c7a9f6c2e10e3d4fae27f84fb0e061d0437153e98e960d2c3d153e7869204329f2c8bd0eb94f8e044823d01054f8616d8858a7bf132c26485b38b4216cc37153dd8b6207329edc47119a5494e22b9252a7b30f4443453d7901e113c98453d581a2120a421c39d10861272979c4ad2762151485a92f2a7a703cc05753d18c52437a9e7c4b3279b109442d53cba70201e29e4c45f26fd4f1e00590cea78b122c0c053c3889247fa98fc545263d4f0609593bf814204329ded3bd252520069498037084211c440053bd90064a0494e53bb88ee11329dcc0a3276f11d422653b5845e19229d9c5b124714ec60a684b302014e5e2069396a75f4b4491a52c588464b129d6c23703a14eae23092d0a75300640e653a7a456434a85ec629045e089485e8076a5074a0c949538d87264e328b8c12b22e14e9603280692747082404a53a1808a0b5a9cfc6b10cd94d3e1cb934ea73b188c324539b88221dec2338500a73318cc869c06f21a54e5e2db9322a72b4e040395393845e240a109c42b04254e462a184daa71f10541218084a71b18cc95c5299811a4a629c5c47127094e2605080aea70f15b427f5385884617041d9538380ea4e068bc839ea6ff18dc31a86e2a6db10449b652b78e364ada9bec08d0b6e08dc10481cb003249ca9bdc47107694de6115862d23c64dde40a8890a1ab104420484ff0c6e43529bad28d0dc618dc20453738b5248e245cc85d11714dc61c8840d08114dbe316885ca6a74d4c93d536d8cda19c43ba86bca6d744a434d47c18f0e1c6c3e05215873a01342279214a6d307b40275367881a16a493e5339881a4ce28fac63308561a8c8fa5365837e17342c25363814611329b0c02303954d7e11b829aa6bb478c94191d0a6b74a049acc22b00e94d5e20685a10b660e9c94685010ca610229aac4c90dc54d4e4019281268d4d4646588b70b254d3e208866924ff1dec3b4928d24fe1b8a9a6c23704164d2e0e5802301614d26316885aa68b4d1493d53478456478a991c633046e4c8a9a2d28323c54d0e2db9238a6830834031533f840a018a3b7c76f0dc54cf63ba8668a67710341e893398b6e49f299bd0bd219d4cd6046933381de4c2a14cc23705314cc6045823d21f94cbe2db9234a65b0d2c3a587a8a65715fc2ed488f8b262314447532987da0fec3365327888211fa992c63326471a9c33653218c661a8c33651bb895a040a14cc6a7011a082414a82990536094c85b91baa63f129c26e50b781ea42da98ec47b01a94bee25392faa6372054039531991020eda98bc1bd04c14c5635893138b5619b2988c20903a14c3e20686b10b5219b28e6c79723994c361088062a6170f440208064a61321e41ce52e98d5223cc3cb92e8a60f1e5c29840cf8196033c0145305881e444a981c01700c94c0604592eea5ff173c1e252fd810e444a97dc53f09b9434e21690d2a5f31d5c32552f7a24e0f1a97ad2bd073d) (ReplayFast.packedGroup 6 0x23c50a96272c2d58a61438a8eac4f215454c8311152a0c245128a0106620b6c37982ab109a21b44a6c363129a2a3ab12c28d151d58861a38292a3170d1c12b49dd803e072cb10918a811f2774512895b00da007c00e961705060df418a81cd011e588e02d80aeac2f007c0e74a47948e27328afc6ff0c2d291e8af8a4693bb585c00f81cb2c4227744ad918b04ee086c4f6562192b6017c523561786561eac4ad8a8f2c2e21bc4a6836305b628024a6c2871299585e427962115260b9cb0b56218fae2a54500961f85b6587637982aaac370b9c373873706c621c6438875cac33184c87f56179402585637682aaac271f6c17989acac2304f4afe560f8412072ab06c6fb0e49582e42782aaac131cdc8d55607869e1e9ab02c7b10f1b1cc43c6513b855644ec1b15603868e1a72b00c01f21fe073299fc15902b64cfa8c2c6fd176523de3af88bd11ed04062568101230a01daaffc5010743161c22783a0abfb1de427f55fb8e761e32a89c6a72a2557e62c39394abef1acc3bb866eabeb1e04337488990f22222af9c393072a54f2af8c95912aa00a2af7c0d3077e45faaf6c7c3135957ae38d8b5eabd31bfc5d9479b8f36056c29b55e7859a11faaf2cb492bc743b487f806aabc308fca365551aaa201daaefc89b120d577608c8076abb708340e455d9810e4baaadcd5b90939575e032861500c5575648395d3a6b6226a895c2030ba644aaae8c02b2b9f01d4940889b29191dfe3bf86e2ab9b130c29844e185561be437984e0aa9300ccaa4404b8066012aae5c1272221572611f8082ab8f100435055c5847e0212a56c62d2959570e44e91f8ab8327049285439806e50e448355bfa48a137aadec401005156ee2388b52ab73229c44e55b7a1da2d22adac01922460f22ad9c7871a2156c602083c8ab5f15fc2ec55ad8e362d22a1cd439009d56ae219943923a156a64839439252d569e09a81b4ab4b04e49774153814a054c08455a3826a0df419355a18402567e0de81c8ab3b027c07580b28203045c080559b8412023414d554f8c5a553aaccc5b50b461b8aacbc58703a156562a094f4882f10cc20b8438ab270df41bc86bcab23107c20e904ca8eb0fc4a3a485f853e0cd442f558f83ae561aac6c1cd00460a94ac5c1bd257d562619e878eab0f15e42e450d1805a226c44c889d10ee22044e090d1073d561620f8434ab0744240cf938ea42f01bc2658305242d441e3149106ab0353cca7f557f8b5610541219320aafb0bf43a88324aaf712b408a8100aaf308b431484352aef235c3245575805a0e72ab9c3d524f9189e2bc858f0c4e4b8c4745479a8f223a2ab8c4110806193c280556f806e0edaab6c7510c8d55ae1188074aad30d74aa252c182224b02ab3c23123b54ef60158119277922ce1ce88b309b555962d5866aa1d717cc875556382324c6e26f88b5a63622d2ab0c1f523a154e62b080e12a71557e1e785b124f955768c28072aab7091c11355598eee19aaaabc373040e0a6aa1bc4bb0ace50daa6ed4dd00ed55561e79338a743010c9d05553881e0ea2aa8c821120d553e3c3867caa9b031429944378abe10daaa5c22b2479552601a8856aa8f4a2c0e755458ac60612aa1c86100e54ae61c992b8aa8315e4864553f822652fa97fc42b25fd54f606491feaa770b3415e80f6aa7301444e0889d087154dea9580b4a42f485c086553595be2b4c2448ad4a8ab51540265533876e50d42195531883654be2b08430aa5b02cca95c023039954a62a78430a80f501c0315527881648d2a92c1ed00a1548e3c0877f0b7554860a180b6aa3f14941a887a6aa3b0a3c04a857728db104ca36541fa3fe507c23f551b8e0e0bb405d8858aa3302a4014551780c218541ef551588fe23aaa89c237292d54462a38430aa1f173c12b869aaa030a8ca8052f5827a0c8a063c02d25ea542a061c0c7018600a2a86c39f176210c2a85c02d009954260178074aa0f00dc6c15505854e02d2a81c13d0ef213f2a80c13d06fa1de419054ff8b1e0e7aa7ec6a5292d166e2cd928ca72b00bc9ca54fb819a00a2a7cc5d50799335638987110d412ea639887c50ebe2e9645e891297472e8c66a8ba5091a2ea266ac491091e336a5d1ccd11746126466a54f78a8e53d620e8436a9e72ec421954f197620e6aa77c23122f953b620183f10d4a19a29f6c6ed27d953ae155876329d31ff4486517d805e45f2a73c40307f233e638987110d2d33ce02183c899e3027c0574ced9e7a3a444818f32975f180439548eb975e23ac676848f091633ca676ccf1092a33e2475c49711d6124467654e58422024aa71cc2519c217ac67354e18c46107c42d51a18f2e4682a21d4430869537e118864aa9bb437426e54db913610ca9ffd3ff1135536620e94d78a06226ca6a4503894e107442e44fd89fa0fc428154d58aa610c2a69c113046201daa68c02f28b1470e11791c300f1533e26381570a6553361be81b4a9970e7445984dca993151c84c533f811a4cfaa63c6290449531601b83b4a987154c22b843129832ec41ce54bf805e01caa5ed24508694f8e20a93e2a977075c2f381fc8ce71e9c3d082bd0d961ca230bc617176d19ae33583f30ce552e61de917f05a217723eac73f0a3e1f520f1c029238a078c16b54b78e821d0c20454b585f203daa59c33b0f1552c62f288e8a95f)))) (q (q (ReplayFast.packedGroup 6 0x3cca90572f8b7a5c02b96c5c12e015cae106820105ad5ca6124824b102d5c9e17e8226ae4b119c371572386aa0c8ab90c12902195c7eb5c839aae3b161c863451588e21452b8dc0c505ad4c6644c8001263153ce20d94f2ae3303ac04f80d4ae2f226c48793d0a85b50b49e8483b8b1e18a4116883b000a4a7ab8ac8a111c65c02b89c58f23f2226c48790c690774f4441d93f2ae23153c8df55c3889e0e6aa10c3d3042e50841e454ffa9fe21e4ae1570f8ae23362b80c62d2e015c3601181c8a18f08b48635125895a4492340c24d0d01449608a84dc814b03140529124ae170d742a88182ae1312b4a1f9707a9c22262b82c23f03914a4610192908a2b05342598514ae07028409480ae821713040855701849a19fab7fc13109f95bf60938a24aaef55dca9453c189824f02b7dc2a5039d5be6018936924bd437601781172dee437403c56f7895a5bd608b84deade704d4b78c379064d5bbe1f884030cdd55c6208866b2ae219c2b76c44108d510de20f8436add701e48bc839c9c9312b42538e48add3107c20d8e72adcf15042ac8e84adcb106c20e8e6cadc708ec3c0866a9fb7107c20d8fda9feb15042ac8ff4adc31c4c1e656df87ae019ab6ec23b2be94dd62089374ad170fb4b4556db8836434601b90d0ad0b5a14a9456d9883a5b5e259885aadab551c0e8952581ae54929e6c4a70c5a4f32b69c6b12ac95b4610381d09f5712b42538faaad9f0a8c19256cd854e0a8c08640cb81965b2e06280aea57b07440e781ed004602bc05a80d7089e014495e9574ad93153c2b29088ad8f00bc8a956c588ae45f2b61c3e508615b06050812901694d562659354ad7f4e04b2856bd873a2ec65d88438ad771074a6156b9889e02dab5bc3f12d6b100c3384911a9a20464940889b122250fab59c155142a4afab58c41f2c995abe0de81caad5b0f841e456ab804e0722b54c3ed07f619c2b53c31f02460c1ab52c71501a20b5aacfd59f05ad041618f8105064d5a8e3bb9494a8a31c4ca2856a1883e4a6ab4fc4110f025a7609e915aa55b1094956569b8b82553ab4cc02f2d0a241ab4bd45311315a561cf8bb12b2959ce0669672807f023401f48718f6221c2b49c11f271127768ae89dc8203045c080561b8f76586aaa7c4252a9d5a4620d943ea89f1044a275481883e5202979c11525e54ba621692e8ad1f00b493a5681846e5a02539c2e114e5580687496008f3715ac3cd5107845a441a9afc6b126bd4c76021931ca62b08dc98a457d871e15f2b0ac2e12c2958161989604ab4b022cad255fb866e57eaac7c5e72b1d53e621594f8975f1bfc5d755038ada540aa5ac0c929694b3e0ab92ce91df179c477529fa53e0e7a3ecc7d922c55a3620792348c7303248bf45cb8c72172a473c71511cd0bde37e82f6ad170fec33756898a7a13fa59fcb73167e1eec5ba5687ad0a10caafac4112be95a165d8839ead07153421a5681842a16ac0e8567f8982049427f539f8b0e4e7ab3ec35d04dd59ee115917cacf31e041025677873e2ec4a46567589a2191ab39c0c9015d59c643a92deacdf08acb21566d81de4b4a87cd0f90d2d59ae2bf85f9214559a625d84fb8ad213eab33ca152ccb46d405756638b620eb2960d255258252fab30c0892c55597e09591ecacbb0f4493e565b897e16cab2cc0372a1555be20d956e840b1304098850081db048c1808155020d00fe01f806501da019a01fc03f007a42dc102806aacaf0be439456558462594ea1f88212bb959460179358ac9f17045b4564d805e530ab25c42908115926a70943aac8f10c4b22d3fb1135139e2738408ac87113c8be5529883a54a2b20c3cd0e2e11b4250563f823248eab1ec4af0ebf1ffc482875eac7708c4481520d872a4832ae0c1f52b82203ab1cc87f10124a4a54ac1f5152a4382b1bc02d298558d61218670ac67098c04b56318b0e55e2b17c00d009d58b634f8648ac57103c4765629958212445a947258dfe1c92916c39108ba13949165627883e5896219880d901a226ab0bc22f285553962e08b44a8a70e2c253842110b5502634d869906a218ec9bdc5250f494cbe2639452a5b7270444e94d4a33b00dc5005147806e202c4408a00974b137420e94bc956310349974a9987a20ea254ad40910fd2a4e220847c951f129c9e6469f8b0e48e234cc69f07f61a62539d615228e4fb2523c415010928960508106942b0e4c02292da940310849bd49ed811644224eec7a7055a0d1419148718e6221c4a5149cd8dee0aaa4cdc6e90bd60bac38f498f880e0ff44c7825a92b703440b5494da33a1e3a047c95b129a023cb1289cc811f023c00f81ed0395253604789dd12b5023e4ad899b144a280454982e714e62a543dd9627142a0cac047886f1299023eb0b899b144a28045498a73152a1eec04789ed0dce0b9c47c871f151e178c35f49ed811e585c5008a93133628945398a950f763d0c373895b080e0fd431e8669153227b41348a469533096c8a5867515320cc439887c5174a1d72539ca730cbe2a3a539ca8f011e585c558895b00da539435f4a01811e585c4ad806d003e0734a7296009337023c4cd8a9305e61ca437f801d062a02d24cdca012c2e256c18b8309062a2a5450a8737133606a48bb499b93362a5437682e114e6242e3dc84d70ebe582c4855617ac52256a047c95b0f56) (q (ReplayFast.packedGroup 6 0x4120f1d621045200bc10598290b0e0e7c43c889d10fe20542d581c9003e006401196ab00e205b404898331c72369c7b4945b253a625c7b981110226555c14d8295015e3c641b580a503c55886b1096651e5560ee2c392bcaccb626c1149833026a5bcc1bc831d30763e043a28e371b3e4af432b959905360a5c05181ff2cc9626e114983300e2024409a96f306f20c743a2983b1f021e0403880911c6e367c7b892bd2b32161c0519395015e02d408b818b08860dfc78b5621845200bc10581d10b0e16ac1cf8879113a588410598331e5a3da4c4b980cac4300bc10581d10b0e0e7c43c889d0b5607240de8023311660cc0388091026a0de418e80af1b4e3da4c4b962123695a263c0841131326254201844f2d125af2c4cc781082219c236ac6d508d510de7ba84371eed625e355948d1f0d38fe71f8e50b12b1e04ab844b988de12e2c49c7290dfa0732c43c3450d39616e1299886b06718f4c2d9833045e5fee1048233005e0e64c3b982902225feac48c12906fd623e1bd829ab11b0c1c18f588b854a0722c44c0eb25e1621e12a82d6b10b2084a685883873e0e74c40c587089e61fe11981432ead61f60db81c8b0f726b439486ff0a0161e6039939522f6203c2c3844f138208ccb6a585bb06608bc41f807107320244119985ab0ef60a40e48023037e445c05a587586f60c9ac39d8292782117c233859f060a1b8ac38c6b530d961be2c39698b0db0dec149586ba2fa12544cf586981ae5c0ac33c561133d619620d802f2c49618e21c855f1f15618644e91e8b0bf1e1493887b50f6e2d7ac2ec2092dbd616e1f08b06b0b34f3c44c5839823e60e2c2bc751063d5b6eb6d8906b0ab08ccb685853af7e238cc28c8a129190d7e426835eb09f1d5cbb0584d84660a4ac25c01900c9612602083caaf27023485f5309a74211ec1e652b3811a4aca41fc22f005e0de411981352de20c743a882fd0c525e4c2c381cf004606dc05a8225089e4c2441f584786de4ac2c22c0ef0412497495858438c46191ac20c7110d3160fe25384da96cf1efc5b35707ae0e5232c1ed6b30fed60ee151831ca20b4414325583981424afac1bd0f503914a660779298b06b106c2175833845e60ca65ac7ad196959961a39664b067082c0178629253e5ace2c39828a5c313040a9813700de130497080a12d6560c62af923cb01b0de4c0653838b0e4e0ac17c041217d60b638787110fe560ae077808d04124ac4c13806ab05308cc0e8582780820f5ac12c4d30c8d608e11791e2b04306d406281b0b03f1d443fa581d84665bcac0dca1505ad60662279502b02f0f845a3581588365932c09d355021d604622794c1a98210cac07c6292f256036119829ab01716bc0e85809a2fa115c7ba5807ad8a3d8ac02c20b0c3d4b0694088772581600e08c926eae17044c0a6970aa4df1d5c93756eb805e13e427f844f02225baac00c7090e1619f2bffc4c1026213fabfec02f28515fee03c97f98b0e4e02bfbc7512fe5563609a958cafeb113cbf9c5692fa514562a58514a78b121c9e257f184621fdab7fc7792dfd5fbe3a897d2afdb157caa557eb8456267abf4d1cd09f15f9e20e8547133d5f9601797e380ea47ee94091fa8217049408557e1862e06babefc4212dad5576089955d27615f761ae8184afb70e5c0df8028a763044c9d857d98ea244babdfc41f2f7d5f5e20f96c6afab00bcac057d3827a13f2be8c6950a61574eae9948caf9f161cb6a57cd8bfe1ae2be5c41d21215f1696e84ad2f895f26051846aaf8f15a425d88f0af8b5e3443a57c385fa1d4419057c18d1e1a5430c57bf8c4619fabded0f3060d5eee31496d8af7347fc29d57b78aa65d24a1dc41f28754dbe9b7889aaf6b0e24b2357b187125ec2bd9c4a72f635914aca57afa9ee50d450057ad91ae10babd5c23f25d55a5eb4b9594af531c543888534af4f1d5c91057a5aeea10ca390c2d725221c8430c57a38abe3362bd0c135016d5e7e25993faaebf115c2a9838929ee226cbaf8502af3b53dc2599644af372274a7b57998a8e2d72bcbc8e707994d0607a9340af2b582c4325793873e4414326509d8882427405757918b0e073abc7c13f21ea5c12bc6c6230846216abc5c115095a494abc4c13f016e02d406b802300a207b4b82578788e228fabc2cb3916de5e0e1a287a6af03013402780d703da54b244ac503113512e625c8894aeff00b4ac05131894e4fea06fc8ef03ae037c898577d829a12cc28b577b8bae0f32bbcc4570aa65af2bbbc9072eeb226c43b9575113a270444c8881083653142459658aee75d9444d887725b95dc6016841b29855dbe4609728aedb06fc2c2576ba20a4886314922084e316f41e4421d843a09c2bb4c1ef26a15d9e21f92e2aecb154c21c542589765092bb1c5cf07995d86311864aaebf0fa443b92012ebb0e6c31f84da8e9f1e743a7575b804602d2bacc58707355d5e05a97558046073aba9c5e726a14efe09393bea6a315e49a885c691fb233c47e57519182232c477574f805a515aa06c09b28195d3611f81caae9721f446e93d0ae9312b4a7056498aa612b4b245747892229b2ba2c24d16395d0e3cb85670fe5452638f914903f95d0615281ccae7f08fcb9a573d854e02cab9dc55b20455ce621991dfa3be09b2b9bc3d7168d5cd609f807eae6703ac04f80b0ae63) (ReplayFast.packedGroup 6 0x291ac80c20b311563a60a098e8b1ff08d4a3658fd845263ea9eec2a527b963ee104988ab1f31e04b67555d88224e3293bc02b2aba044c0049276b1ef113c558412f825e639aa82c1412a0963d61c98041238963ce09898e6b1e300c401458ef82860c82c76c90f225d63ae15d82c9054e04fcc74c0f7015d639e26096cc80f701ec04a42b7856e4e72aadc2fd036e556ac6ec41f2472161c219889b121e6372c72c00729c1638e00694e0b1c300acb1354459026511491c572190165342182c0a1060a5c8227ad8d9001213d2c6fc1c92cd6073ac6ec6232769636e3a891c8b1b308cc18f507ba0f6151483f58d7913a635608889c1252d634eba48898b00b050c28045a78b0e570a2cdc5a70b354a262d58635039606f42f09288ab5f177cad79804a863188ca185451a8a24dfa7cfc1131f3d6346119820b31994d8e2369362b19f0fe4280528380564a0c95458cdae1a02d294bc02b006e4a5c02681ed01ae60dac65c20b0b6260a2c3cc20b30f158e62c39639073d632610585ab2649631e35998c2a8ff102c1d795270b0e1694323928d28fd63161ef9338afff1044bff556d8b0e55b2c27d48111ae613ab2dc4bd2cb52216442919cb1871dd433558c181425c82937c4ad022a49baa1ec423287962fe1c584a7280350048ce58bd8eae610ac5dc2fd30ad62e69bf9898b16f0444961c0a1258562d60008a00b167049c97658b187224712addc5712b7562be2b88b40ab671c6cad9579ba7162216442979ab15b0004a4454458b0e5112c55c0c9090562a62ba8d0cb14f235c9ce573584725cd2c51c4d10735353631693ce9a9735346a582d6b13f1594217588f883e107477d4fb582323ed2c42c0d7093955c6017928110ee01cc1cf839d022255c2c40c6370f4561ee11d987ab0ff6214b48587b8d66623abffc7812ffd1dfe3b6877ead93156cb6458458aba41ca89bc6d3226d60ee09a831c9c8f117c05180b09c7f38fc08c81131c8d30966738ce30bd2309290ec4112439601689181caaff706dc11257cf889e13ea970c13725c1029605280f10bc65fecc1980a5046638e4017807522fa203c22789c110f25f3c1cf56f3a83a0432b6ac20703fe0b5a0aac1550602042a95ec39f073a161c2279756a42b4d8490a517ba65e3c62052d833014a3dcc95e8f2d02324e542c3917b1c72548e1049828a2f760cc0528f7307124af4796811922f6113c9ca858729a2203c4e082292da94af6c198229257a611471c52bdb06602947b98229306603c42f18399026a61dc0f6983b005e0e7c9ca887f022e202478c986900a113d617e91ba814b08a407885e3073202940a1987e814b029407885e3073260ac09b98331c720e6407885e3300a3da4114802f06f25bccc3b877922724af47c485872a4659dc2c0987b2d323e1c27484ed09ea3d7451592b8b00b60ccc028f68b0ff0824c3b40a581e2178cc198399071202949ca988122f502960a18f2d0452044c78c80a530ed6016c19802f30fe6014c4f987b1e596016c029394b13f044cc4dd6c11e3161fe227839d2d7a21e42af889d1f1252343568f86b0f760cc01795031f1260141cf983d90f26182c02c58730fd5fe61cf839d2ae3161c2279570adcf3df41098f58ad1310747b7566585264d3e15f934ea89b18c4447544784766252992c6b10cd619b4992829b052a18d4b0990a50c314d3e15e82609cf30a4c0d4829482bf5b9c73c854d1cfd03c60af983d01e25a049a796c51ee1003e1f183e5001d4d3e0af983d01e25a047b3802f0476050c03a97f92d1103c6017815f01e238dc7b38075101e21e41cf85872502226c8be844f1b3e3674c1e839900e24b74bf3934d07c23dc47bc8f5b082212ec21484fb1e5602442b09867128e599420f934f1f0513ee25d813709f550460a68f10886f360c6c386e281e303c4c1e86b102be00bc03a917d1026203c22b8841138250447198f6324ea4a4cc33800b1eae0f9420c841f086e3dd2a08c02f02be01d44078879073e161cc4d983c886f18cc2e79411044103c6c1e86b102be00bc03a917d101e115c43c839f0b0e03c4b718f2681e300bc0af8075101e21e41cf858722fa115cc1e86b101e25b8c7b140f1805e01d44078879073e161c8be8457073210dc1ec80f11c663d5c9a6c41b288d03c622786b1300a1ac409b944f08224d340789163289a61ea21bd89f22fa115cbf38f6f089e10dc09a934c886f10a46cb8d93005e01d44078879073e161c940889b0d6203c407498a3086e629611d9558b1471ac431985cf30b61a6ac50c4030a01627e0178075101e21e4c4ec39f0b0e626e35896e2b12f107c7be584781de611ac1ed8331f02082c0af983cb0e760a4c13c1112bf1443688683269f6b044c7da411f823e02ba7c7cfeb022e3e3ab10c3d3078d078e077806b304e018a0afc1e3045200bcb1098731ece36746cf820930520724ad0858700465a149ca8f790222044c08c93d3015e3c5c7b880eb2cbe057c16b5873842a61ccc3cc5ab305161ce10a983330e65acc9ca58739b4e368c088811302323c647b9987324c158860f182292c423cacc22c08d30895996353842f083e3e0a5d8cbb1073d5886c198229042a60a40e485ab00324acc79640a5ae06029429c41e383c658841149833005e0e2471b8f8130f2044c08c8f171ee25c0cb2f8781221a))) (q (ReplayFast.packedGroup 6 0x33063d687b31981652e16486e108fd4b7e407887925bd0c162658304911f15ec44753878eea4e1a5d2c541094e2e92ca4d6ef09fd641644d890f0d3e431a1fdc63707f6010454c990508820f1ab25c4c700de0e4cb25520f8976483aca3c24528d96516214994380820f24b358066b28300bc1c484ad10b6202cbee593f8dfe1caa965c56b259563be1c9839107ae252a91bd23731dd64f6a1f993b91364a04a8359398eee53f2c9bc577168164d611895dd1026204446e90db25f20fa4c0159338ab64794a2d47338af618fc399888eb263045c94e5437883e5352972c12d2b894b5620894368b0707942c185dc8c9b01dc409881111ba436c96a864ca4c3050c930403f807e03bc959820925c964be09992ed810e4bb2c96c7e50c0e1c9ac95c1e5005164a617986fd0fce1ca2c93c7bb14e564960ba949c83fb0aaca3b81fcb2470b7c15559218c0e43a2ba8c70b0af25d4236ac0a127a601bc364991f21e64a9cb8180eb05ae5cac0de81cd00521c1490646c98d921b52c8fc6e10da211aac8ed19716a62d7c2448b4eb2371eb459e5919b0be2d8a2c2c6350b09641e10d8b2ab20b16ccb2e58f18eae47228c0c4bb260e460443958ef8722102ca49582fa75201a2291c5230a361022c13c4110eea53f2beec11700e55cf620d945ead7f1574bee56338dfe1ca2a83c22b2bb9521ea43956e92bf0f44c1746db80b218f402a86db0da20a8c1bc895f046604f43c1831ea83b507402a5259a5024aa40039258a83b04d44af50b9a20604cc867411f854e03bc08f4d2d858e0aec85c8d2d0b560862423c139271d016642380591af5433e36886e1054e11ac05a4da3a91a226c8a9883d1a7b001486748479b46211c69e82a5046e073a69ecda3108e5074c138d3ca83b01546d1884705460de411d831ca2bf10b49084d3d80aa27b46a24d2d854a34b2698c02f0b0e5afa696c243039d348e3c097d2908f457c6d18847283a16ac6ce4847858e0aec1529741039e07b410c82290486211c6968d23005e01d4409884904da091c1268d3d23ea50a46984847805a50e46c182c7058a095c6ba91f51b52211aa0ec2c70576178c10c82a50482072285cc2a5048607226a8c2411aa1211e1368845108e212441e89c11142013c219800b21714d7609298e6a3bb18cc2089492a2bf016402a86d10dc20a9c07780af2e7a04dc2354e03810e1054889495f85460de4119831c8dbf103ca20408f80ee044486c40599c06368c9ae8d2926ce36749b386df058e16dc558933923ba4cec02f805922be1774c58896912be1794047535da6ba47ec6a253ff8abe36ba9aec0491aea0e4416382bb054a0a9c03893ff01265074aaa8d9d043207d449598f126b95076a8393ff26ba07b48ee53ff845264128eec2a50b6e0732701d9071b4535461518781027a0c92097c8cf10a1015602a8d451aa204bc6b68da30462380c44d928100ee534c088941d1ad1380e8fc8d6c9ac708ac6b14d5180aa04bc13193ff3232354404a8da904822bfa6d4c24d1b51354609780551aa21a949ff8263012a09045864d519aa204bc13182c5057663ba6a8cd6d1aa24a0444d91dd230e380a8eed28123b9015e02b80289aa335449ff9633025d63be1c282a30f0263bac8cd3ff1ada015409782c7058a0aec164824732321d443c0991b0aca59f4422884924022284c8e8d5d287e0f8c26f84db0222045422792611a9564760978d6d27fe091cc8d967d108a4a04b19c26300ee04441209632b23764643c087770ea24ffc6b680551ace380c2ad81192bba204494090db1136137c1f1943eb23364646a8c2411aa164669ff82a3323201dc088824106496466097824727fe0a8c409884904de0d54c8bc241063d645612095f4b227115c8925911881a16a4334590d88a2224a9ffc229321a354602a812f04c658cc6a881431ab9354602a99091aa204bc1319633022235b416382c505760b242ad81291a9612b49ff8438b21f0f8ca65590d845604bac85c7770cd164261209904b1d70904943c5ab250d015602a8ba1882a63aa02ac0551742640636f86d1054a08fc0e781c9042216eac75c2452f2304fc0425633858a0aec151831d064a1ddc1c24ba197425cfa02ac40f2f2263ac153813f2b920154057562b827e44ca5edc1f528712e86b19812e82ef2e840bb816f17b52e865d0817316f147ee121990491db1b7c36882a5046a58ac47685bb039d04be6ba8d6d23f663ec097585780da63d2bc8c06d316104be6d199091a8a04bc6ce88ed846a6402097d9091a8a34a416282c911da35ec01690e10b1e21e4b429677113a36646d491f1230e36bc6c98873025e0582476d9091a8a103cbc882a511da08d4c4581cf0512161cc2b579191ba22848c397911b25615e31482a330ae191ac84cd2900565f8e11797e2b20700ac8a958fb846663eabc8d79131d30224881579185760b2415398e8a3f735b46ba99032f22351408998fd1a5247ec94e58f9828663e2c83c23732095e46c818d752f2235b2a0ec2c505920a8c1538107283a5b32c7ec23731f55e46bc882a3278235a2bc8d7911a5235a46c98d4500de63d46c1841b287e226c94098fd2bb9641615285b7039d5e46c8282372f2164166bd8d691b2635141c8840d28be107c20e8da927323662bc8c2a51b26351408c97912729640e6ba823d027e) (q (ReplayFast.packedGroup 6 0x1a8cc80821127ba084c6c58d831af65ff46a2590184224f74c80512d886a226c487912cb383157c7a159bf8a5a0d4406887a50db21212cdec3390176215acddc5590aba3f2a293c527187566e65af8b610f5a2d8a8dfcfc5237e3f0acdbc22d045e3af2c60c4c7318166d69c095f4b3670d0413e8384b36314942b94f9f9f3e3b3acd7c3450f491f3e1a287cf07093ed63a490d69f1f3ed47c7594fa6aa6302adec4072b795abe20283ff00513ece1fa84050a013e3610096ae9d573eccca78eab02323e32ca7d94f1f65663692f80669f3f3e7c7e6594f822a045c75b5945805e5de2c87c3f5080e19c27d8cfe71dda044c7d858cf87de100433856b5ad522ba4b5a8536b143124c4b551ad866a46b2286c50d067a1e32bbdc995132e00a2ae3c3f72b8d03de02d80f6ade70bac0fd51bf8a8a15047e04d199a3233825abc3ed319d2d4e2a391be95df06fc3714ae987da0fc429b450b96a6142c577850915d1142e285850d16ad58b61a08256ac2b0114215977aabdf3d4c0788ea2ab73082c1ed54b99d3a501e0788f4ca7cb0e441ec538187e66282919c3ed07912d4e5b18b530a222baa905d849078e10ac89151c58e1e1c443f550eb8b56187a871ca150bb5428657081609a3323946714d1787a203da618c7ad186130ce07783e095c35bcc0834adf9866346468b4adb8912254a56cc48712a52b561de91fe95a717f435c47c58e6e0cdc3e28913045a4f92563c1dd329d2ae687f8725280d253625694db07124fea486d945331920de38d8d1c8ec71a3c12c468588ae56e4a6a45818ab60464c87457f895a438cb7b451d8aaa1d5cb7b45198eae482a275d8a729190efe44d890f2c590eee117891c8773090c0e543a5805a4e048f143a3a8b604649194367907a4fec126828180264fca13ccadf074a2b64374899b0e3e2b7456385e30bca2b4456d83b9124209e455c849115aa0ef485095ef019a5f6a13cc27915ae123456a83bd0c7109e617a81e100c2086413c8acb05162b3c19682812a2e0f841dd83a306ce448c0e7436784c6249449086750d121a143568ae3081213942bb856f02da14144a6836687732b7c5699535092e0ef48508ab90dba54f21d2cadf124a248456e8acd27da178c1dc8ad32a6a124c24b8ad715722b441df8ac70bd22b6c2bf83bd2a7a62ac2ec83d7088e147434283a508110efe064871505ea0184a8b83e101ee0efc55885b9074a02d48e280a311ce14642b593f50d6d0ee656885e3159a249449083a7106e2b6c2f48ac70ec61604ccf99af157202bc24c8491013e2b5c56a917f09d613941dc84088ec70e9c3828acd0dda445c31e865715c258543fe890d0ec6133c2358445335e02ba41bc3a721d615fc56594b9222e2b5432d849115922ae4b0a83e110a201240308837158e075413281f8b35f01841f059ad8e8e1e82cd5c143312966a60938f0ab34f5c0c785590f88ae643ca615999882212ec3ba92d509fe113cccc59a587124f32cd1c56d0eea13f2271c55b09c650fa15bc2b700ed51c61f9947087bb0e441ee59a188d25a329eac52127a962fe3148421317d667e36e86cd08d534560628c358a4a0592619cd151866179461a4d158bd617a468a599d91ce00a41e180d309052a560168a94b33704fcae259998222460accbc15902b65caaccad97b3261493608a924cb327103454c59918b6649f2a70c0ef220301041e99100a8775384a1d545d8ab65172ca6d8a72b09515601b94548bef049c9c743698bd6649a0fdc1d504ca07ea1b2c5f726550ac61b482b106c946e616d91b92941447628291969a3f653488e8d1f1991663e15f82d101ed663602083d12616019c893966b3091662e884938f0276025acc4c44f09b5661e1e8804100d165363c2994c99831ed4660538788224e1ac92c2e532495f7e1c597deae2305b4b884ff58ab63fd2aabc2332aad586e195961aa8170e2ca05597d8ad265f22c2c5a30b0964b6179992ca7cf02849f348eda21223b2c52c6f93245602e107980aa773130c9dc57c78d666292b8cc15b2f8d5b4e01e9718a78708dcb6940cd819a4f0a6dcc0551b7137d602c8df4aa1f10aca87522d89d648b2b33c1352ccd189e2c88626a6af0e449ab41dba742076aa8ec1a92a394fae20193eab30b1d1c20459838d1214c2cc0c55729b965fe05093e70da94b4ecbd929c820701cc03b84ad0006217410f8102a2371304232965f2236063c969597d897652a2977c08b02424bba981d303015d50860209420af1b0e2cbc651a1885a4682cbdd28111365d92a5ed4bd09b9491e21a844f248d65e62e09715120d65de1e88041042216c403492f7acba0eb41f692f6b2eb08ac8a95973824e01facb8c041217547be1ea91eeb2df07d4a9c4585837e17542c2596da502490acb5c6b30eea5bbc9c359698c5a650290ac87713824852a2ac41b28a9659e121866cb2cb43e412b59638d2e43e461d5961845245f2a6fc62329bd657e8748725246955161ae80e12a8943ae34590eab14711fc1e34cf399e64c9ac21c58f0c460e24487887710ba628cc2141ab81de04d40d5595d8e36339acadc4572cf565662e08623084619facabd1170e0a1b74235434f8d1e0d3c3d1595585ba07f2ca9c01900cd6546364991f2e55653688e8d1f3299653e1a6825e9a3f1ed468f594d8f5a331a68fc7bb1a3d) (ReplayFast.packedGroup 6 0x32f2afec56d2bf963b6c76889a8b374e1c357859ab3e706bc8b6872ab3e3069403459ef8dc60c0c19059ed8a8e2182cf3c6890fdd5e4620e854d10c1596e1189152ac1f43a4392952690c32184ab545ad86fa4b2a2cec40b07aa55cc1d4859d0b5a1174946877f09fd166e2cd944e9a275adc27f43c58e2a1c4c1e24d11acb65ada2d9c5b30cd1330e44d82292ae1317e6888d130f76330a62ec6a7292d316e2ea976c98870b0415e81688ca7194c33184089883316c62187ad1881316e3da87b118b5311662f8c450f763172adcc781336956a62329260a6d312ec2b3918109f1463601381ce8107678c3374079810601e411f8e8f07223c84017918c80f3020c2c383911e420e4c79195a91d1e00bc1cf887f101201e4714803726d25aaa03cc0832b523a3c01381c90b0e0e44790802f073e21fc40a802504123c7c11589d900f2018408880aeab530fbcbc84d6d805a5a1a4efd8ad2ced020e6b695a91d1e679c796823f07223c84adc83ef004e020c4ef81cb0b1e3cac1088096ab730e440138393046a583c4ec95b90395679ead48e8f07de0e4401383930452020c0e58d6d1e5a08b478f820b2c1e0a341ed8a509adb35c46b699eaab530e4c791802733ce08a411581cb1e3e07b4b078e292b523c92cf5d9e30482633acf4c241039d679e1c88f2107263c8cbfe8f24b3cb0fbcccd59e38ed61df49065391894e1d5c9c84145828a6252cf0c415024e572c5238096a7070b2c15e8218a55b00bc3c095f50cd24636114938290cf18a4116918c9053076433d88e8829f0cd48d5814f1052219a341c34302d1144e3c392ad0d060fa42de851308da6122cefc3070641584625d9610a8fb480442e947d09bd291e11e8a46b3bb131c08459dbb2a60722cecd65f27ce05a2cebc04107a601a2ceac7372359097e0ee825f0431674e22483ccb39f028cce759d188ea0f32ce7c143339b117c05a59cb88064e6c9e459c9aae2226acccc56733311cce3778732b38f01b4cce425f857a097ace2c0450bae0f222f8c4910be165262a9891cb2030dec3f658c9883e58dac58c23d28d948b631986a72db9118e231922cb14f08ac69e9358b10312b408b8553071610c444d92812402217403b86432ded6146cad8f1eaf0300bc08b84ad29955c6e3b586e2a46308ac91856af845600ac91856338c6615c42bb9211885a1a9490855bd846e6322a7dc29d065e13c6862961c89cf13c427347c38f865252a4ec171293950761798726a7ff0bcc3f39632a7bb0d1461d535b88224774c408522a60b0d34b8d52998dfe595a40cc4c50a610ace172881910da0acc07340d381a653ea86cc441283d3826cd6915d0cdd22ee9c784130b6e2ac4a2584f72c69227e12281450f02652233bc47107d20f942a3889f1176144c33b94f7286a0eca44fc89f29ed372e20f8ea09b8b47ac8a94dc387064b2a6e0c0591b9536f6277846a9b6b13b42354d4b858e0b1415d82c91a9604546ae4da98232044c6da4d63841607426acc5e301e1353e6ac98571bb931e62a9931a8dc335d4a0e8d8a8db711c468042a787aa4a62152d4d10232203c9ca91831382161c227978080a71b6c1528c791b861b846e08053045208bc6a782a70c16622a63cc6db1ac60a9663c8da900a608a41528dbd0c16073a6dec0530452622a6d4c6db00a608a46cec2c705760864c454c798dc2014c114988b042231e41168e0898f31b8431e80591be11b8602986e1045631e436d8d638c7a4c1263cc6e10db6014c63c822f1b8531e6370807100a608c46b146e18bc61b846fa86db00a608a416382bb045a353cc4582192bb201546de46e18c7a01645d08d588db7014c11482a50db6082c0e446db98f21b846ce86ad0db5367635b86e100aa0e0c02982291a530a8cc1d46e19bea014c370822f1ab131e631e948e92fb01646ee405380a6362a368c587314d014ea0e8052854f08fcb7d408f8f5a1ebc63c40539b161b440f6808f00b218f435d86b90422016402a82a71a5218a409a80af12fa035c3a8864b00a623626c1c24d162935a62bc8c63919622dc2cb46d18da2362a56ac0ef01291b4604780590c7a1aec36886b90bc61eac16382c504be5d0430386091b52318c5398c7094830a9c86c497d85460df419048ed91ba6142368c08f1b8a36f402c86230da22374450948d1b790ac643682b08da36404324408f811e1b44370c8ed046a0a34c4546d185760b1c36893dd0432023c15297048da3023c6c58055010e42e2047d3dd0da20b1c16282bb054a1b8416482a726b6098c9ff8d451b16367402a80590c7a1afc0478d83085601046b4841d1b321e5c2b5872b31ea56f4b5782570d424c1c4798ad51482251c5298499031625f26b4c08f1b06010402c97d51af662c40378d6933874964a6d408f80aa0a9c483889b2502023a9ffcd4527fe523e02c8d8aa7ff362c9ee935b05760b1c13182191a5246dc015881322a6640446e948ea6b735d4ce1935b1a8a37d4a0e8d350c524ffc8f159c3b1f635d2c80c5872e8150be20e9152a7ff204c46e86490466161cb7d535b8c7a1a9c982c0591b792bf69ad880295f350bc8634af795fa2be42f28af6a1734c1485c53dd8d461aa49ee93ff1bea362c6d7862933861564c8059c38872226c48792f9320357846c953ff9b16351469491e32502226c9ff8438a7bb))))) (q (q (q (ReplayFast.packedGroup 6 0x23de4fc87bb13ed22e6aed802327a5217e10699da8e8f08bc93592a88e5303141a8852502ca0ab49e085728d8b0bc41a0930505ae032429d46c387aa0f442ee4687868209d41c241fb8de60aaca3b81fa856304dc80c42a39172145a0c5cc8f19d6337c0c58493199d062e6758cdf19721efc24c8bab0dda0b9c0c580ad05562f8c426817d0561062e6758cb919be12645d586ed05ce0aac426886d031605f40568be28317098c65c87bf05ce0d8c194832d065631cc64d82a322aa297452d8493093212346678bab19ae18e438a80c9088202a49d082d73256507a07bc0c5031603da341c2f70cd5171e37e992c8a5f43ec03b411b82365822294d3a10799149e9fd95de829f03ec0a744818a0a05420f3c2df2c3905ce07d8c0e80fb0a3c1a287d30a560c54297806d048a01f435d81730d86146c9ee41738fa60a3c2978245068a0c540f3852900fa1afc35d868f0d1219d4036838505e60bbc16c82c10a561a0c30484810a4e4f742638505012e178c02486870e52171c0b986c518251ca624c848d16f605cc5c246878d0e1ca43a3885f184e2e242488c2c8e8f340c5dc849119e91ca66068b8117f105ce07d81731e111b165fd8b8118291a1e68388fb1775149e1a2828f0fa614ac36144818d0e149c55692b909011a0e14787d30d7601b41a2838505de14ac3418527155a006c03480968d071f4c1478345070a0bcc2958ba28a5f0a3c04a4529862a0c243e98345051e06441c282c1234a14bc8508683004a14a44858aac8d872fac55645c797e22f1c5f78bc517a607f637b81fc8a5f0d1414787d30a560c543d18beb0a5d079e2e381e703220d1414787d3070a0b0429583090d8605a414783450fa6079c2e3852b061214943ce852f142612644bc46c38f4a149429686c3173212345cb46c38922126464f45c7868a0a3c3e981e703220e14179852b06122e742e387a50a4a14b4653848f1941171e1a2828f0fa6079c0c8838505e60c2450b82c10a5e1e740b4452f8e8e1d240c88345051e1f4c1c291a52f0614bc5ff41e7862e0c54184828f0fa6079c2e386c3190e30245eb8caf053a0b7c0b780bb2c3a212c42987fb01ce01243948c6d0d8a32ac34486bb048a024a394c28f22951b1638589768d87171c14783450fa60c24179895103521b0c36286e50d961bfc37e834f0f4619d439488f71906125464048f7851e0bcc4a881a9061223dc47e99231096232447481d918ce125463248fd8fa6178c45248f785be0a743858c690556076465447298dfe301424a8c028d8b1f4c17987288d870bcc3e983450e521b2c37f87a30d12328c24a8c9c8b8f1f4c184828f068a14ac0f38b9d0e5a2e520f3c28f068a1f4c2958317062a0c240f3834f0f4619d434486c303521b145c78b77173e2e345cd8b9905c21ee40ec8b95183e2e1c47b85e90b8d1b1617686c5183e2e42361c3450fa60a3c29581e70f461a241a787a5062e0c54184838505b20bbc36186c5341245dc5088491141d1b1638388fd183a2ff45e78c8918c2321464180bb0dce075419c85e911ee1ee436288ff0e3d23f6376829d0e0e0aac42588fd18422fdc60d897783b266f247ec6ed0556212c14e870711fa301c63581d5337923f637682ab10960a7438387171706075ccde849918cd1b0e3448675171e25e45bb8b9f12ee2e345cd8b8703aa17a45088b9911ee1ee42e3c6c327da23f42e34a118d0e148c485c07d012914ae0d190ca83cf0c240f382e105da2e3a0f3c309051e0d143e981e7035245dc29589790aee15d49ad879d0d7514ae24885770aea147c3ce8a0f26b61aea0f3c7470e921cbc36b8317062a0c2414783450fa628440f38385057e0bbc600852b11ee30a45ea48f7893223dc5cd452b851e0d143e9830914221d1c36b874903ce0e1415f8c0105de30142958ca283cf0c2418a831714220a3c3e981e71216326460fc61504821afa485cc1f0e5e12645c78b9f0dda242a508ca11093225da0f3c7470e921b5c3838317062a0c2414783450fa630a463a8ca3190630145cc8c01053a1bb40e981e70556319c654d9bd109531d660f849917362e7c344949f0f72135c35d969f1eed30a63978717062e0c541848b830a5623dc60fc49916ed23de24c8b87171e2e7c2f486ed0f72135c47b871e8a571d1c3a48707062e0c2414787d31906307c5098b9919520a740eb961d0922212c64f99bd18ce1a3cbc186bb0a5619842044c0f8176053a5bdcb7b091a2df25e2c1d703b22f125f5c025015d23ee6078c2918ea23ec5f54c018d12527c2f0839308522ffe20486610d752e4624c8c989707302460284991705217e0eb870b11de234442f80bb017e2e4447788cb109a27325c0c8ef119621344e68b81180212645ff48fb83aa23ead04c51f335d681e30483d6b40b1a5c0f3869cb32310342db866c850318a4409880b10820a0442d58c3881a6642be2c5830bba0e5c014526d8c661a8c34b4c4588be119c93646c187125f122ccc6af318516562ca86c10b3131066208c44b4071ddc12095a2a5bf00bc96f956ab4030904335580f8b1e603acdac781336962e612098b8a703672c9c059ffa472673c96854b7897e52dc28059b5abea672ccda59fdaae2577acfdc44f33f35d6ccf44aef8ed61df455885b708c22bbccf459f784820c9ab41c41d2d0567d66848d0b0f76) (ReplayFast.packedGroup 6 0x2924654c391072618441eb4c0f872a0e4c6074ca78dfe11aa651c027039a295c52c49a180420ffc1f78025134214043dd899d19434a640574c9f891629b264ecaa515561eb45544c9b804e0bccc494c998682621a0b7c0fb02de3c22647c1a300d1322605782f112a1321e29282ac8bb30e5c1c985d8990b0c9419f8384990766dc7a74a899906321454687ad151132163d987b9156d320e5578ab30f5e2a120b9c9b51332284c0b98984990318444a54c75872e0e4c34590a498db009c0e64c6b98d62adc3db8a8898d71ef43d88a8c9837306c55787bf151131a601280b298cf1c0c6da4c6595661ec45574c618042306c3dd87b12a3e2aca62ec021146e28cc3d687b91476547c5114c299ea209347994c27833a02ba610c06307b1307e17b96aa983b122450e4c1b8f761ef45424c15931a1eec4bd4c138ffa0aaa2ecc6890bb1303e28f847c980b179c4e84bff8e221cfc9064bf988020fdc5f8c90b05de66cc3504bdb80ba02ca5e7c21b142d2f161158ecc9777242c0ce832493cf295452c87ad14b923de47b89e6938b27144ea4a299492179452a497792ee2a7a4e2c9c50f76274a4bbca9d0f7628a24baca1b14aa1eec52c43ddb37640ec2b28fcc870f2aa455287bb145d081653f8aa90f722a92041caab0f622aa2010c391004225d4cf28393040a25dc820402192ea2f3c0418021070e2fe2041c3dd010625d45e299e5070e2eec3588f43013208ac4984bbb810610045e283ef26250f760418bcf178a679420083ef1e0a4c4c4ba99e5179e3c141c38083178a009c35880991296185430481ca810725d4cf280831c4a3c0401096db1dd5020e1ee8f4301062fc435f897500a600bc5e78021178a34c4c678bbb33c62f6c6fd4bf18106014c4ba83dd1e862f3c5e2840107de3a1c7068bf12129020e5e78bc508020fbc5ff8e0b1c1a020c84a4bff92ea0f747a1802f00422f1420083ef17fe19b43378587073e21fc40492651a8234fccf14bff92ea0f747a18bcf00424d4c7444bf9a1023a24ba78ffc87bb2fe41ee8a5097f30f74078839312ea2f3c010839717f21a9c2ec8a4b0b82420cb6d8e8a97f34204b6d8e8887bb0e4c4ba83dc979f2fe40108975070e0e445e78fd72506399a5e7cbf930662f3a5fccbcf178a67941c880271daa2fe42c3858f25763c025fcc39133ca3b544ba8e25005a0e7c43f88090722679476a802112ea3894016838725263aea5e7c02112ea67941c38391179e3b5475d8e25005a58e45e2918c979f3d0c1188bc512ea67941c38bfe804367941c883931dc240e45fc802120de2f3cc198f4280430e4c4ba8391207267947708e751bd637a45e2840107de00847a18bf1b3c619c41d2c587074900861c9839120726794770802f070e3f746f58de908020fbc1cb802107ee2fc493f906328b265b482d4bf9872667947708391207200bc5e2840107de2fe47a18c052a12203c43c9833073e4e7c8374c05872667947708c05045e41ba602cbf91e8610041f7931497f30e4c6f599e51dc237a4602823117f241ba602c38733ca098c4ba8bc517ff02644984bf1872667947708391207200bc5e2840107de19c462e858720e259dc82d497587263d847b68bff17e22f1420d8c051e8608ac4ec893130d601744ba4c0597e20e1c5ff8391072603c42f183d7180a295403c841b005e54c42b0889b1132426443b888109120e7c2f283b28d0f0bbc3434c0d94aa30262468a3e980f25fc24c8a54980b006c87690ff00d1300e1ca839312d61264246891f2a7a254a600c02700360094af84bffb3ca3a8a5e2d9e5178a3a8a5fec77f30092f161c98f6104522fc4a8492811136241c7b6410f87fe043a102c39133ca3b546ed83871fae37641f7811902262ff48248fa5241a2f14233820497fb0e44cf28ed5070e3f5c20083ef07ee044408992171f492fee256978c97ab124450f43b98e260b3c1698711239d0e1e1c38bd517f60e4c043839107b229421c3cbd517f60e4c5f88f6117fa3d0c7b680871c7a5b6c7c2802d083636b41c394390866521ca60968703da226c44c86f5121e22041dc94c51f121aec21d93fb244219d439a975097f72fec75143b9804e16ac1dc4bfd97f62f540458ea297f72fc40388bd507de0e441c98bfb04c6023441f86e11c7a3db4af78f611b623e24a4582371f16678c62e4bfb97e200bc1c98f431eda57547b04bf98b5667aa5fbc22b2ff92fc61c88f5297df00acaea4be38c12252a5eacbd517af0e441c983d912952f56c77801b01de4c325e9c39307220f5a5e7d06d2c7641ba5e3ca3f2be625fa5e2c39707220e546ec8ddb0efd2eee6a099eb1d112ee65308a6717570e541c98499091a2604a9e8a5e973f1c042dd4b9d88ae5e025cdd8a12be12e66245898c972f0224cb940e7817605d40734b958582463a5c8c0412c412e3e0a199f8971b01bc260955c971315a4955410f804a0424187810e970f02dcbe480ae970b090409a9836970716ac74e4b8185ee07225bdc02d2d292dded0291290d2d296e389870f184928463ed941c941f130cacc4979898a56624bbced51cce242481c48e9a80e3cf21d2c22b0749233638d856319b5224e1e792fe856b15e44668893056a23a2485c2ef0516254226cc7ad0e62136247fc5eb2de507e616e81f928ee0aa247ec23f226523ee7e185531f81)) (q (ReplayFast.packedGroup 6 0x27aa05dc0210f720664088816d07fe00940ca81a9034e04244948973123e02ec1558940817702ec1a28967053e1cdc19a91ad029e2194282951b2f06527c347896103b224da0ccc199034206a44924199804e006c0128999033a57c205ec0791466281c12c80bd0332079c4c64199950a01e45198083156605b41ff8025031a06644de8109133a135c15582ff142d0aae1a2914e817b01e4519808315660d141ff802510962a1c05e898d031a06644de8109133a67548a78a16817b035c03c8a33004a309c4b5408380f200843c280831512327419e87ad146602f412cc1a912d502f601087ad090202f419f8025070a0c2c94740bd80421eb450387310e120ffc1cb80250726285c19b848104b20c544ce810d017a274c1778aa717f266cc1c28a9d13ee0d0c33d89bd01f63c6a05ecb950de60b7415589f703aa02f41c28343137a13c6bca91ac817b0a7415e82f1131a587442599bd017a215a155c2dd053a0d0463a99b3153a0bc40eb898d2c3a212c5438857235a02f605e89bd14de14840b2425980421eb450b8481172a281c19b86f3053a1cc43848395072613c44fb834118ea66cc54e82bf05b20bbc17882ab04b2274c4c6884b0cea075c8cd879110ae141405e848514dd13c601087ad179e2792155c2d905551206147896a867b020c0108785193a0cf4240861513cd120601080830f0a120219ec08300421e1419e848197a6279a19ec9d501062abc50486ed05c201e451b80210f0a32741c883930bc60cf454b89e70bfa2a7c1ec8579009252ec4198835119222dc41488ef0b2627e433a863d04fa1aea19ec08300421e1464e860913cd020e010807b01060cf42778a6509e2282437c88a53252120452c44f18042020c19e84ef14ca1bc403d88a532522944240ca570c022aa43848731140a2a444e88a9b053a0b742bc84812be629b421d87ff10960aaa240c44f18d10cf655487af14fd020e03d872d14b21204655807b0e5a00843d78083065f29142778a3c810700843d7807b0e120e541c98a45114a17ec3098a4b138e075c4fe829d05ba020c51f91ff2be64f5405c897f1362629419e90c481070b7437787310876304c2bc87090d8e0a744fe407b80f228bc6548a1a80f3008403c87850f622adc0418ca914b101e603c8021065e0d5455782e709e22a5c4ba838707220e4c1ec83d7009217f430a8977138a01ec50444f180420d541978975065e00841aa838707220e4cd03432f80f20cbc52c860d17a513be012929909de02ba197c079194507ee308872480f7179c0eb81fc80f300843de832f00f201ec2788c6b1b6a0d3c365917503f513c603d832f00f21e8c27885d9195231d452e8c0f069e1b2c397874b2cae45d44e38a3d149225fc51f8a0d14960b8c0eb86f1017a1c3421d829f065655022ecc4f100420e5c1c9808314ca2a4460790a70de229445368a9b14ae1c3421d8c050af2281414e961f109621443ff88c50ea6164a278c0210dfa595c240808314ca262c6078c9e80f70cbc03c802100f613c43d185d90e52020c6548a5c8e5310041fb8393181e321ca8f8dfb0e5e209439485f509021a6a412c3f717a632a430094088e5319d452889c7147a292451f8a0d0d121bc421d829f2ea2292a2ecca5714ba37ec365917514a113c601087bd09e101ee197807900421ef403d84f19b6a58640fdc1fb14ee12062788c1e83f7161c636407b865e01e42409619065e01e4240807b0452307c65485d90bc617ec39489ef139e0b8c0fd8a028e531bbc32287288f470e441ca86ff09de26842354729938e27a4525826705c607542bc94728bb30cbc240807b045201e460f8ca9149229744e389e913fa176417181fb0bce292a240c0790042020c4fa89b9181e29b438680bf14a2295c4e882e303aa53ec502407b865e01e46548997065e01e4654848113b201ec4a544f18cb6340a277c391072a13bc6534481865e01e4654819f129509fe1cb839314962a9c4e3407980421eec1aa899d070e306c55b8481137a13c403c8a170e960ab41a5834f0a3e1e8c47b8a6f0d1202fc4bb81d90f76281c16d94fa80f300841aa87bb00f2305401088250e5200841aa838712d609fc12d47299836066c1aa8729070d209660d819b156e0d541c3868f0e5323dc4b5807b0436279203dc28700f513c60108387072e0e4c385870d12ee29bc34485e10a3e0b2c3d3407980421eec24089bd02ea306c4b5819f00f112060108ab718360d541c3835118c21494a4f868f12ee23dc0ec83510a4a00843dd8c87142e0a7c630868f21360e4ccdf949f19fe29bc0c484810e5200843dd8b9914cd1206056898d1726281c05e84f0865f009408880af022200846ec8c1b156e31943dd83931a2a26f40b88d07065e18e45038e0b14de0b6cb0e8a17017e212c15688250901382e0888025140e02bc16d961d10962a1ccea89bd1a2b0d440c78d149bf70d449bd4de9834a15da6edc48b147d32be6578a2e9bb304440128ca1994202d26dacaa90f7a29fa546ca8d24f131961ff8025021a321c0844ab798ca1eec3da8ab69b5b5eb49104d41834a251269fc7110e7e014c9064d318e060e441ca846a9a0f044401280b49a070e5c1c886fd0c0f181c2dd4cd7804e2e040e74ccf94fe1efc5524a8d999e2a343da8a84999f1efc3db8ab2995f2aac3db8a7e9957) (q (ReplayFast.packedGroup 6 0x1bec5ff46e580fa18561c8839518cd181603e8391072a319c27bc27d129d0fde3818bfe851701f413e8391072a253c38184f708d509f6013801b004a09f414595f112ce01f439f8711072e0e5402986e30df6300a145c07d04fa1f544a989670a1a12244b5427d92e6259c03e8397072209f4380865717c616ea13ec3f708022564286896b05160e441c9895d129617ac13e89370c0a20a43a989608c0b09f449b850d12d60a2c4ae807d11a220e447f8317126109f61fb850d12d609f41a0872d092e247a286cca912951006010807d0f6625ac4b38c8104b10fde03e8027003600943f087db17350a2e49683f712ce01f414587df1296185435e43f7925a01f41cb839307ee014c55384010a1a2ffa200d1612b8d0fde4968401072e0fdc1c991610d3644f4302894a8a1b01f43808027062e073a246c343018a428203ec07d0a1a006c5eb806300ce01244b395f30f2212343f187070c222ecc37287a315b2272c53b89ff03ae179ccaa47a38a1a006c5eb806300ce259c24686112bd2253a246c48d12d51e464b3850d00362f5c033896107220e4c3a9c5fd07ad12363a9850d17ae009c012801b2be2018caf9848d12a51d4e286801b17ae01f4033896707220e4c3f49a070ea625144b7895d06d224f23b1c2eb22911d4e286892c8e5b069c8654729805e4f2a383c6fd0036019c031860d17651be6d0297c50d2d189e38787110fd905ce0b98a6c8c03093479b450d8a1a259a2fdc2c105a20862240cbb90902125c24a8a8489032614240898c890f17ec4c18487130117ee2fd8487091e29822fdca69092a297a2ecc5930a4317642908a69093229ba2ecc985131a12344c1459387fe0e541fb839308fa47fc0688536890b0e541c980d109091486248848f1509121e24584871309143628698ee8a2b19eca5944ef804e006c01284ee8a1b18544a544ef980657c203cc07900f628da26bc40315690666520819882df0b240b7448189262eaa122c13d2bf90516122814487f736a46a543878d5a370a1a7c23b2bed0cf62b39610867347ec45d43378e223ed217fc4152c690bd6020920a85db108428a42b9805e0e7a155c7af0a190a762cf936481ef0bd407b429985e61f3a142c277158d0116022912a84b31bec50842058856671203dc75100f507ae311862683cf0fcc1fd4199811a611a0b7c2c12611053e3f4951c821f0fcc9f540bf88364a6a05ec41132d502ee2b3918081734d749704083b1fa0a6203ec96f00f7009c041807b0172008405d807d040a2a2448581c8810701ec01080bb00fa2a2410280b9004a0a1418a8c8880fb053c03d80b900fa0bc4cd980bd0726545c00d802707220f5c2fe81eb07b201742ba83952a7a014c04189730e220d1429296d305ad01f604180b900f602fc03e8991029e02f40cc8147062a0c2408789a302de286203ec0bf028e053c03d80b903ce0c5403e8309021e247c4a0816f1249079e03d814f017a06661c8801b07260f641eb951d2bad02fe05e814f00f602e41c8801b0726066412c890b017e0a3c61040bf98ca02fc18a830b026266c40f34259829e02ec03d80b901062acc4c889c304b20d0c1c2829d188506660a780bb00f602e40418199156626444e1834304b22e540b2829d8a4212445384259851e25ca0ccc0bd029e01ec05c839100360e4c4858beb03320d141558b95017e0c5461a81e7934a269c10d89aa83330a3c03183db12521aaca8f414f817a0e441c983d9029e262c05e805d12cd053e0a780831556303cba341738922262a0a7c0bb154902f652880bb00f602e401080bd1216279a05fc951057e0d143b140bd8106297403d80b9017a02fc00d807b017202f41788069012e252a05fc37300f502ee03d80b901060bcc05d8ca914ba02f64a8828f129502ee03d8a5114ae326a03dc07b004201e405c8a330f72288c2ba8079004228cc3dc8a2313f60b8414e80831476147c2928a1f135e02f45058737017612444bd40bd817e01e4519870700420e1c0418a3b072e0e543a5913527d20d3c33a868911ee25dc19c81d90572233ca588489144e1c1450e40bb80f2020c51d802114661ee4511851f143e149405d80ad183902ee03c89af02e628ca05cc079017202ec05e8a23145e053c17c8a1b0c2226ca0a7ca2f12f6053c24a8a1c829f07ec50d40bd817601e405c84ef010628ec6078a1f1a822874245897a817702e401280bb062a328205dccd7017300840a780b9033202f43dc8083017630020ccc28f0352081205cc14f004202f43dc8707010601e41cb8391070e28ec511819912f60bb412c8a0b053e079c62e818906a214946fd86750d1e1a2435586a718ca05ac36588f712ee16ec05c833303b2289c15c88cf2961079e03c80bd00421ee4511819912f6079c12cc08300f228ec156851f17a9066601080bd0f7201e451180831476063c0cd8c65215a06620a7c021017a1ee40418079029e28ec5118259055a147c50f84911a8225ea12cc021017a1ee403c814f144609640c9894484b301e40a78021017a1ee451181e78332067c4a2419980f226bc505873702e7264c8d68865109e27ec170961c829f008405e87b902da020c1ff8027003600940cc811101762a2410295f1068a064429589b5021226141558a13053e1cdc19a99d502e62194282951b2f06527c3478a7903b2) (ReplayFast.packedGroup 6 0x521c44d890f10ee4b746db8fd327f6488486384ab09521d64ba842239e4e0e2c483889b11422264487883d109209bc016822284df241ca1c81ed2eea4704a2a80d72f1d088e7e98fd50c465d24116824d04464884784826f05fa1d4411f812d2e45121e7918ba1090e124c75684ef8056106c47d94d5269a247444e929d0452635226cc111252d124e7918ba1090e124c0158e8e8927106c747822b3291121e7598bef1f851216015802d1d5d1206cba8eae88d767a40bb81c88803025c88443ffa5ca3c221fdc0350496430a1fbc4ad1e110fbe0df81ce87d70124c624397846e10342db83ab04164c920f0c01b150105de0f085f9225105d631a9371333d05c60bb817902ea05c45be4395888e11249c690e287271c149344391828213041af43698ae22d721afc0a102124f9cb658168865f414c29f905485d71ec43da8b7085c71044b3c42aba86647c2142c01b27d2477415642838dae1b2c30341e9803607940f4802884ff006c61d99850f4909f620d953283fb538c8948c2482fb05f408991b282fb45cc7844021b3ce1fd200dc01b004105ce1be87f480fb241c98c942880f71504253943a80f330a4bdf401b80fa0a1402f801a804b106cc1a9435076d0086636827d0042182400d402184fa01ec0fe8021004a01e400d87f5154a09fc607817280f709f4010802500f207f43f64027ab2a669444c402580360094155828300f61c140138315039d01ee010828300f60ffc1f78391072a11ac0a184fe80f7008400d8391072601f41eb83d90092017c0be8a0500420a0c9ff801b07220e4c03e83d707b2012402f817d05c62a9403d87ab07220e4c1eb85e314e50b8e1c8839300fa0f5c1ec804900be2aa40bec5e30fd217f4304807b153e2a5c4ea81d702fa282216ec1dd0d350a16142801a8517129c29f83ea83fb183400d410d80be0a2410c402180fa0e44012839300360a2c17582dd021a00845468caf0c2207ec5ed83da821b0bac145801b00fa0a1402e81fd0eea04320fec01b05160bac1af82dd03fa01f4142805f0df60da4ba082e30eca0cba1b4c397072218342dd435f80360e441c983d900360bac03e805d0fae0d7a16ec31905b90d7e14585d8865f017408642eb85ba13cc00d827f004a34c405942e38e1e1bec90642dd80360094155c27f015d0a2e00d839107260a0c1fb82c9057645fc13f95ed323e13b4290428587264f9213fc07d07220e4c13f4283803601f41c8839318d209fe02e83d884fb2f4c00d42698de6587ca74875c84bb0b3c1c241fd89021fcc010417d85ba07f20a7c26706be427a00dca5100a609740a7801b02fa1f2c383807882fb053c0be8a448037286c5228a5d003605f652a8c07148a0e4c2498a3d0c72302200dc7b700421f5c52c82691232450448988bd0e62009c00d8025216628f413e94a302fa05fcbbd80ad12fd09f617182e5138e25fc30995e884d3581415585050a1226c42428a3e84bb053c03e825d04d209f41a287c90a562944029840117fd09f612e814f148a297452887df00421eccb098a5484d3097403e827b050627a44ec830d0436283212eca5900f609743e98a5084bb296403d814f148a164c60687e514a1053e528814f138e09fc1458a5504ba1eac3f487dd0fa2286c52c8a5d0e6209f430582850a2a09a44f4425d829e271c1458a5500a6008403d8a5904ba286c3da8a5d17fe1c0c197428b8fc65862142c07b0f561b9c1cb8391072a244c45e828b147a1c142359117099e18f43ad426986621cc403d87ab00fa0e541c9960504d21e2a13ec3310e620b9c03d87ab0e2e01f41ca8393149228a41fd88f51192466c41496050f1627a4134c5050cea11f41428a3f0a2226c212ec7dd072e0e4c553807d051a06a42bb8bf90f021aea0a7c07d04fa29541758369090e29643ee802104ba286c18b814e84bb1ed41348a5d04ba27a2243c27d14aa29241ca839300f61eac3f487d11336286c52e88f504d223248cd89e92c0a31d42828a4b08fa5e1cac74369890e296403d87e9143609a44f48c75149617a4c9389fc85d709f452a82eb004e006c0128369090e296403d87e90fa2286c52e84d92ef60cbc1c883950e0a36f226cc3310e6201ec3d586e7072e0e441b0886f10da23e445e871f09b21d742f18a3d0c7a445a243c07d00a60fbc3ee870100422ffc52e87b514360a3c0d483192b8a02521b4c27d14aa292424383690c2a29621b4c07b0fd2286c1b489fc890f09f452a832f947a0a2e2448497178d09f629e839507261f8c197807b14b21f644d6897f058247fc6ed407d92ce143403e827d129501f6372807c84fb259c1c8839307ae006c1ec95d72be609f2086c5931a62121a03ec967021a008403e87d709dd09f64b58adb129d0436086828b128a09f44ac4481999e28ba145c07d0df60a2c4ac44018e061bec24043fb8dd2179438f428b821a251403e87b712ce34fc4b9427d8f7e25aa086c10d00fa10041458027003600941be831706da09f4af88cd7180509f6012872d015d043603e827d129e1c0c145892508020e5c1c88395021a0fec27b8385059e1b8c3bf90f289ef0c5c17796aa87f713dc03e410d851600941ff807d061a043420083ef22220aec16283850ef20fec6dc440180fa100427bc7df12cd1006131807d0dc213dc3818bff12e6100430289588e0f)))) (q (q (ReplayFast.packedGroup 6 0x3dd4477821112de25d679c897381125cd24b7d48d113620f448788ff218e06dc2c3974c8927124c74f8e9d0926088c74c855b30f23a8404a8e9104b6093458b8b1d0d5e15da4aed68d089e50fc44d9201224a47bc78c9463012e62ca249c26f092625bc4ae8ba11f0125761118ba11f0e38e47a782110ab65a4444d920112ba08d45cb99131e312576b48841b1e7e226c41e838b0c5a0934a059427094a3c649df895d2e0925be5d08f728927088c024974f1e9e3d348848493012d25ae54995ba92cf62d4a614487805a5a120ebc02d083650e40eb848692535ebc44d800b12512586316942692bb06dcb9342ed9d360bb4746490596822d1c35785748ec31ffc482876092b31e04c024953885a12ec8eb841300da20e431d8141188a51c24a7c6332679181e22786070739252e434937307bd195632a9380928b0b5416781612f512506898889a927b095c34c4937894a4fea386c70b0e1a0eca498c29f044924b62279124925320f447f4925885a539c8eb491fad1a668496c48ff849a4fca47bc63110b9037e01b802d28aa55bc02780df073d149e088844f0a4d23d6cf08e2691df5d3c719488f86ba32f2329cb410aee1abc5a34639885a33e486b84088a4f1d442714455873e0e7437a8455111d088e1118f2289031a9c47743ff84124eb2111c639044612041ff852704123a3c47a939708360e2c3298f2c91eb3cac797948900024eb4b138f2c91df08ec3b594968fc302445a34653920e08bc297889b022249649618f088c73088cc65848084473c7c31c82230902106c3f08433320a08ac20d838b0ca63c9a3f0cf2d0c6601542db840d1ae21f4a329d881120e14bc78498b71135088e31c848107fe088c04a8f1f1e5e1f8471487df1e55006e00d865291a3006ca5b44e78036139a067c01b019d034e00d80d2919f006cce340578036015a061c01b0185231600d999c917b006c9cc45238036148a45dc01b23b9214600d9374909f006ca8c48398036524a41ac01b293520ce00d94129053006c86a482580364e9a3f2c01b21a5187600d8aac8c37006c5d645e1803642aa204c01b0811070600d81c08053006c014421780360f5410880690b620eb405682172a3211a423080eb037a06fc2f0861b0c3a1aec38787e50fae67bc16b47e1a9120004aea47df8b6208443edd3a90fa91f663cb85708fab0f5485d47d384822bbc3384481890218e43e998331e411f4e240863930ca3ef4115841b0716241c8a9852f1136092e002883d121e488492c93fb27e2531c269811b8496046a3e7c1c907ae654a240c4811e411f2e3c0878a890318e424085270f470824c3798288eb73fd47f7460d82224af2240cf2d04460ffc31c875b0836183420887810f163ef42408fbd045614bc088824129fa1e4645c8c85064d1e2ecfe82292ff918363068f208ebb0904ab2448188363f542408001291263ac7e8475b9c962fdc7264753814e5662396d48d0e3f226c383d281107a629a306c02f083665d43068fc28dcb082411b86b10b564d7c14a8f8d218118e61ff8e8e8c2b115c1cd46139a7a530a306d8511d5918162c186a087ff0ffcb9f4527844638a21ffc22307fe022471444f7b052169cc6843ffabc23c7c5d0860509ee103c7918f2707fe3cb420d838b095a149a27bcf270cea3c8c6b78d6b1e423cb41c5841b0866226c44c890f107a21dc440823f027e4af400083b709ee431c91093d10c524fec2c5859128f21d5425492e28c0b2e84793860d081e3c8c7978f2d0c0a0ffa306cba11fb63cbc7908f2d086604fc44d883d10ee08fc95e8607849a00149f946058716634c48345f9a7f6536a2f8c4570aa6532a2f4c44b2b31148611c962a872f1c4cc2042239e46088c483889d13820e5c74743eba856242420d84330452635a1cbc9092856044411492968447088c2908235081e02141cb81411e4d0e5e791838b0836088c2908397120e17e444d43978a42088c1cb93971e590e5e7918223072e148411a840f010a0fac2f4803708360e2c483889b0be252242fc95e11fd917e69fd84ad27ee3c222f8c90711320e2c7fc8141024e3fa4ba48f088bd300dc7fb94891ff50fae1cb83eb0a410e5e29082231e4617a41cb93971e5a585c7474397844614842f4804901223cbc1cb8f2d31c23a3a2f4c52128c6088a2ecc9c1293114862908f228b77106ca6a45938d5a15da290d7771e41143620d96872982241cb6d9487287215e437a889d03ae2704a3982e92cb1124e20a823d0d624c54105957f2511088e111850d1d5a124c7e396171e45145625d946e890b025c88142239e462fbc11184850836143448388a1113222743fc8881138253149d98eb703ea01442f892388a2311940a080b68a1b578411145098af2318ca3c44f7845a3cb2242d5e1090913ce483948711362264487883d110208b43149221218e4feca3c94c509df1cd437785792ecd124e1118f23092613bc9a18fbc89df651c756802b006e106c483943928522424b43889b113a07b411481110b0e4852249c49304463c8c9a18485890a241caea97751d5d124eca38222890f5a1ca6086f526a1088e79184870446124c75684ef1f85124e796890711364a048db8e8e84473c8c243822304df103cccd42239e4e106c11196371f79088e793822304de00b4790426f8cea106c1c59439120e) (q (ReplayFast.packedGroup 6 0x184c27982990cea55fc2f181d71c71184e20d891f0c2653547a4461388365354309491f89e60a6448f957f1e9d247e14c84f31132220402c80710762178c06f8133081e01b49c785b10b96369c71c891f233a149c7bd44f380e20ec42f180df111e13ca284c3f107da1e7c0ad853a89e701c41d885e301be56942798509130238ac20d96371e65260627980710762178c06f829908360e2c219889b1302260a4c8c1533071262e2a984572eb9260e4878629045a4be4a6b94271c4e38f49678e34930313cc4c0829889e70a6428485e309e5149e2168526930319d42f184928c27103c14c806d1c66364c6cb88851ede16c491a85cb085a6684230891f2456116e2628408853301c41d885e301be260c22d829925fa10547c3445b80e20ec42f180df2b4a01c41d885e301be0a6497e84151302262c4c1841b1e9e04cc043807f04524bf420a8f3f291a226c41e86128533260c22d82989317260c22d80710762178c06f813325da0a6614c8e38930b569406f498380e20ec42f180df08b6260c4478e3a930701c41d885e301be569422d8981291a226c41e838b2f6e01c41d885e301be04cc28490cf130638ac6bb8f0b25fa021c03f83f1045203fa4c1d48d11360e2cbdb80710762178c06f8509130a38b407788ee9303116c03883b10bc6037c719888f810e5eaa22dc0710762178c06f95a50bc6116c284888f08362604249963720152606bbb904691df5c0c786488f911e523444d887711de4b7479948efa91a0ec402483d9113a270444d887704b608fcbc4844f2aea30a41168c3c911f5234bba8f488b3304ccae2450980e20ec42f180df09a304cc47e44938a12241a22dc29900e20ec42f180df1f0e00dc20d838b1ee65354bd7862d11363deca13917a853301c41d885e3108e037a0ebc1d7290d09763c08241171e62640a184550b320c9cce5820f04b9037e24980df09a2116c14c48658d5a42c222dc9971d390a66268822308b6124c06f82991d39115612081d0856b1c440509813226a5b0422198908533106ca1f889b10ee0a6415a8e9308aa161c30a4455842260a215ac6751d260ad474842999d3e61e474f8b831132220444d887707160a646a18d471d263a6c2818631316a115214cc6a311322204108855b083610b47498e91298600041db85bd0c3249b414c87971d4615dc44744d18926037c74e822308b6106ca1f822308b6124c06f867509a2219470785091305219644e89c11c1e3a4cb2c896f01ae5c0c74644d18926037c11180551a92383c74f974f0c661a8c7498aef3221116e2498e9901bf23bc22d822309a225cc11a841b0716037c89994632d2218a444d9427024e3c5a06fc2630ab619d420d8865287e226c44c889d10ee22044e08f4d01be38da432d6910cea098c314820b0d56156c20d838b1136226444e883d10ee509c28188811382260406f8f0d1e9610b497283f310c926064c08e2c90cb19d406f956f1e1a3d2c2de97053182556c34d44d184de23bc22d8675044613447a682b51e7913464778223083650fc44d845b0cea0e2c4bf862927f6509c2688f331136243c910822d0eae134c7868f530d5208fc0968bca89a30e2c20d943f113618a4a138993056b0e2c20d943f11364fec25484ab0c52509c44c8881107a243c2ad90c7244208b42c884d12d7a001400094c704420edc19996090e160ad4432496f883650fc44d92010ab6644a284c38b0836226c9fd8629121e431c910822d0eb2134444c8881113621dc41e956f2aea14224aec13f09ed23be137845b044623bc4b980551e9219d420d838b1b2e36546c88f39120e226c41e822d27f603f42528f1301ff01b409380a1277e4f4c9f382fd254e531c0db802881fb241c45188311132220444d883d121e106c1c58629045a4fec91090c7096a12dc377858b1182232ca3c83b70766002c00094c7298203f407f93c491df23bc7a444f38cea106c1c5895d1b9e373473184f320052576bbb8e328a4f131431d840888b7106c111896f08b625747c08633271e16dc558852705fd25762ad841b2afe16c44ae445b844625bc22d8f811e9a4e3cb4881111136049c90094031e2d116e2ad86752afe3d3cb48889b2402116c71c821112f704fc4c897052eb624b64968f1888b75a4444e89c11132220444d88770ab600dc06f802d2aea55bc1cf804f08b65da24b7cf732afe3dc2249c223092625bc4bd8e991d423a744c58e0f132f632c3edc5b1042202543ed498b8ab6561444d883d28ae001447f8983b1963a424bdc41b07163a647508e931d3a156cb8495851d1a226c43b898b1d2204a427b496f844625bc4bd840f08360e2c7c18f712e124b9478b497b9f063dc47a6969111365d3c71b8973130a3cf24b7c22304de25bc4bd898312e6106c1c59709132e2644786499788360e2cb84898b13273c2c4c8c127131b666cb6083f132fd262e2ad95851136261641e890f08360e2c47f93fb2442001426894c09307188c20d855b2b0a228c418889b07165c244bf89831e1a049ca4283f128ca051c105890f30525e3c2c380d70c8e4fec26981809307106c2ad9585113621dc1c5970913035d3c713812709ef082c27b497f812e5cfa4bdcf512d22226c487897b1c7608444bf89731e8125fe11f9597218d25eeb48889d1382226c43b957512ef113cbc4496f9e92) (ReplayFast.packedGroup 6 0x75c1d8822308363a642a984311136226444e88771102229c74994c300020edc50b80ef12dd285e22b839b1c3e17942518a1381ae25ba4fdc83d121e18a411690c727f64884a3c86ef0af212dc97149c383ae3a644fd8e9103ae0ec411186071d32106c1c584331136243c314822d29b24be4a1389c31d3527ee0eb86071d3e241c9228633081a16dc558844f13f61d44505c2410ce127ee20689f50aa6136c2568e8d117a3a6a4fac541307d27be77796db1d9d25be09a80af016e008c227975933d1181e0eb8ea10762088c505860713f6082c4b789ab811a075c6a48199135525bea46919513de19de0eb8a128c0f282c4fa83b10446075c4b793b3142e3a449d98a0d0422075c20d84331136243c749971d083610cc44d887701de20f430381d7083610cc44d8137121e45c49a58e8d045219dcbb097f71d35285e0eb841b086627bc509d7751d2528360eb8e9e941727d41d8822303ae3a745058a0d2912284601892b2941b075ca458e0e9417075c74e81d71d3e241ca44889b001620f447f8e9093eb075c4fa8ea0941311745584a0583ae27f474949f58762088c4fa89fb26e62814503c1d708365e947494a0583ae383c501c21113ff03bc5c249fd805a14324fdc3b112de088a4dece932ee23a624b7c1d71d3225bc4de8e9a93eb0ec411189f503ae3a7420881d7083627ec749979b29123a6c00097cf298127ee558845d0b6e0ebc31e805903ae3524c5c49f58762088c0eb841b13ea27bc1ef948b26723bbcb1b8ed293eb075c1d889f5046e023410495af13f60f5ccc694e5170527ee9be89f593ea27aa4fcc9eb03ae106c4fb85c11d325c54a6a49f593ea27de0eb8e9c93eb106ccbc49ef83ae383a4f5c1d71d21116e31b845a93d318d4bb646818c5a1a024d3c62d134d279e22c8451118107a60f497c4843b087413940e39182113c40b80e309451c7638e8719219112ae25588f693cb545c52b8735ac522d7a287c55f2bd512e6483889911022284471841b0b82188ca4493850cfa143cc714199811a066214fc41b0716241c1178629113622648a9885d121e20f492c8881000a00048978649298e0edc1da87350b1a162414f870b097127669978f3a869f1e0420686b306f60d3cadc8627289527562b697fe93a7046427149d18d4a55624e7c5411239272e0528f4e938f40a4c3f900a938b113c90e49c39d464b3c74649bd83ae106c1c58e9929aa18b44dcc89b136b509c9978e8c936315bc5ae49afaf663a624d5c1d71d365ebc0189272903742dc40d49a7a84e4cbc70849a5901657724d1d3d3254d066609b8199171126867a48885269a3d2cbee899fa65e3c324cec4652a0519de20d838b0a8e19dcc2c84309337530c79c499988ae3ce24cbc55f133d264e2b697989317145443981371c8e05648ff4985a9863bca4c1d4c31d3126063ba856d2fa525ee09b938692df19dc4b749759c1e4d9c74f496f8836154c218889907162a3a4b3c41b0056596a496c6332421247e20d88f5846214ba1f4c3e913151ff691084d317911bc63cf869c8b7f129c2a095bf2b2913ce236851489271ddc35e443b814e5caa1d5c55b04450abe1ed8af284fb440c434805d0a21075eaf0827d0a42075a13ec27d03ae0abc7a489730a42106c1d895a5044650fc4518831113a270444d890f0ab60eac1c58f4f1c5a521c31493fb284e129409f8f0d11de0dfc06b814700a206042f398248757106c1c583b1082a291c11e94410222049c1118f0d1c5a156ca1f84ad2916226c48f8f50855f10ec0ebc26f03ae09f47a441d784fa075c1378f3317420abc483889b08360e2c7a78d7f1af6666c1f8883d0c5208b4a1380ff1e190abe5d08907113a270444d841b07163d3c71681f500a2035ca3488ee83af09f40eb80710762037c099938f1f023d342079133325e3cf411483ab1c6e161ca18849284fb075c13e82af17423dcc7b889071136243c9e88974887701c41d88984855f10ec13e81d708360e2c1d882af044650fc44d887709e616fa363c13f2e7e016c05b45bf88360ec40eb827d17420abc111943f113648042df8111024e500c78c45bf84fa2e840eb841b07620abc111943f113648042ad839912f65cfc02d80b7271224b2279c58f12de0e6a157c39907620aba21dc27d0732075c03883b101be0abe09980ef010e0f5c981427d8732075c038841b07160ec41ed84f301be259c47a977f120e163cac08d3b1a72226c44c8001121e21dc440827d07360ed42df844f087618a49fd86470e6a1bc4363875f0ffa04fc3d58489055e02dc8768c8c91eb259c03883b109e6037c47a96db1cf5259e03883b109e6037c11188f5083650fc44d88770c2a259a4b7c90f12dd259e03883b101be088c20d943f21a238e2279c4f312ce075c7b884f3ab4a13cc47a841b2db638aca168e3892df18a4b3a93fa8c2b163c30a44f383ae13ca47ac0710762211c06f88f512cf5b6c71948f580e20ec442380df0446106ca1f90d112de23d248fc6a728f91006423840089e7106cb1b8e3683af01c41d885e301be075c97e8415325e13cc7a780710762178c06f81d725fa1054279841b07163dcc3098f7b265e3c6425685530862226c44c920110ee509c4408da51b42178c20d845729860e6c26d8001076a11bc3994613ab2a2264440841b12cd0a66a618f7283af))) (q (ReplayFast.packedGroup 6 0xbb601280bb03ae0bb47499531113621dc25582ed03ae3a4c05d974f1c1e08442b089af01fa3a8431e85e3004a05b47488095136a1eac2b38b4116ba2bd456986090c222d6c5ac8b5f0b8616443b149b582da025475086bb1367096cba249af85da178c01280bb02da01540eb8e9f1d262e0cba78e0f2d0209724d5c46727910bb60eb8e9d05da075c07e841b1d263a84c56958085db27dc1d883d703ae03f401280bb02da106c74f8e931d42523486885c12912226470780310002220489094c1270a113c24492d52bca26cc04a8ce5046e56ba07ec02501fa0ec4176925728090bb60eb82ed1d3925be0eb94b881fb075c07e896f1d2525d61198143339e1dfcc3a496f83ae0bb474e8025083610cc386c89b10ee12ae0a184f681fb106c25581d71d2210cc44c88810e1a0bb433a8025017605b402a8d491a863a7474985cb12d603f4746496bb39e5b041829724895712ac50642ed895600940eb841b05da3a7c483862911362264487887712d63a4c4b78e9b2fbe56a4746496f804a075c20d80bb05da12ac74f89071136243c43b896b1d26102c6a4816d00aa1194cff81430a4e1db47d9496b8c525dfc2c7839b21be383c2278229041213ce0e481432eb50bb60eb84f31d3602eca948899112e0bb401295a903ae12ac2798e9b01763a7ca94889b121e3a449e88e92929f119446899fe89e700942f184ab017605b402a81d7076213cc6a48e9f1d2202544838af91136161c2c7890f1d264884a938751246e258c9b486be89e7178c2558025017605b40eb841b0816241c74f88991102253c04a8e932b02163c0008b65076a13cc35f494f920e226c48781d709563a7c2c390c71d2112ae01281d709562e0c31980de8957009420880bb02da01540eb841b09564e5c11b93232a26609c2c385b50b461da46a48e931d46566494691f10aca226c44c8bb110ee2204000839b076a113c9b144ab817605b401281d70956246c20d84331132225c17649318f02050c1208325064e0cfc183491b89822396095965f104b4f9c06581688957178c0b688bb09aa02544b186a51d460d744a188a51375037e1209898804b0ec405d816d01be01540eb841b0716352474c943f113620f40128ea12912522c00580011c1e530c74984ab1d3e5edc74688ff13d60824399d8292d820c149d544ab83ae02ec74c83b102da037c0128ea12912000420d94c31d26522c70785e307fe27e2012c0bb076205b406f841b03ae3a64a1f889b10ee352402a838b004a3a7c30a8e93095618a49fd9427094a3a34b6081292e060c14c48846127ce031496896d5305112ae74c943f113615840b68e91012a26bc74d85050cea243c6a18d47095618a49fd92212af208b4a1392f90c0e12a426985891d1a3a8c46081290f2e244c3c48ae2804b02ec1d8816d01be106c0eb8e99287e226c43b85610bc620943539397046e0f5c749898308ae00041cd80250b0e2394b68993f0e6520960eb80bb076205b406f8e99083650fc44d92010ac235242f18055012a23dc1eb8ab1081a113c2308469224a3a34412896b1d3523de5a386a5326d2216471972c90cb02645a347339996333435285768cef1e7448d46078eb2163432342a1854224c22e8c4b111ed126e12089d0817702ec483421dae320e0cc16851510e65d0c0ac872330b65a942e8886481770e2c20d81d70762088c05d821d09361ccc30382630dc23a6c6a486770ad2443a399c8850937126c05d83b10446075c70782091355126e24d821d0762088c0eb841b0716181e74c8e9b0c52154c4dc8430893708740eb841b071626ba1dbc6a7011a0824c06421d8176098c30383b10446075c506821d1a92020c4fe8e0e843b4e5c74940bb843a02ec503421d893618f405d821d0c0e0ec411181d708363a4c70789071136226444080ef0e663a6c2b4898b1d46157c4a785e310ee4cbc74680ef1a86351c7488675071625bc1da83b708de27ea4b7c001073a113ca90494f87ae1afc66c473383ae241c44d8877113222046a18d4708360e2c23897af0766000401d839d2d0e113c229966d03d65b64746461388221a944a7449b843a075c74f83b10446126cb4f8e9a8937075c1d882230c0e151c23880bb1d3e19d420d8e93306a5ebc44d8899113a000401d88771102229c1cf839d07661bd49a885e5142612821f4c3af2a4e5db4a2440bb843a0ec4a0a821d03ae383c92b849b03ae3a446a28d490c7a087420583af0c0e0ec41118e9d120e226444e8881114e2be42c3952708ba0fa49158e9b0ad220e405d86bf1d46157c53d449b843a0ec4a0a821d0762088c0eb89751d3e16dc558969f1d36151c74e84391132227444088a707d3113c20d83b10a0a11c42a38a930766126c2f2871b19ea15b4751421d83ae270c10e838b08360ec41118e990aa63a4c21a975f11363a6c900887707d226d226ec58f08ae53c210ec1d713863a7c10e89bd0bc6075c1d882231d321374501841b0aa610c444c8881113621dc90081d7071634946908e151c3a115ca61839b00020ed4997846f1c2212b4a13873309b513760eb86131d2508760eb89c31d3e25bc4f781d7138600dcbd783b10446106c1c5855329aa5dc444d88a11132227475e8ed31da248044248881138207d4a62805109164cbc75384ad284e136c26e821d0ea204441aa99f692df) (q (ReplayFast.packedGroup 6 0x44401f823108360e2c21f8f710c52102c91c84650b0e51ec29e95788957009401f82312ffa0ec41118f4d087f18a4012823108360e2c4838af9285201f42fc889b114222642bc858d0bce0014000870b121e20f4424888104e6531c91082a1076a0d7439e843f0ebd0dbe20d8025007e08c4b2980e3071616ec14fc2171135092e483889b2502009414f898b255101f6012841b00f9085e1189281049601d2071c03f123e0092035c02f2cb623a201fc0250762016401f87a3042e082425580e30e660dbc111808d01de4acc035803107aa52242e040e38956085cc65803f01c617063d18f80895700943d189cb042f1e8c4da8f3e83f71e8c01f867500b20ec40fd84ab042216c4ab983f52752085a255c7a3004a0ec425585c12116045c08c8fbb08de088a2e0c4ab02221e8c01f86750d72009420d83b10b8252240009153045256bcb278ce300be0174c1b44ab8f4600fc012841b01c61e4481641fb8f4600fc012841b03f61e4480441fb8f4600941d885c3095607ec81347a380b223dc3d19681268608dc104802507621f2c3c0814312521f3c19383d71baa0a3c52d47a391ee61e447b8209275a23dc11b803f0f46082401283b10f9e0234111896f01c604647a448f7b1d626d447b9343082200fc33a8059004a1f2c12087810286401c6dd99b52f361af4a12900491ef016447b89b51aee1f4a47bd8eb004a0ec447b89b9136a400c08c8117044626ee2378f90937300940178111007e106c07ed67701fa53024dac03f004a106c3c848f7807e009420d80e30b86401c3c8c22b1b45170e05f8024843f605401240e3804a5224a468001286500fe01280e30b86029401f821f1e9e1cce10484f388ca0a4210fc111014a082402c83b1043e0dbc111808d01de4a8403583a730510dbe0b681191f1e37fc399421f91ee411201fc0e30b863e1c07185c3007e26d41d7840b247211942d2821e852308cc279421f80b2369c94699cf17f900fe02c80e30b86009420d83b1136a087c1118da704120234959803f06de09543c88290843f087c07185c31ee5087e4da80e300b2170c104802508360e2ca41943f0006226c9408077103e369cc1485a50c6e087c78c49b581c6170c4e580248b8708249d685c3136a3d443d1c7a3004926d611b86330d4e57d4353802507620edc1118119136926be11b88b9041226bcc1449b5822208dc1049879305222e47b889af8b6a56841eb872b03f924a6b40823704121e040a187cf064e0a3ccda45c38b86009405f8f508b8708dc31986a72bea61e41d883b7044600942e180bf1e91170e3538237041200941d8987f1e9a60a40e485b52b4200641eb8069176607f20fdc119022e170c11140e380b2038c0fd89291e7d087ea13821f237524a602c80e303f624a401283b1135e1194ad4952101de088c0898f18935f495c1d783b108ca21a40a199cf2a4201745d9953d2a6924a602c80e303f600941d889291ee6046408b822301de5c0c78c4637860a51acb6041fba68607ec31b8dc70fa72ac4234846126fe10342db87d28c6f18cc20685b7048219c46bb8aee83f707ec9b385b707620904ad789e90c6e1e2c111449389264ca231bcab1004a18dc08c81131c023edc4cbc30528d518de558844f004a18dc700945d2a0d18de1208aef081a2ac42db86710c6e51aa4c5c0012f5d24a6012841b045614ba3c8c2290a5d07ee2db802508360ec40fd878b826a67a407790f48e3b15bc8cb89e483f718cc20685b7048219c43a889d115624ce4cc881fb089e088c2bb89d326ce16dc99c845515de017c6fe850f1c09038e3c880e30e390bb6077898a81c70bb407180250f161dd420d84ab1e863d042d58411264208a44cb48f78232045c111846f1f410bb617687918f223d3a3f2c119022e088c9978fa08f2363ac071476384221152071c7631e9e1d8c07180591e6600941d8879104461e0409e824101de2e140578327013e0db46bf972a8f2305b43c082410f22375c0a183d7064e66d411585610d7a1fa4623479184821e0420894fd02861e423b1c0e30bda1c762558f3e8c2318cc20887e5123517b63e580248b8711bc7cd457d9f3211be077970281c70ec4071846f0445124e24996a8897308acb6344ab97ee0092237c02508360bb47a48f3301de08ac297811711dd0bb6012841b2ffa00bc115899a81c700940eb841b01c63dccc3f8c832ca5038e01283b107ae0bb44e3890711364a040719507208d0bb60b681d705da02547a4855b11ed0bb6012802f083602fcb4c94c104bb044407ec58733f5038eb28802481775c0c7c84025804a075c12e80bb1d3a495c8ca40bb83ae03f475082ed291a22744538899110222843fc88e3113602ec2b086231a86351c12e802508361704cac9489270a19f419d800b007600e4c71846f0e7212ac2c385890b1a549c38e80e2895717b42be871c85db009412e81d726863a7a12ec0fd004a02ec0eb82ed1d263a8474d9529113621dc12e84b91d3a12ac0eb82ed1d3602eca9480fd1d42184412ec1d701fa3a8474980251d3e170c12e8237318e097413181d701fa3a8474f80bb05da3a6ca9488a111c63a8c5028e0f2d025a6c74e425d83ae03f47508e931d3e170c05d82ed1d3654a445088e3004a05b402a841b04ba3a44750972d1d3918464948e908b87075c2c389df1705) (ReplayFast.packedGroup 6 0x277e2a9923093a74cbc71349d18a5a0f324e7c117095a20724e5d1df0871271e04c857315e9270ec9d91f88be312b408b85f0937b3b9c38d8eea9373050c56249b5b0f6183c3f6459f881a167cb2e49afac2a0b5a4d0c497169d266e1c38ea2931753dc8354975a2521a624aad19712a925be104925d30b903a609a80e919e1259e44d920113e9252e3778870923f5a9cb784909a65e3c42483d2a7014e00a241cc45932191e8e1be856e8c232a4c23e84bd0a0116b635287770b590a963b584cc806f00dc308823d2afe51b41524611806e1a9c00086332dba0a949cb85e31d2e03c47a34037806e55fcca382a4806f000474b86110f8e00dc3d18839045600047a3917d11ef03bc09b96b88c2300dc3d1861100023d1c41cc6330b6e037a317cf670e363db2308c0370f4601c4000862f012a3c94319841107620e641eb89471072000447b861102c6504457348f780023d92317c037123e1e8a01bc001006e3cda2bfc1170afd00de0008e31006e18bc03880010762241c04c88f7073224244a583db1fc618447d6811302862b4247bc071120e026401580370c5e10441d88633123e0f7c43480011f96251c40088f6923f104431986a30b561e043344907806e18bc4838909123d252e93d9345100608a4494c7812ae1247e01b862f026e00047b3802b24f64d14401822910ee4af2484c4110c661a8c9564907806e18bc1d8894b00023d1a47bc839207900decad84cf006e1a8c00084d91e8d1f962d587cf84825d5403e47a380021e8c79b47cba65e3e523d1c2a50c5e08ac9b380012d8a3d1a31cc15b11e118be0008f628bdb18bca26455d8a4e18e21f5c35d0aba060a152c0011ec600de01b93970bda1f1a01bc0011ece18f41f585ed0f8e08ec35380010f963d1c718802f006e0a943d18f2488d7160c23547cb80020ec410489af30e63d1a3e3c0011e6d1e8e09a9297101221fc95e42a5805e0a9239ed383229917b639e85ed09b11cf631e83eb00023d8ccad8f468e670904aa3464d889e0464cc045ed80a618f41f580011ec6363ccad87d31e8d17661a095a104ad170e18d97e083c301bc0f045c18f8e52522ddd9650d35167e03793df081114360e6858315bd0fae0008f6900022e8474b4025859644a487c4001804a0fac00044d98c660904cc840bb84824c8201fc5471c69000605d803f0002465205dc0bb120d075e03781d68177226c94080bb0002009420d83b11c6608bc31492592bba5a5c7138223265e38d2255d5291d010a3e1d782630dc216dc92d8a09046e082c3589451261d075e05082630dc208cc31b97db0b4a52ba081c81f2502045c08140bb80b200fc0008d2b0fa638e201fc025007e00ac9a6841b0bb200fc01291e30452136494e403f851e009401f80010836075c05d8025005e241c21fc89b10ee620a05dc02f017638e20ebc5ed007f00fc7a4802503ae00ac01f841b0762517c4d08222851f0004716421f82324a8a0ebc0011c5a00fe01f8263004a00bcc19850d043e000471940bbacb638aa01fc001004a00fc0eb828f087e38b401589670176035c2a99454887f009401f81d712120004012841b11ea3962147d00312ce398a0ebc03f004a106c017965b133500fe0008025007e044414781d7208a400c731824100562bf494b41d78222000401281d708360ec4716802b087e1f948258c83139d10fe012841b04824b6c94b428f807e0444012802f043e3dcc12094f3257900fe00083b107b2170c1478e631cca154c01f8241026a2f7c56881a9034a0c9c3be8b86851f2424012403f8002009420d83b104465cf4c9e8e588003000414798cb00020ec401f8223076b4acc077801700f900fe0b6828f0002098c3708025007e60cc10481d73052167c2d783b50222046408998d1095610fa277c77f0dc60b5c1818324895735fc4b58f0c887f04447cf8dd1329e0c0436a43b58002082414798290b3e098c3708025007e60cc20d843f076a35fc4ba8f52887f00041048233039206dcc148587004a00fcc19841b076a3d247a9822f217a1584326837b31750ed6951989e851f0ed4088843f0002098c3708209004a075c1d88233305213ccc1b85a501de088c08c828f1d5637f431b428f804a0ed41d88001041204441199837039210fcc14975b074e654c2dc8bb32b4200fc48381fd11360a3c48797d9064d10fe000803f041218f41da8111049708ccc3b40e3a22e5d6a05dc117017502fe11498368003038c0008025076202fc1259257095603bc21f8f388957088c08c8f38849702fc08880e30422000401f802508360ec412580ef1e6610fc79c98372a4208a4b21443f822e669a125c223045e619c79940bf81c608440eb80bf07aa16c43ed80ef305d02fe0008025017e3cca071c24b01de000401f802508360e2c09a9703016e0ed40718465120e226c487912f27f649642698f96876b00fc012822f2aa10dbecee829f8ae22b5a125c3b104460a7c000803f004a0dbc08c81131e7256a41258f9886df0ec41118561007e009420d92a308690a7e000803f004a106c071cf3d2faa3cca03ec135015d000607185e3007e18a4012823108360e2cb2d890700fa17e43c8800111362264385890f107a22048639221054251e427783b481c7038c1b7816d004a00fc20d838b053e241a1b7c0e306de12ac01283b10446)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc2c38093064e0c7c08881350e9a0ab40b184cd088e142c50d907f21123bf4488904e8e7b09041e1993913ea3d0c31992b9003e01b40498943125e072439e9166899709042c2863300de4e3453484c9099626bc9aa9599141126be1208d9c839727d412083c3327218cc4d786710efa1dac56d81cb271a2a2e266844708862ac41f08a8a958b49c4c2f99190f7e2dca545d4af2311072e00f8a8b03964e0ca4a49af93ea09041e19939085618cc59f865715f24e344d799628a8715442a18fde935f195c1208633080226bc8a882bd154b5a8c52f49af81262a94a4a869527062b144d78b5c967f16dc4fa824117420c9c09a809907c22bf65a58b410f7a2cba57cd60114552b9e00f8b8102cd27d612083c3327215bc5d089f494a315947fa854d1fcd27d62c2842b0c661a9c67c82630dc20f0c99185b513ea1204120993914a20444573869d04aa0c1c18e4ae784820ab418e4a51885618cc3538cf904c61b841e19323090256641209939272e028c528807d026a30cc8cb8bde94a3028c21586330d4e33e413186e1272e090414b8a51040e5b5400a847913f5081e21586330d4e33e413186e104820a5c1038a5095b746440e84ad999ee34242488bbc95a74e0c2fd8219215e077435049af935e150c2ac901a935f408c2a6901888931e4c3cc9599274200a40538449135d2b1657d8ac516192b1e1338b1c958b099458e4a39a37e153cb9d4a2796d62dbc3d68b6c923f343468587b119790d2e1bc831f06961d2c48f4a2388560954c2d93a101a60f1a48fc379123d0f0e20683f107ea09043198ac50786014c35386590cba11540e78a690bf64e0c0de82d7222a0bbcaa397bd063d0f0e5118135081a09042c2842b0c6633e41e1877d0ed6198c22a96fb295e1b8c4fd844121de1cca1e1c40d07c20904335842b0c6633e45118135040a284c6ce83c319320b740e48019078e289c94582f101920b5a513c42b048218cc2068a23026a19ac5098d9d07860b740e48019078e16d4b7643c3944604d4120866b14260814215831f144e17ec51c91150786005c05198a287870fd421586330bc215c43fa82ad07861a5a513c241063e288c09a866b1426081421586332e1a072400c83c7144e52d42b887f5147f0ab48c5869c944f16d420696ed0165284e10285b5085618cc67c840d082a0fd41208263052e1b845148207039200641e38a5106e6284c16b80c9149202ca511c3f507e21034562824114460c94193833f144e1a9c32c8455039e0c1c2fd82ef037a44da513c24114460c941fa83f1081a2b142c2842b0c6619ac51385b5340a2854051913494471034120842b0efa198c0e78a2300462872513c42b0c6633e412096cf0cd60c9c2da8a2705ba2ab2513c241064e0c9419f96cf085628fc1b98163144d2b1621580a1025262449f38a1507c25b3406583c514264afc6214a898d1e2a222f4c42b008229b4c7a80290bd24e3255bca3b0fe6652c3cc90b6956b10ac0208a6d00d246240e180d32e551f663fa87d90fd92ace215804114da01bcc7a89f4955f24bc375892b04ca24ca556d70d14392aae387871105d636c250ec0b507c202bc10291150392006450e4aa988f2035216ed38305de0b7200dc0a3016a0f84221894700352a9e3d68d0c93eb01bc4fa461b808210ac344861b07992a9659c8b6b0f6a2dba54fcb6d16d61eec59c4a9da2de1a7254dc8e723112a5e1a68bbe942708145094a918fe21fd43cc922e951b007c0e54a899962099c6374a8796f22f645ee4a79950e32dc65a8a78950f099c53c87b518e10f0e1e18ba2950b07649a842eb967e0bacc8d8b3a811f31ec0478c7c950330bc6188c2c94ff0104215868921ce0f3253ccc7304ce32e23a7c42b08ea130c1e686890a751316262874e93a310ac34489d094ef2d2c5a487ad169929ce011958a94e301bc0508a15307129be62f8cc11a1e1ec465f4a6d8e2a5b82534c42b0771271e2b98099138e2cd41358b0a94cf2cd458b82671615299604a806294c32d4c5ae495bad4a256c2969a0494bf681412b869c8edf1fd43c9876e931f263c34e4a5d85ae0f8410242dd8bf60b7410c4a598082296252dc42b069a1e7c517434d86a20d3434e42dda15e0b7252cc09f2ce603ac06580d4947b30cc51e4a57a72a0e6c7718eb110f6155c9024a55a72a0e6c7718ee527de3ac214bc42b052d2946048829a949768145134a49adda0352522c01f039128fe13186e1145202bc1f08a3d840a46d251dc7970ad61fca51bc19f19b128ce6868d090f6a32f2511d755144528be2158697077a14ea514c023013e5b540e44297846e0a5c50b82090121289e16b93a12ce60f1cb6983e0944702bca5781d1016a08248938a1f87c20f1a50ed6ed2311081e10393a10bc1285e3538255142d20b6945959d2411060e416841d174a10c444d88a310ee20c41cd81831f9920b650d8183105a20c443b91990736410a50dceb5272a3f3a50cc0a132fe02d250bd419068a0a4a14bc6a704aa50641a2829694275a94506d3a123111d6eb64875a94131df43384a078f5a1f12502c77d0dc5280e7a1871b204927f6227896792ce565229ac15b0f3e14d24fdc3e1231127e687e91330242025a4fbc351292927d69aa938c93df47a47bf49eb87c2251a4f4c4bb0dc611d48c4844d08ba0f82410c8213261) (ReplayFast.packedGroup 6 0xb5c41680eb14925c0c0b1474b803618cc21586590186326402091c707ea29b4120837d232e112c5c28ab500be2d72225d5a1216d0bce32c80c30b6a006c99d82412bb60bcc1bb837505e215cc8cb928b2dda2b620e5cd09154e342a061c0c30ade680c2b840c38b6a072c00d872b0cc6196421582410c661fd40618209040228fc18f40c3889616d40e5801b0e56196433187f50082471c20a842b14da090431980c30e9603acad0831f05ae0ab4b01474b8036010453240c38896006c0e586590082471c20a83f5085629b4120829b05260a5cc2d874b0192030c02e82f48e97090402091c70cc610ac536933b31b25c0c51497bd0165112e0e5801b0cb20fd4020842b0c6627fc2f088e7078e0f3402f8061152e06ca0e5c663003601041208327039615c40cf93408397006c3318241063e0af415f82c10082471c32c842b14da072c225469d997a313c1358c2a8897006c10690e9078703cc17d41cb8fe22a443a59703060d006e12085850c66006c0e5869d078619b433880530efa1dac22589c708ea130cb0a92b904322a32225c633048219c43b5877d0cda014c2c282c30dc6130c22543c387861a740e5840d07c208144d74a138c6633e43358a098efa5c6a4d7c21908a90f0e34e849b078615dc34e81cb057e115488a87ce8d3b072c00d869d080226bc04985b708560f841e2894712f24e324dfc26b1e851a762db83c30396006c21586330cb2198c4d78cf914123264509869d137d284e1e1837506ee15da504c42b0c66196467c81cb135e198c1f885b70786006c504869d0a7626fe9d08a1e8a770d343cf853a8d3b10ac3198cf90b6e147c23a89bf0d3a56641a384c49413072c215801b14121e5c32c82bd0c66297a504ca090aee0f0a507cabb161e12445844a0d96662cec2488abc9413198c4e8c241117b04d419343c38396006c12085850c660f0c45e866d0ce2014c3be876b128a271e53486e2928b10ac23a84c30a664ae4298801513a122f612083c33272072c00d8401135e251404989c7117a28241c282cf068625e44784a098036072c1e18401135e251404989c7117a18cc50648bd8cae22f4120842b0c660b0c1ba82ef234625e429b92b90d1e2aba4e3c5b504821614215863305ba252e522855c928b283c00d83c3117a0904c9c81cb135e0264504894b128a195c2db863312f24ae44e38ae7125e250c16588f11e8645bc8b34a0f908e09041e199390396006c31989af1412252c506ca690b6e25e431c89c692971614049894a9413161431982c3057e0af4049894b0cae27ec4bcc4c312f127ee95c8ae7125e250c12b91671e85252e2da86330a13258c2ae43c38396006c1f883c30936252c28489f5070a0d0c47849f585de1152284c94b0786072c4d7801b23b210341f882410a1219744fa89c7270611524fac42b05820af4a5796ad0d122ba4082c10502c1252e12081cb0786126c4aa8415135e006c8ec840d07e2142432e80930c72271c1ba894a938f10ac9d089bf0a66274429849bf88f629724a5c16d048218f416c845521ee52bc4e883e103162d2c5a1894b165d255687f81d08a130f0c0e589af0036476420682410b0a10ac335877d0ed61b8c23a94af143d133659b8b6716b10f0e20a81cb0786026432c840d302d0f0e0e589af003647641f8842b040e1e7c3ce959908ea5854299815905ae0dd400d81cb135e081c3cf91d90f3a566423a842b299e198c120988c840f19642158633340a2a7457441cb80361614215863304c61a9c9cb86e119f2072c24093232b3216d423a855d002a287a0e5c01b04c61b841e181cb085618cc3538cf9272e09042c28207093619acc2a877d0ed61b8c23a85770a120f84506420787ea006c13186e10786072c33184cd040e0dec2bb4207852e10ac31986a719f2098c37082411452081a266c2630dc24e5c353824108560f84266834b283113361bc842b0c661a9c67c8241099a1f160cf8326899b0a6caab81c314450f0e21586330d4e33e40368415271a149c50793228397006c21586330d4e33e413186e1272e16140e58481264656642da84750aba00544fd41cb8036098c37081cb052e10ac31986a719f24e5c1208585078619acc2a877d0ed64e84371847513f50f0e00d86a704c61b840e5939707c2284a0e5c3f1085618cc3538cf9048216140e5866b30aa1df43b586e308ea585429985352491072e331981c803709041e199390ade2e8400d81cb04820f0cc9c842b0c6626bc26686710ed666bc4aa81d0899b006c4d781cb04820f0cc9c8585085618cc2db85b5099a1dac32b99af19f20b740e486970dc6006400f8395143d133612083c33272072c2da85b7003626bc21586330f8a13349c693dd155a25561778ad28f8b006c0498241078664e40e585b5283a19d41858955271a4f748cb873d96c62d7c5858b2d16c266e437387c51e85133600e8a1c899726fc4b6401b839609041e199390b0a10ac31982630d4e4e5c24093232a261b8467c99af0b6a0c64371869d04f6006a0e5c241078664e42b783c313ea132c1208633039619c43b58a8b089718cc95c801f33d1072e4fa8241078664e426581cb085618cc2db85b50e7a28243b58657099a658c22584430bae10047a18a1d016604d488a89c714371d6c83d8fe494132e8412083c313ea132c0e5873d3272)) (q (ReplayFast.packedGroup 6 0x81c03283c7079a0184061877d0ed61b8c0538aa922d2076495c865d16b907662648162818719ac061868b14ce3d0a032c041019201941de825716b62d7c5ac8b1703b217943749350840f0904b7d842b008229b4b9582090c66017c8c48479012a01b420a92e505fe0a949c641f980c611520cac24100c6126c4aa41838036018c3c541798c661dac18184c481eb2d7c4d08ac0818719ac3448a6e80c710ac00d804114da09040319939018603d42bb8195041208341008179070a0b141a2834312f214da0bcc241327216d4215804114da1614319818312f24ae403680950a12195c4a2831f052e27ea07ac0c3003616d40318241327210ac31986750ae603d4a0e81bd02f2082410681c30d0e0e1419f834519321a8432b81f9040208340209109119e04341e341798482018cc9c80c3037a16d407a941d0ae610ac319867502f20dac19f83451932195c5d081f9812a1cf20deca1b14a2150cc228fe083375044792418f9e960626790814d1e1905e6120801b3116018cc9c85b501ea5074061857308560104536933b02f22e541c295db05e2007c9c681892b32111c22188ea83131b64879951482f3090403199390036622c2da80f501861614559842b008229b499d86330d4e0dcc240951302c666bc18c8a4a81eb09040319939018615cc00d804101ea08240e182f70312063c2f4801d00da45a404a95f1124e250c4b481790f7e1d6c7f2418f8ed60c0c18f4189848208240e199390ae610ac319919703121dac32b96a3131e17a20c4c24132720bdc0e182010412525c18f82ad037a28d40368a2113b63d0c8b5825722cd060e0299857235e63d207ac24100c664e406185730b0a006c215804114da18ccc4590e9232e03d450b81830ed6195cacc90f9031228ac9c6839508860f1c475805d16b9062634e8f42830710ac120801b00c6030cc9c90e901ea285c8cb8573031e0c7c2158241142e018cc9c938d0036525c30d90e93116030c2b9804114da1614319834706061a84acc839508862e8404a991c81eb16142da8ab307860904c45842b008229b431981830ed6195cb519599340a0b5c23c83c714be029c020829b02c6017455440c38b0a006c2da806315660904c9c933b006e18f406180f503120db40fc819b00b2353c6e08ded1b6637e42aa8b9c833710ac0208a6d0c66112c4bc972b2572056400e931c83130edc120842b008229b410381951a520804215804114da18cc4bc92b9003a06243b586572b3211d429d881b0a4a297a0c4c633085601045368979257200741209497064e0c7c0cd8189263a1d3c2d6429786065662103c2410b0a16d4215804114da18cc0ca8201040e014c32b894512f20c7cacc8639226a206423d9136840f10ac0208a6d0b0a16d45598241032a070c319866f0ed617a42028639060e60ea0cac2410c66622c4bc8a45257103d61208063327216d400d80c30e4e03d42b7842b076e01041b681950cae0904c9c81f90386465c103861b10aa00745dd95f0840f0904c9c919708560104536836d076e0654029844b0cae19d41038325033a1cf2103c5b526760c2c5c341f986da10ac0208a6d0482622c2258b84832b09043198aa50cdd03d61208063327215bc0ca80f4837b4e343a685e8832b195c4e841838b0a16d45598182831f276c51089c915ce26fa0c1c24103920c7c00f83070e9a4e32082c42b008229b410290b700d103d612080633272006c8cb86330cde1dac07a81c314f617a207ac9ff0035030e87480f480c716d4215801b008229b431983f507e2196433191c70186060c03196330aee1e5cd0281050e561f6464c837b0d8a2ad48b78a2e820b030c00d818307ea0fc432c86630082471c03185770f2e090431982c1057a0ddc3ec82f9156a041451740638b6a10ac0208a6d04821614319818f1932112c0d4819500ca018c51785e12e561e743a9418f88560104536818f0bc20c7c193819b0312067c0328a2f14b610ec89a418f8856010453687c500ce018c52d818f216e28bc28f961481eb08341ba80f505f5060e00d80c30cc619642da842b0c66060c0de872b052e32640fc919f070907e6319842b0cb2006c0618183037a0a5c64c83550082471c20a83f10b0e29b499d824104120dec224827b0d3650642eb879d05ae566423d80a70a6611340a3844f14b204440fc8f53272a3a8a0fcc20904c6196420a85870092081c6158c9318ee07540fc42978082471c3318659082a0fc41fa842b14da0904319829705e611242f0831f0146027c2d6d59906065caa224c42b008229b4033806314b6567c23d954c85e7105404a429788560104536820905260a5cc2d847b2fa205ba0dec01b0186060c02091c70cc610542158a6d2676090415f82bd041a576c0de837305e22992103c55f14ae0f720dec31f064e20b409497bc830701048e383f1085629b42d683b70c72081c874879d2b3211d4b0a8533216e0564b9582d706ea0bea061c0c303061e8c2b841838b6a0bcc00d872b0c6610ac32c80c319320d5402091c70cc610541f883f50b0e29b499d874b135e0e143f584490f26008c0de959905ae11e4226844f14b25b4c088814703062d4c52a8fcb0a9640f20c1c18314aa3f2c81d903d115e4c7a4d7c74b05e618cc21586590186326400d8041238e16d4536933b0482082451481c92b42) (q (ReplayFast.packedGroup 6 0x44a41bb4395a4ba01a21bbc63307da19642dd42fba01a3afc8078fff12223efa02dc01b0b6e0f5c120805a84ff05dc5f84197a0b6418c770903912223f7202dc1d9012a01942da85b7032e016c45e819d170d065e0ec809500ca072400c80690346065c19341d58c660fb432c8b7680cb076400d86330c7a19d4032841124b6662c1bb8669076e0bec344868f0d1a0f6c5a1894716461bdc13f938303a90bee1db80370036019492d81d907b6662c208863306ee19c4114839514ee0edc03288a50036496c1ed82fa876f01940ec998b01250e5682d8ee120725f9c83543778b6a168c00d806524b60f6c20881d9006e18f40498947063e1c44946861d05750c7e049833f283a09a2032c01b07be0192164d0570ab2417a032c06505920c7c15682410cd61a3c58a9907160d0c7e164831f003600dc19fca771ec10c7e032824112a907565a182af162a0754ba98b4485f718f4134cb4b16462d3459787310f6209a2164c1d90c66019417f809280cb2e840324297ab0615ca032c0370036161c2db82f3052e0f6c164865905f60194185c94714ee0c0e9ee861c80cb0bec14b801b0b6e0f6c0ec863d06060ab4032816d03290c0e17d80370036161c2db82f3052e0baa17dc1d901250be666f8cdd0f5a336a179d05b20c639d481c8b7b20d50bc66ab8dc91bbe37840318de28593006c0ec82c78b6e0b161ed82bb81262d1a14bc1d90802076414b865b0b6a1c9c16c941d003616dc1ed863d01262d2c5978b23032a0c7c379816d055a21c45a64297848216d4a0e801b0c665a2c5bb82ad063d076600d80370c661a9c9cb82372a265a2c3358415082233e42c385b516ee0ab40ec8209010615cc0de8207052e0a9614d869b0b06072214dc237272e006c13d896e852f67d482d90631dc240e4031906a840f507418f41d9846e1a9cb45801b0c6619ac5bb80250f4a1b64a898411272e0f6c2b790e921e6465c23e8ccb19b6122466841958ae606f45a041799dba03c481a4063805e5a5200dc6330856006c35185cf21f2018c0bc82c730f2543a0bcc42b0b9e49b439f86a30c6643e467c85ab0b0a05e40b792910c321bec9d499d10dc505e6351842b0c66173c87c926d19f216ac8fa8585292a17043e187c92f821dbc107929108f214a2031c01b00c31a8c3ae401b8c7a523c00d8063117601840bc842b0ed21dec00e84bb008229b42c286e308be4eda0bcc63d291e006c0318b8d02f206544398515232624b20cac01b00c622ec208951300da05e404a896d03b258044a189690f761b9c17384cf0c7a53ac49c417980365a7c031c63d291e006c3c0806302f2006c0ca81d90482609a0ecc42b00c20104536801b0b0a18cc33a824101be5784afa85b532424a34aae801f0dd60254aed896d12d224bc1c289510dce0cfc4b88a07127d0656030842b008229b400d8063032a557400e81d883f306740d484fe83b309041b6844b00f906562158061008229b400d8633097e12f4acc80de8307298c5508497130d059602f8a9a80c705e42158061008229b400d8b8d0822133c2c286330cea090406f87812bc264e4afa85b532424a34aae806302c602544a1892f12d225b44d491590dce3d0c5d491670d1e25c2031c13d064d018600d80611176018c03680930c66037c2db89ea80c710ac00d806111760054536801d0822161413193232a261b842da876913d1018600d863300c2014cc8a4061803601849168585085618cc03186a50c2633e40ca4063803601840b2922d085618cc12095e12bea02640c18063058666cc66a40638c6648b406f85b5048257d43c08585251a018caae99b3155d060e5ca938305de42bc5f8416580c2006c5c6863d02f2060c16482bb058a0b1c69680590dc234d46f78db31b72059410c80991be207d40a68ae4830705e4030801b0b0a060c35286130eea189c0cac0970b6a4a344b1955c830705e4030801b0b0a18cc06f87812bc216dc2da809915564a344f5955c82f348b400d4061803618cc03080de81eb66bc061cc9914bd01960498b2b165e2d2cb0d8b4880c7161415d928d148a5572030c5b50b6e006c2088585085618cc91695e11aa2024c1f083c5128e4a3495c401b8b0a10ac319824100360104536806309365bec0c180650aee255403089f508aa08241c28345068632640bc96b50e9e2812030c49b0aee0904b7d842b008229b42c280610f3e05e406186e308ea5732061c2410efa0c7c1a496b480c3030c884849b0aee1154106820904825bec7c6842b008229b499d858505ae11ec0b783c700c203d43be876b0dc6130c0538aa9276e14c48b7844f14fe2e1c0888735032a3d0c5068ac7141d06561ee855f2306158c75840f5ad6e660c33540c381861152032c18300c6126c00d82410ae606f403289f501ea11541048687070a2c5c19f8b0b04362cb207ac63300c6019407a818300364e8c22a40f5a71e0c6417f406580c6126c0c181bd0ae6006c0ca8065059a07e40618b5f03b20184b14847f088203d20ecc0630936060c0de8573003607e45a080c384120104120805f00b646240ec84470186081c32e938d00da4e92103c0410c6619b420a93a483b30904b7d842b008229b42c28a09018718cc17f809480cb0654031849b030606f42b9801b04825bec7c6842b008229b42c286330c7a19d40fc82092e56) (ReplayFast.packedGroup 6 0x6c2db89ed07b618f44be80150cae19941334015803618cc02d842d00ce0054352879719322ddc0ba8a5e802b18cc0328a0b00ca544c041806700b610b400d8633019e196c15a8303077200548ab809504fe2aba00ac0150b6a16dc2d1801b0c6607540b3c3d702cd0756216820102ee458433b86a10f3e061a0b3cc8f2dbd033e31982410cdd0196206801b07ae006c02d842d00ce020c0329a010cc205d420a8633019e0254cc6846b17e1033e032878b01050196041801b0cce01941fa805b003607543cf871101061e74acc81d900ce1964333842d0c660a92041c06700b6006c01b8633114a0f7c0419513019e0bfc049894702ce148c19f40cf8106544c06741758d4e08dc335408382ea105400d83df00ce229402d842d006e18f433a80830576024c5a48b43067e1ba43478689162a0f745a24083a6721a9c0bc808329c505d600d805b085a019c32c808303aa1e7438886670b4610541f883df267200dc067820d011e094c73c8295033a06440d1853307260334058416796962d045a487b91ec1033e00d805b0b4616dc2da83db02ce09a415d40838c660b7411b827503fe4dac335406780b610b400d863300ce1a943cb87f10fda2ddcd0286970ace53b433485dd07ea1b340ba8bb3176e54b2033c63300ce282c041801b081a0f5a041c63300ce282c99c8037003618cc03382ff01061a9c06784110f16025417b8196830f061c37142f78aee2bf2041da0100cf006c2db83d700b6006c01b80830cb20ad47b0830300ce0bdc51a8855322d0ad62da85a3085a006c01b863300da0bea033c0830cb6196435380cf003600dc7b08303002a019c15a8094860716d42d1805b085a006c01b863305f7102429384c3086d0ad600a99f115cd020e2da85a3019e016c216801b0c6633e45bb80250f3a56641348083038e07641fa949684d318cc03684150ab9020e041805b085a006c319802519f2033c134809504820992134c01b0b6e00dc11b82678526094c106d0e903fa05e20c3c20d04025cacccb92a7216e11dc05380d4810700dc00d80cf00b610b43198cf912f2020c33384091ec243a45184083885a18cc67c808300ca525a0a7c2231fb1033e00d83df0c66033c353816705fe024c5a1814f04822c1a0a7c05b0036251c45d8b2f0d4e4ce401b863d04d2053c347816d162a099c17d414f965e2c8c13482db0d1e2c54196814e82cf1a9c02d842d0c6619640b3806d22124e3c2048097033e061cbd4897882cf19642da85a30d4e006c02d80370c7a024c18f40cf8c66033c17f830a819f016c216863319f20c0c00d85a30b6a071c0e18b77004a525c3ce83f5082a0aecb6a80cf056a059a181c01b00b610b401b863306060bfc18586a701262cbc5a5894703a219847b0840915fa1ec428d8b4c861719ac11b82ba8607006c02d80370c7a168c2da830b06061a9c32c809722120c7e18f8337128e1872185c5b50036016c21680370c6618f418186a70cb20c2c167879f12f20d0418f430b86160c0a1a0c06d08110c2e32d86590d4e16d42d1801b00b600dc31e9917064e04e418f879d066e215441a43038b6a168c02d86330606090c11b866701261422181d0e9292e105499c801b006e0aec0bc829304a607f217cc20d254e20ca0fcc2cb068a0d044ba405b8482016a032d5a106ed016e02d86a50cd653f41fa86332d1633e400d802503aa1e4cacc81f903b20192175d0571dba417c83280632069076610681c3120e5caa032c05b0d4a18cc00d999103b20f5c0fc806500b61a94319968b19f219ac00d94fd004a105404a826580ce217c95341f98c66016c352999100360f6c03294fd082a21940ecda0300b5019602d86a50c665a2c67c8065010619ac00d94fd03aa6644c13803703b20dec3ec41d98f9a0f5c66c8b53065d059e18398d880cb016c3528633003653f420a999100ca023e1ed87e080cb006c02d86a529fa19ac1a581d480b7016cca3824100b6104401b801b03b23d84032808f0c6619c4a4b85c70b6e006c1eb830a811f104431986710b6a168c04a81f907f20ee494640658c6600dc00d81d900b610443388f610b6a168ca4b808f012a019429e85b50b46104400d8037027a348c27f8443097e10da047d0e905d61c4494691650c39019631980370036076402d84110ce216dc7b085b50b46525c04a8065011e067c1eb83c30c6600dc00d84110ce23cd47b085b50b46525c6208a3514f21a4420484bd09ca234421b408f82ce29bc388928d0c390196319841121d219c202dc06503b2006c01b863300b601b420a910904860bfc14b9497010e06f47b083b70b8e176479a8303011e0be4540826518a631543d68c5085f3017c17c43b780b601948848087037a18cc17f85b7052e006c87483d719ba32c43dd8cda80b7090402d41a1aa5602ba02dc05b0c665aa4335806503b20edc0d082ad0d12645c3c58bf108a90f762f28a848343006cb548f8d321e068401b801b0c6619c4206878b0ae606f40cb8b3516c61ec45b043b783b2019402d878b012906860d082078c66073c8b08604834318cc9b0925f03d258b4350405b8482016c2da806503b2006c01b83b7055a081c1e193dd068a56841bb8257292e3d8430e8aaf0996068448543c3855a645a1dbc0370036016c2db90e9076d06860d08324876f3d841eb8a7686ef)))) (q (q (ReplayFast.packedGroup 6 0x5402b80370036172c2d586a30c7a25f431982410eba037c24d877d0ed651d49948cf914260f64032806721d6083c101810d0aee020c18e808f25220d34478408f88ee023c0568ba2810733e41898083170e425c1bf410db0764cbc041408f814e4eea041c30723161bc2033c9ad041e0742032c0150b56126c31980df2afe015c04986a300b715bc8cb8b5c80af005401b801b0bc655fc7a280f11d29011e1ef82ba804b138c11140158c7a00dc00d897d002a1ddc31e8037003625f400a8025008e0c649c74047808e015c3199397085a0ee42db80250c7a00dc00d897d002a136432f81d1318a020c485820680af011c2db9239006e006c02385b71562009431e897d002a136432f98c51f1a15bc8cb8a930cbe4ce42db89f503a204344f240478c7a00dc00d897d002a1e04012863d006e006c4be8015008e10b402d806500ce015c100808f0cbe081c388890b01071df43b5836d07de061a02bc05700cf10b431985a30b6a199432b81f900ce33e400f95db039207541c24065806e006c02d8047085a18f44be8015004a096431983db01262d244a380671686019457982ef0bf64e0c16e8ad30efa1dac857865d106a5db419b40678c66168c2da86570cc6157202dc047085a009400d86330d4e08dc02d82090549016e35380470c7a00dc00d897d002a009412c83db02f2016ca718289168d016e31985a30b6a198c526855c808f04bc31e8037003625f400a8025008e016c04180670402023c32f81cf07ae612c0ca81a7232e2d02097c0370036011c31e897d002a009402d808300ce08040cb808f848205da033c083006e006c31e897d002a0094023805b00af019c02b4083806e006c31e897d002a0094023805b0b0e195c0fc82f101061dac0ba40838c7a00dc00d897d002a195c01281f9008e161c178866500b60f5c132852b0729016e12c863d12fa0f6c0498b4900b62d0c03282af05de17ec9c190af168a179409740658bd63d6a02dc3db0cae2d1a023c237008e08240e88209046e1a9c012863d006e006c4be801503f252540e4858305361a62023c01b0d4e00941bc808e804b2e84012863d006e006c4be8015008e4e5c216863307722bba012c01b07ae18f401b801b12fa0054012804700b6197c32e81d1227218cc0418b2f169201947b040838c7a00dc00d897d002a0094041805b0cbe07440cbc78b22d5016e12080250036016c04181d90036009402d80570107016c02380250c7a00dc00d897d002a18cc041418b85860b4c10c412fa0ae39bc83690131dba0b24b57408387b6024c5978f61058a197c32e81d100ca44e45a44065928e1efc3da8b410a462d3202dc025046e4c4400d83db046e1a9c012863d006e25f400a817903a244e42358d18808f020c121946d004a020c20a93230802020c70181bd2212011c02f8037003618f44be80150ea24e3c0888633004a016c0c584152646019414b8243227204bc5448c468317416c83585bf20c5020e31e8037003625f400a804722720094319808315624ce40c5925b0ed213a4276805f1ec22b1438883e90d121a4c51594aa831709040418047003618cccc893391562631402f8a930e39020e041863d006e006c4be87810029020e1208082825f017c0c540838ade006c01b863d12fa0054023808303ba07a401281cf0b0644e433a81fd22d606f40cb8b35099a2c945ad8b5f213e15e42f2812f0b8907f6012878a8317336c65887b5031507a689c83db2706024ca4a8b49165e2d343da8f6083bb020c023802500360b140ecc20102ef4ca431981cf0b0616ea041c01b008e08241ed86a70ade465c66c4047806e006c31e897d002a009402380678cbe0742032d00d202216fc80740478c66009402d84d9008d016e20a9966808f011c012801b058a015e1208633265219b49b0925f07ea3e340f485ba808f009431e8037003625f400a86330d4e08dc991829326524d8492f83f504aa525437c40258c7a00dc00d897d002a18cc2d185b70b6a195c3318025085a157402381770d3607742dd820907b62932023c63d006e006c4be80150cca18cc32b86630b4616d44a58025804a006c032863d006e25f400a80830cae011c3c08573037a016c02f9109019d009601b801b0c7a25f400a86570106380c03281c30b6e161c31987810ed60bc40ba802507fa019c02b807c80cf18f44be85870b6e0bc403341758cae18cca4a817507fa2dda0bac1d92b31019600d863d006e25f400a804700ca195c3c08573037a2e84067c09516b9019600d85b707ae00dc00d863d12fa005432b80470cca020caec80650f0216dc2c382eb08d63092041c01b0c7a00dc4be80150cae011c041938302ee52548a68698810716dc00d83db0c7a00dc4be80150cae011c0418097168d020e00d863d006e25f400a8657008e01942db83db0cae161c0419495059607f47ad408387b60aec884938f2b0604ec0c582f3146e1edc6594065a2a217d415f82bd292a24f2023c63d006e006c4be80150cae19942db804704120a4c12983d70cae08249f185b70419011e02385b700360f6c31e8037003625f400a8657245a016e2b981bd19b1011e02d81ff003605dc31e803712fa00542db83db0cae18cc03282cd059e009412a804707fa1a642f0873f00cf028cacc4065803605dc32b94950d3209dc5a3405b806e) (q (ReplayFast.packedGroup 6 0x3bb43c287ab0ae606f46278a7d083e47c45ae889902f609ec63b86790436216c65284d3061a342a0ffc065033a1eac0de8573020e062400a817103fe08ec1498785005e0aac5ae817b051209ec63b867b1a0a61e489181c882f71eac65e891f00ce05ec8b18bbc83ff3b4482181fb823204a45f64189833a019400a8eb51fe63f847f396b11f9d041e00a819d00ca041c3d58573037a062481e90731dca3eac08c802f03f61eac00a978304762fb418c866b03961bf4c3c941c83f7005411d8293023232f43d8931a83133d2c74d802f055604647d84171a09a3bec4889086820f1eac0de8eb51fe63f847f38fcf1e1200bc20f820c80cb067408380650f560992032c107033a06240ce806504ea041c0b881fb04820a5420895f50c420a1421287870712154413f81ff1f290a5600a8ee9002a408414a8faf03131eac0c44295ae16450ca9f41fb82e209d4032819d002a1eac2ba829682e3019413a8107033a1eac00a855102e21e1c2ba81fa850b356c0bc427f8966053415141fb84760a4a0b8c23b03f5042600a8f6a820f2e840328275033a1eac2b98295002a0a5c08387870aa204241ae9019050a3b02083c551002a41e481084a717423ba408c827f29a21d44408882f2e160facb5f8faf028e035c09480a1312205c408383092ddd0a5e2a887ab200240fc1ae878702110a560ce87ab0ae609d42a88065002a08ec14987871ed50a4e3d581091a1a0d548ae960733ea1a0c1494285b34a5c8213fc02f2ac509d60ce8f2500cb2e840324269b35a1e843a48408832b228444c88e3112e0652133c0151e5d09663c3868083fb10440179509297e08a4088866b2dde57fa032c19d00ca098c2a687ab0aea033a032c06504b207f4ca38e9084cb15d413241fd84b262c4032819d0f56005475087870aea15343d581fc84cb104444f425980ca06743d580150ae615343d582570f0e07f212bcba11d410196032819d04ae09943c38411083a15343d58015086a226c94095090452096212ac23b005e10d4aa1889b022221dc12a426580ca095c7998787082215340ce87ab002a08ec12cce093151095e00a8f511e8200bc20e854d086a550c44d8111250221dca84822904ab5b8c1d095b884a708a40bc41898aea5ffa032c54d033a1eac00a857304a61e1c68687a7265a5e0c3d0915d33ea01942f1854d0f0e34341a88c110e2201c402a80cf04aa03c40c442558dae1b2c050981284a706743d58573002a3d44038854d2d06336444d8877057249542c3844f16ba024402e8732843304a456b420fab221e44826420d822e550a0ffc7870f560054115824103fd081e8008203b34a59c20ffce0918b107f60848d0d06aa457433999f483f700546fb8178834f1eac4d8419d833a1eac6c58036833b1eac31e8059006d059e12d8b1c82133434bc18cbc80c71c7c21a405b805e5aea01bc847006e1e04031805a80cf28cc03387bf0f6e3472033ca3319921ecc662406380c6019c0d1819d0f9e2e14047836d016e16dcca8406780c600dc077813504821dac0b387ce80c700dc3c0806300cd035609b80a33399018ec3c8062818700ac0178e6080c700dc3c08015006e4574031805706f2030c7b68015006e45740318ab100ae16dc11b99910e8218d41bc80c3265251d40008455214660ecc2a8313295e073c01180d502120c1c167946a81ab07fc1a496a5060e0f340a98deb2da9018e06a823706f2566c01b80151eda018c22a81ed1f16523444c889d03f6270402880d70f9d018e3b58587046e0de4acd8063291a226444e89c103f604d4c1d81672a4a069a0fdce7f1cce669474241a7852607241a3931680c73c1c849908f00c6414206ac379006e00548ae823701aa030a0b3d83b015e02dcb498307088a0b3cacc40d5a27259948a840c3a32e15bc51940bb8f8e3cd201bc75d006d029e09d938e813f104420184bf097a566433440658f4e1e8415e86cb0e4d015e3928ab0806f0904b77803700ca1b4c02b8411027a13fccfb8931034e5c0a02bc847048219ac2db85870c7a607402b82f103f6363a032c037108e0904c0e805713a20db422580652e56023e04f807c80cb27441ba8241108e00dcc0e805706da4a9c33585b702cd018609a80ef306d015e163866a806f211c120866b0b6e5a2c01b83c514da01041f04037848205e4c0e801500ae090433585b526fe101c2d185b72d16465c2b78037008227fc85199d30bc1015ec0e82410cde0fd433585a30b6e5a2c00a91970ade00dc02089ff21465e5c2f0403781260f845a0401b805650ba00ac01500361a8c26c401b802a1a8c3198061085a019401b801b00ae18f44be80c30f2e1a8c319842d19f232642e585ab017609044fa8a1307e20e140e894af252211dc05381590a66069c06a406180c2019402b80150b561a8c04741f9b1e625aa0bec07102f907ae0c6848c830f0b840c34179b1f205e20f4d0e912a9079e3d58a50817716ac05d41ddb2121f4a0ecc7150725039e17280e682df10a40b741d58836489a0cbc855050906562128512830f1ba4b054179828666d20bbc41f2e1105d638581ea825f00549b6410d8c521d1a07ac3a71219037e1e881e6811f18cc120849b0ed64ca407a406180c20052041c2d30105019600a86a309b200542d5876300c9020e1678257072d019e049805a80cb) (ReplayFast.packedGroup 6 0x122c0778b8a850311c41168c4c83bf3d540a780ef01da010c0a78019007a060c2388cfb03be034e389870f01a637ca0efc471176a33ec535804902da04d403e8a412a56324417c82df139a0db442682b31975060e1d380ef2f4100f6549847d0906239cc5586cf0dba0b04168803d0e561b0c0c1923507ea08b40ef8adf1ecd077e0e082f31895060e23e86cf09060b0439598ab1526060c549846d045a0bfc14041c38bc2071c11689e082e715b43bc817281a734042f28cfc8033010c0a781c301de01a400c80d30605070e0e183ad15260c0a0e1c1c70386034c0ef82311891077e9ed8ed681a72a4c24183a907ea034a0a7c14f056a440c0ef8096856b010c0ef809705690cbe2b8854b19b10c66207965d21fa071c964430385ee334a0efc14f03be010a15ac57106322d720efc27d0ae23d8c29f823f0569053e0768043029e02640ef8ee71c3207d457d85fb1d62386429c80e11585077e181846503bd0c0e1188099161a077c205830315f63d9c0fa8e3083bf0c640ef431f8ae20f4466c414f829e4f640a783d1008615c466c83198a9614fc7ef430b87a20eb496481c716190c0e0e39234829f053c232814f01da025474b82312a4e258c5a882ff16aa122c2448ac3230a2daa17fc47d0d9e62ac24182c101a61cac0e282f398ae125c5c54281989633bc0e288e70051053e0218571012a3d8c29f8b5c81db09bc179804301da053c74b41df81320da20a7d55f07e60a741e783ed078a16c41d682c9089e488c0ef91b71016024c0a78f6a83bf08c469a8e77094e14fca6e81170c6e39120a7cf630c46259454740ed829e0bcc02180ed03be3b5c1c58421233a220ca0291311dc5077e2d8923900860bcc0a780ed236e204486d880b216a204c420823103be416c6ee8ddf20a60cbc253813506fa0a0447085cb0c6e3e9c08b96f72f86003a140c81121b618a46ef8ddd1026210440a823105022244126801320b2531c2e582fd0c6e0c847d387512ded077e440919d008503b62d88e191cd203b491c8e7681db08c469a8d3705fe202c03b81171c8a01bc05086372e0603b40df97db236a077c0e642ff8c52514a0a7c2f3008602640a794050ae2152c5ae414f9c9e3ac40a79147236d0bee0de8b5c85e747bc17942f788e23d52179c7db05e303bc1ea85b1042260ba177c04107aa183c30192332ae50b76b3580ef330d010e0218f3a852700ac406976480873dec14982dd00863de47a591071c690a4e7bd829309a20b747b28293008638d474d82d31efe366c6cc855304ea3dba170d22b18b50b76149888f1ef60b8402182dc85c30a4cc978f6500863dec7bc80011d363d64118804107a2312452682e111ce00a40e081c5330e538caf483ac85c308c40008f5923120f1c7be83ed291a1b4493e42939ef63ca41498f6505c215847a5971708710a4e137829285d71784cc342e180863de2149cf7b00860a4c16ecf791d3658ec7a542c783f206fc0f042939eca0a4c02182c685a747948db42c79e523de4cb78e3485270a4c7b242a3918e1e44834429385260f4404a8b468537449c1d6429384460a4cc8291f880873cec7bd829b2bc23d94163829b00860a8c74d82311e9600bc8be965b089e3dfc71a89010ada5fba166c2312d8d0a8ea7082a2859703bcceb42c79eca000414d92231eb10a6e16582c700863d9414d8f6f1c6a5d9444d887725ba3d2a14dc08705360a8a165c2c71eca503c15142c9879e173c2158cf311250b1e7bd8f65058e0b241658eed1da25dcc70e42cb84623dbcb628f4a85930b2416382bb879e0aea164cf65058e000476d905d1cda65ec8db42c79eca0b1c77c90850002419c1099091083e0b24b26904a85930004cbb9066858f0b24cbb8f6f1d364b7c7a54043858e578402142c985463d92163cf65058a3d9415183d30ae22d4c66c42c5812e0afe2b88a60857b15c415ac22d189d010e79d80431ef50abe1e99970855755cc10982a581ea2a62021cf6500863a6c1188f4b2fca3ca214dc3d3168d0a56118924080873d9414a80950002010c92b829b079e2d1a021c40b05460f3c45f92ff0086505c1d442a380023d6214dd0691db639b414bc2312ba10a567b280cf8ae22d4c06742938446000482e8edb075608c491f4285a446501213fc8dd0d3e4e7213dc0972b9109d63bc83af08160df412295030ada12fc25e928d0fea4b440df911f03990996ada88c484ab15b4887425390262374910421b87a2083e0209189041b239c0ffc0ef00f907f6ba5839a83f71034b2e80f533250646684806706320c340c881a317da324c6528c11177a0b7c37684f083134d5c1d38fb282e3347c0d48a26820f2e84032c10700ca067400a817120fa3f84772901b02f70d740bcc24d04561c1c9014171802a019408381711efa05e43c0817b23e2226c450928110ee21240fe8ec51ac20934129967c82f70194083801502f505e60ce810702f205c20bdced1041e40120bcc7ab0ae615940674171833a041c03280151d6a3fcc7e28fcf04565f5a083c107316201947b2801500ca041c0ce8171047605ec0bc841f0aca095474d41798476381c0bc417b9ba605e20b8ceb51fe63f3c20f855f04a9041e5d0819d0f5615cc0de8065020e06240b8907303f63b920b8c01500ca06743d581bd0ae6041c0c4817104760a4c0ff812917da))) (q (ReplayFast.packedGroup 6 0x130410891ed18864f9c0b482d5311100ee7b680830076000c02195e101a90486210940081ab38c40168d8f1b1615b474b823100ea45f4405844f1102467409b97d31eaa51c43b88765053a03543714083807638c48838f6680773db404180032432010c74b8211059600bc1188075101622042b682f71b123d543fb917d14021084227845300760eccbe9817531b5020e0018f670b1e4864bf88e96800700640418f4f01063dcc04180430242107416882bd0086048420e808300323cb4a618457000600bc5d292f31d3e04444c68f18857b010c090841d01060af4168d6371c710af6447804302421074041964d1d3d04867b48083803204840418f48830f07d4145962e8107010c0c380832b2a226c253841d045a4fec11f89e2841f084c7a84121830e010c1078121071210747938d911b2a153ca94889b121e55e49fd85d12442162c2c8963c8243083c1c481870086107404180011b26365c7ab85f9094a12cc789812102a7054c9f38a70842f10acbb1420f841e061e00c8f471ec6061c041897f0086129c0c380831c623db40168629045a441c7b398bf1eaa4b7422b853f10fa21d4a6588b31082669408887511ed608fc1be95c506460fcc17e92292425061e7b180830086223c7928545047e0af2041c0190086020c0c382df05a20bac20e80012062397c2a0821685bf061c041801900860b4416f82eb80023b3216fc41d0462000481895952ca6226c111928101de5a4c03b81171f390b460c3804301060e2417941879d2e3d8c96f818380323d1a041c1871d32060c041820faebe010a0c3c1830106030c021418380323a4c041804300320b447a440c3883a00bccf640838106010406183d3042242ec56a99d6818700647a38e970462542440988dd27a23d9a041c0191d2e3d1c061956b101e21e47b192dd1c61011e08b8ba48033020c0238019019f00047ae4083808e010c00c8083019e0c6404393d907a2083cb8740ab808202ac05682ea819f020c067808181021212067c019058a1344041c0cf27b2033c91181830032011c0418eb91c4265bc77f40838306006402380cf008602646fa841d0a8e2d7421a8083030e226a041c42b075e258c205808308c6549c2d2928d27ea1b64cff4183819e488c02380cf1bea060c7828d6504a9060e00c8047019e010ca7b889b2502060c9a38e88841f15042a78fea819f083c06783d1008e010c16f832f1fd50b7e00c820f019e010c2a0831e841f033c00c804700863a7c7b98541083a10d444d83d1041e061e3838f86819f061c00c80470086024c7b980cf083a10d444c88971f120df459c816d083a129c09a8add164e0b6c154884d10da5274a508516830f00642a38042808f061c023827d008e0b7c0218019030e64bc2b88b5314fa0bce000862929b23d5a16fc18727b2061c023801906320b7c1e880872e1d0b7e18c808716a50b7631f94d88517001ca6c4281a48e5a320c3c0470032061c04b9103057d061e26880478032010c0c38281008e088c2a7841d0516088ca94889b0002153c20e8ed9094e4fec2b88a7c808f011c0c3801927b2033a168c41d0a82129caca886111360ad600393fa8503006400081870086107414082230a9e54a4430889b0006207c9d880cf2b523c3a140c231030e011c02083d1012a4e94964830b161a071c89382b52cb9061e0218019008e061c14082bb80023a5214dd9430535061e1e8854719b2061c1168c48830f0f4452699770082061c96481c70382597447382b587da0f1a0c3c3d1034a064c0d49987174e302c65994a7038e64946738c8b19c2061c43740478032010c023854701320afc20e828bac6248e210bc02b10c1011e00c80470002010c10b8e251dc20aeca7b8f01113a07d44e0805101ae0a2c23295208517151c20e8ef50ade0a2a10bc04305020062023c04702da006402180010576085c15a94051db10ad625394f71136107415a896527f50ad615a84a729ee226c48780011aa6355420e81a5032606a491090c70bf21bbc3aa838f071a28b44c489b7259a649210bc41d0462151ca7b88611136001c940821700ed0b069f38990808f011c0c1801900860b0429e82751d3214f420e84351136129c9fd809312c909d620e843511364a04118807702da09d4ab542c18032010c20e8281056a386c7778d5f1aba151c0fa8a7d18564e0c2fd8a712f3a3aa215ac41d0a820a2e2538a7d0bf10a0620e8433113605b4118852f22a609d6003821683bf151c66c41c38082111422082f50051053e2b6813d06fa05cca8195e90369006600c8f68810304ec04084650a22541405a81a5221e005c9578a6c8033053c2688018830754041be856d305a09d2076cafb038e48e200cc0ed029e00641168f671c6207d40b68093161a2bec0e38b2716ca163474b8c3921ca0b6c196913a807b239c84e80b48033053c076804300320f44020822d007a0eb4b2e83ed07ea0f1c4739127330e0704624403da7b20f44020803d3092462416e403d8b7216941e880410e2a239c0e192c9330e449c0d28bb303460ea41f683f523a628542ed8cd9156e447200cc14f325e053c00c81832472010c076814f003200f40c181df05020a2c76b8231189a03bc5c5849118ae447c0e8428b889e0e2c210847119f63134320864504620a2c771428185023b5c1188c4d1896) (q (ReplayFast.packedGroup 6 0x45c2a98bec840f58ec7b840bb911e02ea0d6c56b010e444c077813321720fb41f891d9036a06b43cd8381332e4bc2101c0ef016e1bfc5c341df897625ea05dcf6d340602ea0b9c4231ea905ae08b87ca81773cdc05d8e9682ab1de40aa410586fa034a05dc0bb1ed9030e09a8be081773da408280190ad602ec21480c31ec612ec3cd837d0ef204f40aac7f10f2a04761be932f33bd030e7b5811d06fa08c42b5807710262374a6f87510fe203bc09a81af16fe2fb429680c2823f0bbca5340bb846202ec7b19503067a113c205917d1e8d02ee05d811d822e242205dc11d046201dc05d8f6a823b048c12d8f6b0c022f32082c0190ad610b44928797023a047c6fa907710e61454b8c82ed332e04141de869707e60cf208fc11d00321e5c2b5823102aa084c1be8a3b259652943a887790ee641d45d9811f330e40ea0aac2ed1ec5053e2c78728823b047400c411f805e603a08ecf6906fa4b2c3a88231259e3c4408b825300ed034e07795a68177202c7aa8bfb1e21016e3119940807748ac52f40198006380c001803b2676006415d80190076000c99d8ee5002a3ba42128ec126ce3b9c76b938b110a221a00cc0030076006402d9a031e85016e02d8001002a4cec151405b883a005499d8547086a226c38380438002379c0ee4019800600ec9a18f65000600ec00c8f632676010c02d8f550a7e11c467b8f11022e2f940cf8b5480874cec02d93672cda1184234811f081a4ce41d380bb08e2377c02140bb99f6034c9bf990a80b72a4c5584043881a59b4234846126fe1ddc18285b28077010c749804300b6000c00a988f007602ec74d85470862226c43b87750ada04dcbe985a7289d02ee0218e9b0006010c02d80151d42009c74c405b9d2e010e021805b0005027e38f843880b718f402c9a03006d010e0018f6d002a010c810901b040e40643ba8dbf1aea0ac404f93868087010c2b684110eea47147a38d8b013e08acb754043802a010c7b18f4704063d92021d07920fa40fc22b853f2f0211bc7d7403b9ace00da00ccdf9006d000e00c80031e7d006e80f80012029006600d805b0076000c00c8f37090a00049ec8f348033006401d80430006016c17f8571058a0f440ef405b8006016c7994099801a4fea02dc0430006006c01d805b1e6e3c7c79c806b87121074a94889b07225e7c785405b8086000c02d8f368077006c268804300063d0c00d803b1e663cdc05d805b00d63cdc20e9511083a0e2444d88772aea113c79c856d023901ae72e85471a5e0e2420e8431113602e4bcf8e4080b75d7c799403b911e006e0018e910036010c00c80030076026402d806b057e38ac93b95a91e1501ae2a3841d0556392a02dc54700b63c7ca7a889b2502608c72c953f1236389a02dc05b1e7100ee02180030032006c01d8547012a0bfc9ec83d1315d00ee04a82bf05fe0abc13a841d2faa01aa00dc0031d22006c01d80030dc23d0c17b81732a061bfc3bc837d0ada1fc4313813d012605ac0a781b13042055418293c10e46117c3d49327274253e489a42f7807600640218003083a0a2c1858e5c851753dc44d92810c520a2c954405b80b63cca00dc01900060bdc01d80430032000c00d430b8a8e0aae01583ba8077010c00c841d00061b847a182ab063e00ec1858ec3094e15041e88a4f2c8d00ee155837d1d7a5d7c761856d027a540c0b9803b01de06bc2338318863f010c0018f4300320aac17bc0011d7d0aae37082f70ada0df43bc87f10c4e0bcc0b9950305561bfc09e80ef035e0d4418c942101a22e4218cc72b2d2645b2185d50302e61bfc1be87790c4e04f42b6840b0b3a59fcaf499f28557540c000844f083a1194a648ffe85374c2c02083d104260aac1f6829b078d0bde17b80ef026a0bfccc39977060701041e88201007a0f1c8c483cb07da4cac93e42ff80023cd217bc2f71e6603bc20e97d500b6440481242f7800210747ff964d201d0bce1f683f90489006e11780010036396a168c22f003505a638983ca807715b40b440199e6e000e00c803b00063d3a0b5c13d0ada1de41be81b130421fc41a8816a8307172c0fc40038006578401d80030032060c04a827592360b420c1c043030600ec00c854704ea3a4a16ad3d330350b460b1818f15d9060e01d8182856706ec3af40c3891e2f9201dc003008600ec06182b31c720b4404b8f2d05aa0b7e8818e9e85ab54a444d88772aea113c93b989a85a300ec0618f890086000caf0841d1d3e151cc0c90988567030c01d804300063e241598f2d0a9e1074bf595e11d3d0ace20e92191d3e00bcc0c94c0823b24dca5440c38186578400140c38076010c20e8003023a0acc0618e8f1c1e00b424394c1059b161c227953903da0af60a19536856700ec08e8001012a010c0618e8f1d2a54a444d890f168e0f4c0cdd3d11d39047601d8043083a000c15e819b009204f40b6841d099e15b4a81837d02e6113c38b80c30a8e10bc5f68cbd113a047445388230566128a15ec09313260b34751419b81863a8a0bacf8504263e2a0b4c3d303bd00ee01d8f68810759bca81403b8006010c01d8083012e440c718802d1e4a3a5c1188075102220bc48d924f1e21020e0218019000600ec041816303363c44af08f25012a3a5c06ac1131371020e1c880951d2e020cb1d82af1ecd020eb9b812b31ce) (ReplayFast.packedGroup 6 0x12400a8f6b1c0665a474b4049803205d4033804907a21eac16280bb32ba3e0205dc3d10401019e0338049019d019e7b4804982ea13440ba804927b20064073806702ea01243d592572c1e102c09e81910ea2456c05d80c3033e1eac0c9800102e2404c156871b195a042c5f98c1701f63e4a0c8c0190f56495cb07819f0002404c2af995d0e36342402e81a31a35039e0ba804900321eac92b960f00ce4074806871b081604f4073915b2036184436d40e79b7e35d43b699fe80cf05d4024840b01ce1d440c8806700820f44985965d153203d48c4969d224d019e03381918032039c3a8817500921eac92b960f081606a2033c067003205d402487ab24ae583c0c840e780ce00640ba804927b200043d592572c1e072c2b4855f01ce34220e5c1d50abe36b2033c019009205d492b87ab2c1e0c1400c817500921eac92b960f0816019c3a881a9827a456c05d80c3035205c4156832081871eac27f99f527ba072a05dc7510f5614f43dc87bd0f5e13fc66293dd1a39019e0ba804927b200640ba804924ae1eacb0780bb00ce069406181a389da5482061c2ed1a35019e3d592572c1e342c6848067137902ee00c8175009214f43d592572c1e02ec74b8067a4ae0bb4118813d0f56495cb07840b18ae0c5c0338f6719ce017402f85c30a1a27dc1d396688177346c3df8d1b198e12640d18bc2809305d4061933300321eac0ba82a901860bbc02480bb033f00045b5871b2025030e02480190f5602ecce081750552000406187571406403c1e882f719b1030e05d804900321eacce0817505520ba41e8819f2c1a030ccae8ec68187657481280c3022e15f20cfc3d10082342c0d2819e85d3000475f98ed23d1067ecc3811f061502ee00c87ab02ea0aa40248ec1203240743ab85550e36067c05d82ef1a362fcc18d822f18ad067e08b846f1f2902ee05d960d1a12067c5f9404982ea006417480490eae1d443d582a900023d5c02083d10abe0c64100d0ed04010c6666c830b8f5615bc0b884290a3e0f1a17bcce7034a080608f9986809305d4024933300321eac0ba82a900920bbc174819180022dac073c71b1eb5012600c87ab02ea0aa417480490322039c2af80ef0082661c0f68201011e04d418180b7148210a43818a6d0f065cac15899970e8a1cfc1a9831d048e08a413688451092243c45096c30c95039e2af80e683230ba400080190f5605d415480490abe039c7ad960d0e36064402e8ce685530f5416241918abe01240c880e684d709ac62b41918f5601f40478135016e028c38187830e5e1d0c3a2873f032215bc0c981a92f720c7420c82292259039e68581930352069460c8cc717860d6c64b82a9227e039a174c01905ee00643d5817505d22db418583d52c1a0c12185c0190f5605d417482c52bc60c161768b6a85df43b455c42e9803205d43d5804905de08b418283d500ba017c7b1960d05da2f0461b8c5705d20c5c6628c950552214c3fd80e70aaa305c0c98d08860b00643d5817505de0b14176960d19cd0bbe00c817505de0bde3ab8f6285df1eac67483d500ba017c1768d1b0e4a43a4a9642ed8f5618ba162c2110b62598c30f9299305d06b620e8e9a82eb223c0ba41679852059a0bac1ad1e7e06b479981ad1d2205d400c822f30610aae2c78bb08407440417f41ad835a080c7a7426b845207a46738d0904d62daa101c1ad02ea3a7c00c802f0abe5de4b5e88f71ee506b60d682031d2509ae02f81a9186e09ac6624203835a05d4000820304a753847a2420382ea08c40d680190f56157c7a691e90e36226c44c928100ee01d4088800701de23bc31492e7016e5b647a487251e9615a468441ad82ea00640d682bb04060f4c02090bb22020694bd14203835a05d400c8e9d0b1e47a444d80ef026a21dcb8f41ad82ea0064118983082eb3cdc4478f691d2e3d1c077801902ea548422794ee82eb08c47b1846f0eae155486e8f10817f0c143c140bb97ea067c6854019817e64bc05f80bb003205d47a992191eee154c1c48db11b5e021c0369113265e04cc1f883f3082a3c7403f8f89095a50ec7c5894d08363d840209273240e296c17c4175803206b405f415980023d5a05fc0bb003202fc0ac817500024cec7b041759d460054b4f8f531f165ac47bb4159b40602fa0aad7791ee902fe05d8019017e05547a180ef0ad60df409a81af02b60564c168d7504a60bfa05fc01902aa3d0c05d82031e7e3a44077856b026a0df40d7815b02b260b40ba8d75085250840778ced2e5602fa0bac22f00023ffc807802f05da573c80b4155817600640aa920f02ea3ddc15583d11d4604d499791a91e390ac61ba836d05ad0aae0008f6082eb05d400080ef0ad604d41be81af02b60564c16920f1482094c7ab417581de15ac09a837d035e056c0ac982d14824cbc0ba8253808210a41e8998728420f1c29694a482eb000474a800104a504162b5810482ab02ec0aa8f891d4600047b082311ea600bcb1d95cf02e909d608b88f482ab02ec00c8275055615ac1be80ef026a06bc0ad81551ee50aae077856b026a0df40d7815b0556055474c42ab81de15ac09a837d035e056c0ac982d14820aac214942102aa081e1038f48855708c40008f571e8a0a8eb2195028407133c1014275899e0064101c0ef0ad604d41be82030fea1dcc5c342539e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x44415924c823b2524a6c406f8dc23a4c0378e2c8217228c418889b103e480408a91252af60604227940c820b18a49da406fb2663a4c7908233303a0de43a8983b00de38b4082841f29aa226c94099311e1901be00084cf265e5b0403789fd206501be03796c101425c0c1808a150d9246d2082d81d0ea2041400a810980563d3c1178dc4820b00ac7d184ad022e31e2073c2412d8204a450c86d5333e4d54180877d064902ae09f86c73199028e11f813f2e7e073c0e880232c45017e45c989127ce568406582d68093019c2b982fa808f1eac3548002803718c4bb74019803a0bc409a80ef0032019c1be801d00a6011c2b581af00360104214998714da665a023c13501de007400d8303330d006e00d805f003a0086c9782ba80370064085801900ce007402980a3003200740338021008e005402f846f0036012400099c31f2500861be8053081604f43bc82f32a06091404d8403097e11742b6840b2cfe0ee401040478032019c00e8053008e028e02083d10155011e00c801d00ce017c00080ef026a02dc22781ff01460334011808f08de00540298f0f008e15ac3cb842d0a6a4c1c40c840307725cac96881cc808f00040739061008e419a073c1d504ea0562055c42b2312474c34480ab0419017e02f8019003a039c35c933b1ea9039e02f801900ce007402980e70f2e02ac7aa40e7803a017c10d8f5480bf0074c97805f1d2d026e205833c80bf3cdc00c806702120064033801d133a017a010d2d121e20fa40c8802122da2eba02fc3b10032019c1be801d01de04d404d8f650ad61e5c2168105035e056c0ff80cd016e206408e87d717460e9c02f80e6813704d407783b10032019c1be87ab02da11bc04d87d10fc607fc0668f631ece11c40c98a8717ce2fa45e887192371064e08b8f10813711bc09a801900ce03bc1be81af028e07fc04d822b1ec6040478840ab80820f440778069085629b48c482050ad6665c23d88f315d20dc4202965d153202ac0d740bb8bfe182c8e983ed2cb9020e23297d28093106c79a401d803a020c02480ef0405020e00e8083111e3a42041c01d1e6600640339a03003a020c05d8173845e3cfa07dd1530187107c7a040bb92063cfa041c01d1e79012679b801d8106007407d800104a5007600e921901063a4c00e801900ce012406186b8809303ec00e801900ce15b40418053002a3d3c0248041085629b405c8f0d027a540c1be877901760644ce1841d1e965c643cb999701ce047414187ee8093020c02480fb9e8e020e041801d01f6064ca7081728327020c00e92190032019ca8180c3089e3a7c74e858f03f906460d7805d036105d605c8e8c82e7486415d40fb8106007490c8e968187005407d4083805e020c061817329c20004ae98f5e82e7030c041801d0032019c35c822b005e6664ae79153083a3df20b8c41d312d05ae1268f8282cb6724a4640fb88221dd42b6805304825a7cac9824525ea4cb425f84bd2d6e1fbc38795988187020c000801d003208ac07d82130d52030a07dc0190546019a041c01d003203ec12d8f6b04561804085808308221abc2d58f6d04821e04b4f89d72d523d941348787187d020e00c80830d75042e0338109b4061ae207dc015005e00747b4822b10ce18a47b38211027a4a7c2c380e781de0682061d8311ec102ee21580412b620084af4911f00d101260008f44803b223c00e8f49003a0124749408788525cbcad8404980920074061808700023d14077910101760062043c04900321ae40008f45026a021a061c049003a00547a782310aa610e444d846f25024b9c786401d803a3a640248001003a04d400c80c31eae021e0778041010d030e09a80ef0032019c05b8b87089e1c0ccb095a2803b03bc00c80c30039021e16583d30bfe039a00ec087026a03bc024801900a601f400b801d004602dc5c386c90e061bfc38281cf2a560be4108836d00ce1ae415d83210f320d243f781ab0ad60592073d5b1309210a4b3988e721b202c2061c7e50177680c0334087b28a0126447804880cf1afc00a86bc80933d1c74b822b300d0066033804900320674b4f80491c06012400c8087002a1eac05d99c101863af47618ecb1b960e24217862d1136509c2378ea48187012400a801904b602ec04380c32016400c614841f290218b44f9889b284e26ea061c0870176651479c40bb810e3b040248019033a021c80c816b24764002043c08700cf019c99d8048810f012400a8019033a021c05d92190ad2096c0618c290abe31da061c5690186157c1268c7681875fb475040bb8092380c00c80870092005405d80c31d26107c1c48e990ab218b4a21846f095a3a32061c0190092005404380bb01863d24383889b2901030e04397ed003102ee7a88ea1328a3dd2043c0670082012400c819d085229b400a87ab010e02ec20885690976096c30089f108b6102431a84d708ea63d409b88288177012400c8f630aaa1eac12098eb0c5e07a4135408782120122033c06705fe3cdc033c0670092005400c8e030abe000421c8e950e3e3d7a033c049002a00643d5806726ce042402b825b0c0218bc63f4067803201240ce969f0032019c02480150002021c7a28e951eae3d7c0178559083e550c08b846f1e1d021e043825b163a09347af4067809200640ce80151e8e3dac7b181731212) (q (ReplayFast.packedGroup 6 0x68e2148f751ee6107cc81822903450626100802b0312094c90797e31e5d094e25d8623291a226c940890f253a044406242019d323a849078e8f291a038444e89c10401015e0088057043750140ac4169b1c23d7a041c28f1eb9015e00886e10106015a062c40b08ca48e4ab68500810703140b48e9b010653dc106c89d13823a3c101c0e1040301440dec1ed09e5020e74d8ea10c4618f40b88083244653dc44c86b71d463a7438d840b2b52657c7468aa32dad020e2a386230ada48e404185870ea2042a0c4c02b2c4e3dd20b4ce99018b00ac0b8962481331c540b440578132024402b8f731d3e488c0b8821b086a226c94091e3045200acaa18111041a1de4c3a409980ae3a7c015817122a608a4101405780ae02640a1878104760d3c2ba80c481331e0411d837925ea04f43c0911b081a21a4232923916ae3ecc0c488d10131031620682011a25015eaaa8e99005608ec20681710866226c940929d0222015c048857116a60afc35981bd13ba3ddc5b180a132be617ccdc836b061a2b8405780c51449015e11d8379043e01348cb856f00ae3dd47b78f712b663dda10fd32d13ba1ddc191421b8a8e15847f8420d8d6e15d45ae42039ee6488c09e84652472540c87489dd0d6e3e1c7bd8f89256e3e02100c40d09fe13f41fc8d11074e0f120dec40d037a15ccaa18eab32be143c7bb40258a8e46f2008c0111c56004417f802500223cca0ffd2d103a1072e02781ca8217042c21c41cba75e4b4423482e128d5069e26781a6808b025c11f90fc804b0044012840f008a09ea0d3c55b11f5011600884d1004b009474899331e3d00960128e91332a3c2a012c02513b20054748828b1e7d0096049802513b2030c26786e10a0a150425381a7079e072c01595430222096caaf804507da0fc41e282c083973b2c76489492875069e35c81a700050096aaa8e910aa6030c2db802b123a08a424981a28023009400880011c5d004601281cb002107c610f9186839714840e581f103fe02447078e3b1c7238a4119822f161a594caee86ad07c6204471e90db300507fe0e581f11c1e38e41458e350aa610e4997889b1c4e4a0411792e683e3005471d41cb8a42383c0e581ff040207c4101855b1c51080e2678e3f083e550c21a80071132389cba48e3883e307c40e54201898e10a4c48815d03ae5c0c1618d17078907fe0e5932f0aa6107c21a889b303a48043a896f71c4d07c6214823b034707742db81a28397072c7248553083e07c421a800726dd07c621a889b25025f7471341cb9a56075a026c23b0eee0c9a012c011009a148401241a3a95e29b20a5cba51e51042e46b8646809f11849dc4025804a068c04881cb31c207fc74e8e8f0c46523444d890f0c0e22744e08d471132156c6a481d71d1a12b40bb810b0292638c003893b029607c402741ff879e133c2a98b4716821ad42bb41a38396188cc709437113648044878553034604d4c0e8e8d0ea212b4cc481fe8397072c74f8d4903b9072e31698cb004a107c01581cb04760804219889d138216dcbe396f900ae080c106842914da0772106cd9b03b9080e26785050a8253642b7800d14ea2a0c2f595aa8403367c0ee41cb883e10cc44d928132623c646d381d6804b0094067c0010a423a52012c02500562034a1b4025883e072c100802507be4ce406740258406103410685a90d6208f4523968d0cd6044422787510049083604895bc84070004a318ede8403000410093311d29080636f8ede8397632cc6280011bca075c0008fa9104252320d4c5412b2a290c44a4099859e0c1a026c0110352148402680991b5607747c34099802a3a7c00a8da70aa602647bd94f711364a04c9881d71e3102660158015265e3c64256811732624c6c940875111360e1c8f98f88809b01347508dab2eca226c940993103ae3c6a026c2932eca226c0e581ad1d36129c15a9765113622744e08135013201320e5d765113648044878553265e3a3425681350396136c22781ff07ca0f9ca3441ff8c8e192c2c382292ead0136027804d03da035c0fec233306d072e3a88757133506a629081a900de156c0e58ea11f0e516c08c881531ee46620e5c01532663a7a0d4c5210352072c7508f2f32da64c20e5c521035266540488e8f0ab6133c0e582331616164c58641cb822a156c25698cb230e226c0859201029a49bc26f8e9b1d461d4432286ad06f61e5c5b295570fda16e439541a983523a34c998f08835306a40d181191ae2075a0d4d2d3034735240eb41a197423e1a0cfcf1b002a3c620cecf5f032700547ae406f84ce3cb2008c06f2b4a3c840378011032606745d08f4e833b08e42ad95851132226c9008623083e04fc78684ad022a4b1cabe84de8327049c0c9938f1e9d064e09682390002107c33a806d1e423d1403f92e5287e0fc444d890f033e082c050982927ce28542c38261317a61c47a940119c5a064c370806f2b4a00447a881a1033903de263837f01ee5c0a0d0c23500023d146bf842d25ca0fcc0d0820b0d56173c2e591d524ba43e434b83cd02de1e7423a985b30161b8a0d0c235025a01fc263819f81f218f4477837f01ef03dc125419d9e423c342ad91871136227490089c112ee4492008c01103273d4400a8f4e802356940088191825a4b940c7c3f106bd004678686291e96063c20e8f21022a) (ReplayFast.packedGroup 6 0x13e0638235018e51b402740c7809e00440638189014a00540b896c70866080e114892911350626063804f002200b40d68e9b03123a3c24395290a9e161c44d889910ee225c1ce844f04063a7c00a8ea1046e631c75187872efa0b8c74642039d363a3c01681ad2b023a74105802d2a52226c43b839d089e0a420c4ce9b073205d474f80651d3a0054750802d0a8e53dc44d88a110ee22ac09b839f0b0e08dcc6397f91d461d443e040658d6201940c48ea282eb3a6c0d6862900023a546a483890a8e10c444c96d902e9031e0278011005a031c05280f1002a66641018091043a3cbc7c5856523e25af444d844f25020b8ca9f8f1a843b178cccc8411002a12ec0168399083e59dca4696c7113608a496095712c1a0f84c0b8b49128e193c2f585e509ce2bcc5a284290bbd080eccc8411002a12ec2b492c111365234c3140c7818e013c008802d07323a7c00a8dcb0406024410e94c1089e08dc96a8ea31d3a0f840f495ac843b3a3c00a8dcb005a54bc44d88773139080e74f8569002a372c25d802d138a5302063c0113066087474782031d3a15840634203802260cc10e80011d2a080c7508e8f1a92350c04886e10d56173c2b080e10416172c0168afb16d25af45d88ac3089e1bd422985872a76663cba893b902de1cbc390421d809e080c00898330dc23a84314821d1d3a163c870887d10f2237444e86470ea20e1c11e421db0663a84b8c80011d2a3524016820b0b9e08740b7889b10ee0e7c2c3813714e6073210ecea10ad21aac10e823da3d23a8a101c011009e00b421f948c8343107ca46889b10ee243c01694c1089e15a409b97d30ea25d8411492bc809f080c02740c7805a0aaa027c1a1009e004400a8f732b4a3c9c01680c729fe3dc2063d5a51e4e08d40008f57085600b4355820b0b9e158407080c700620f342368843089e04fcc6840c781c2031cb478587100e497c30c88a92c81068611e804f03420042129d595287e3ca20d0d8c9034200b4ad28f2f0ab6094c1558f8284a75694797924310ee257211ec23d009e00441c48f751ede094c7939529113209847b9862d2db2678478942619eea094c7938487005a54a444d8877073a1bd445088e3113236546c8800104360e24ac082610b1608d410592250ba212bc46088cb28c200d4ac398532a9e091cc388f7684a7094c4f68f7284a70e24311948d11324bbcb6c8f12847b0044027802d0002094c1308f73047a3dd47ab84292cee161c1cc83e12b6a073a130c21b005a56047b84253843608d46b685871ac5086e20f8f74809f00440278015014a3a64101d7730021068e3a893c2809f013c00881a304063dd410d891100dd086e016963702e24cbc2f88f1a8407068c008802d0403372c4c241a38022068ca46889b250252fc20f802d2982113cb3b8587014a0444cfc41a38022632474c404f802260cc6e5802d130500460278e2b0022013c799412f8816253a02bd1e32502226c40988dd2472161ca484011809e015c00880812809015e0278011025e00547488f3f00ae0b4479d40579d221b840008f35002a3cfc2158d77097608bcc81805709aa083478f412f8022013c00086e11aee3cd47488f410056488c07d82292c4e3cfc2db8ab1289604ba008c04f00223ce2045c6750bc60f3c2e785b1168a2d0c2bc85c5119622dc2cb86f71645013e027808b1c5904260008e708117013c008808b27f238ca045c04f00221b8404580151c6604247078e391c5218a41178561077e10e2084ce331a56080a045c04f002238cc04593431c71022e70792390b0e38ec11784ea809f013c008852131fe3d22041c08b25d5015e015822f255247ac9408751113647dc402404f809e015c00a8f4f0106068c027802b2fc63c82041c0570346013c01580151e9e042411792a90ea2640c940841d11363d2c8f483871ea5013e02b80110346086c00a86e10106024410082531e5a013c7bd927712363c62027cda7009d094e11791e33206204c94083e5083a237444d91e9087214f42b08d711e523cc4a3f86ad12c648da027c4bb0816119491c804f028614042d2877e840300547b9802b2fc63c9a041c6e1002a08040418da7040508361d784bb085615a48eb840b027a59a48ad845d246e1db43bf922b25a2007c96b4083840200ac3148082840767fc3b6981c840300547b98201045e5a24c814201805618a411792a923924a043a8889b070e47a47bb41a380ae00447498e99034608040d6820d0865080600a8e9f081612ec23292390b0e3a3c2b0862902161d44c0241a38dc23a6400a8e9f241e06b491c81370866226c48783af0b4a352494686290189015e02b80110dc23a4c015800103463d447a48d7f1e8a3c84a46889b25024a7408881131e1a1304b2f92a91e9e104417188253396592a0d1c0571ea2107c100801100ae3d24749802b07c2068c474948d22a6226c1149281253a044405e8f530abe1c6c0f48cdb0ad23d2c3c389dd19d50806370801100ae3d447a482010d6204dc1018037026e1ac420884bb09f64e6c22f820b262a16aca2842038d6215b42cd83833059080674981a38056589c7a741898eea4f0a0b4c41f2f95020e954822f2889015e008805702b205a4000808282d30aec000816880af015c00882010312068c10193431f0d080e9a1948d113a270490782031e59))) (q (ReplayFast.packedGroup 6 0x274c02d8e33014e107c1c4964882bf00dc058823928da00dc0af812d00b638cc20f80a700b602f4714943f113621dc058984309ee38da0afc0bd02a7016c33a8027071238a41308e32814f009c71c805b806e00b420f94c1089e523444e89c12f1100de01b8e0f01f6107c017965b004e38e401bc037083e009c1c4802d009e52346b688a12982238c22786f5014e12e474f8e8f2efe162c02d92611d19016e74f8d471a86000420f9707096a12dc46088cb28c200d401985c92f7e54e412781f3102d00de013803700b6054c707802f004e107cb2d8e3882a700040a9872d1a9202e474a4153a91a22641c4872d1d3e3a3431193cf03423a6a02dc027006e029c707802f00b6009c01b80a7083e4cbc71c8e331c6a1504430405b806e009c20f80a71c1e38e4719805b1c4d029ea46889b250200b420f89832ad60a62013cba1002a029c0a98e2301f608ac0138015014e054c71195092502226c8fc8e5682a7029c0a2c1451c1d009e00a80a71c76029c70780270f0200bca468cc32b9d009e05381451c36009c0a280a70712386ca46889b083e269a0a2c72d01f5048e1318400814f048c0a9804f04c6121409180a702a5048e0a28123002a3a820a2c153099e048c0278263005a005431e8389083e52346b694c1113622842c3844f0dea238c3c0814504b6024c6a18d47049a18b4340970110ba2c842bc843d0e721d820a9c12302a62e8401680150401054e091804f04c6054c2008e9882a72e8420f802d2982113ca46889b02460e24b6089611d19048e027812304561cb400a863d23c64a0444d815300de54a47be999923e23e2a0a9d17d089e1cb420880152fce13ec7be4123809e1cb400a822b301103ee05e80b1009e004409180fb02a6057c7098e1d0a9e10740b984a509662394708415f82a6099c0179833053a3a0444d841d0a9e4a0443b891d297e08a430641539c1e1e0411d8153002a55c444d9529291a3a0a0a9c7810476394c20e957111365442091c0bd0162013c00880fb034a383c3c0823b002a55c4ccc889b291a395c8f88e8a81f7013c05e80110162069400a8e331c1e087408c8e28817b02c4ad28037806e02c40278011017a03ec00a823b0f025ba42198001113655c470b40fb8002385c41f8e70817b02f4b7280fa81fb08ec10f87770d6626d4be340fb800239acb268e16817b00047358e1708ae154cbc089d2806f02c4ad28036809b107471a40378162013c00886e1017a0a4c01b8123071202946938e231c425c1c2528152806f08ec01b878113aa5a7c0c44037806e386c711932f004d00de091932f04760de40b880f10bc60e641f0804d02be15bc07e8b41113621dc15c803703d20a3466d85eb184502f6008804f016203ec14981a5027a1e04b4f823b017a06260b880fd113655c470740fda91a10c4741854d1d1503ee058804f00220a4c058804f002203f415180fa81fb02c402780111c4e04d407e8e1b1b96388c256818881fb08ec01780fd1cfa5f748bc92bc85470e240528e271c465edc71040fd883e00bc07e429db06612aa0a0c14108110a4e707828f802a0292133d8331ca909867138e3902ee38ea10ed6a11c7506960528e0e82e75ed471040fb9c3620fc73d4027804e3872058ce2b009f0874af08011009e02c407d8f3f04ce10cc44d9281005a4aa474840fb809e05cc10e8097220605cc02780fb1e8600440588f3f1d223c7c2b2822f247905ce10e86e10ad205cc4a9804f01f63d0c00881a5089e60f4aba41a58022013c0498173043a03ec0008399047a069479a423d80ce605a0d2d7f3097615a421691d70dc24ee42e5877e82e708742b4804f01f63d0c00880b1005a030ca60844f32fa024c2af826081f7087402781a5012e440c02780110162069404b87ab043a00b407d826700063a44a6084331ada5b1c227889b113a4a044e094bf02221de427e87e30fa21fa479f8645167a2dd45b8833105ce1c2424b83612a1621ac6b9954881f7013c00880b1047a087407d804f002202c40d2839902e63a4479f822f19d905ce28a887301a21e5c2b386a92dfe1de40b083430fe103ee02780b102e603ea0d2c7ab009e0044058821d005a1b842b681a502760a3c1338003298235b42278587295251c427e87711aee4a34149804718b6000480a958120250a4e17f829d0d710a3e209833c834b0044058804f034a08f62278e9102e645f201dc515088212ec2b6842d23ae1e5c4399719047a1dc401d423d88824b3c3cb842d25961fac1c086ff2456256a0d2d503043905ce0b98e9081f73a44ae88f408163087407d804f00220a3c14982a3002a0e647a181070d7a04ec0168015047a5304227910328da197c27e8b57034a02c400b88e705fe0f342fe83c68527013c10e80fb00220054147823d05261212151c21d01f6013c24242938eea00b409d856d052503ee0278015051e08f410e8011005a3a44a608d6d01f6113c2c3822933550a4ec0884fc8283050432a946c851f0a3c10e804f05fe12ec20884291e3e135420484bb08221b846bb89ab12b10a3eb4f821c831f049c0c795ca85070e2479f8f412f6e3c2a13ac79704d71aa434b4267883a3cea130c6bb16b908f620f841d205508760278011005a5de479c420ba50221dca5f839d073e04442278587288d06261c4936f2919031e21684291ebd) (q (ReplayFast.packedGroup 6 0x3d82091c01b0022010c118802b00ea4a0444d807102120004bb28f56821f006c0088043046200ac03a9281113601c408482630c7a10e42af8003021e1aa44638432821f00044c541098076010c00d8011236e4a0444d84172abd00ee00d8e9300360044021803b236e4a0444d91f91e4100ee021801b002200ec00d8011008608c48d8990280770a5c8db9281113608c413199030872105c6bd8f51120214f43a8976523d23d247a984bb0d5200ec27c40bd9ad2561a058c4ad06cd010e05880430212000400d8011002a010c05896e91cbe02f49c78d33067239ac08885b70486098c2a98281095a27e472140bd802a010c0588e7300365ba400887911c2d010e00080b11eba02f408780b10246005402141238036004405880010e5a3a52087c0b1003600440008ecd002a40dc20f8bc5320502c608780b11c71043e00d801104c610040588015028a38ea07dc7e3024502c605880fb021e006c008840f2abe3e04cb784d11e5903ee08780b10036004407d92231d3e3e04115996f32063cb420e920f1ef503ee00d8011021e3a7c07d8f72821f043c9a180b082770934750410f80360044131840101621034aaf801b0022098c04983b1002a16dc0878153002a1034aaf93390b6e098c12d892b15f62bc435e816b0276154c57a87e315ee448c1e0952b0051054e0c581dc8277086c74c87911ee9048e58c8b1f0bca2c6a087c26304b607b40fa810f1632165446188c92b1e2c6c89181cc821f07d40b5410b8f2e457c34c8403077a4c1a07dc02b13bd02c600d80b11e9e02f600d8123002102c600d8f4f003600441318093002a096c61489351ea202c4749841f0e0e4de444d88df1e9610d428386808163006c00880151ea2098c04981671852096c2148e93083e24d4499822b26f22bfc25286510cc2102201bd1e32502226cc8184390aa6086a013c42d04e9006e05e801b02be009c00d80371c6a38e4253804d2f6100de05e801b02be02f4058826312fe009c00d8e39006e38dc07bc553018f137421c4037817a009c00d81391c7200dc71d80011c5e08fc04291cd1c7a115c2a9875723e6226c99792011c4e12b426d40bd804e006c05882631c7200dc71d8e0f005e58ec71b80bd1c6a011cbc88e3c817b009c00d80b11c72383c017956b2502226c118915322fa10e4ab3844f2ef215843a88e332fe638a2058c0fb2bc202c400d80bd1c6a38cc253804d004e38e41c4964504a502c607d95e1003602c407d8e332e6a009c00d80b101f638e405e8e29230e226c43b895d1c6e163c1cc813f0496156c11c80c707ca0a240858751064d031e00d80bd016203ec714943f113621dc0138e3907320e2409f895d0c52509c07b8e26809f005c473804e80b75d7c777404fa312085c1f0401b804e013c02d803704c6006c04b813b02a6031c0879103035a0552063c399009e098c00d809700b604ec0b98001006e031c0b783e1047a159c5a085611e562a540fa910b006209c20b9c04f0002088c8fc910311363a5494091b682df04ec01b804f04c6006c04b805b02a600b4881815502de1584a9c96bd176207b42278587057905be25d8e8f0456240491e983122fa1d4429e8f31089e5fa20aac02d2cb65a1ca6082cd1d1d054e79791f91136440c94091b71d4104ee02782630036016c4bf802d2ef23c9c74c80b98ac208c491e405b806e009c0278263003601bc04b805b05be029e2b0954a80b75dcc7b9401b806e013c013801b00b6029caf080b902ea043e131802d236e596cb1d9281083a3de444d804713dd02e600083891ebe36ac7be94f7113202e4bdd8f1a814f016c00d804f000200b409d810f014e3a5209dc5690976104c09d997d09fe113c3a8976b2ae9043e02d8037009e098c00d81532e3214140b683990126043c1f09817047a081402987ab10e614543cb96a5169a0b641c08b2f06621e3c48c914106c5043e02780370036016c0a98001018e00b42e785690976475c09b80a71a8a172c0aa844f08be119cb5e810f0dc6157c3ce826b1d4505562e58d452fe64ee43bf41538ad212ec00080c7005a029c750806d082604eccbe8085081213fc22782290c421d448829574814f596c118956722fa01ee3a897f480b7016c027801b005a5dcc7b794f70a8e107444e88612d7a260c4e0897680b7016c01b804f0002031c00d802d02aa5dcc7ab80a7005a0e6403d8f70814f04cc0008f57005a08fcae292bd239a21e4c308f7680f70f8454a858f03ea00c413888d280b7006c0278263006e024c000802d07320554bbc8e991eae596c10382312ace173c8be923d30621d4424a8f770d524ba4965818d1585006e013804f006e5dcc7b9805b1ef6107403d8e9f083a10cc44e89c1005a530422796870dea22646d28da10712114ca3692630452067cb6b857b0bda07d4942973901ba039400d407b805a65d202dc027006e5dcc7b98f871bea15a44a98027009e098c01b8001033a3e1c1cc97731ee63a7c09b80930ad25c646d38df500b608f451e94cc80b75c646d385cf02de4a441d2958c806f016c01b80a702a638d41c4807b02bf5784719415382be098c01b8173012e440c0b9815f04c6025c053805b006e107c33a81531c5238cca1f889b121e0d9c096824d2442096c2698aca82e7057c053803702e604ec209915b0ea223b4910417380b6) (ReplayFast.packedGroup 6 0x3ccbe681db24fa0eb444c896507e202b4ba493e715ba05f4752404587a208442d896632202187c227849e8047008c131863d000a011404a804985361ae402487ab00050116011817104c618f400283d12152161c021800303ce55e2021c00507a2554c85480410d7202ec2f98069224e612201fd12700d100ee1458ff2806f5c54ac2401b8aa6006a011c00500220f44020842923a6098c31e822d012a4c2c96499432f9a0eb4054896303822c3200dc5611d6500461e880410852474c03690a92aa659ac03480ad109e071489940058036008c71680050046013401b803f000a008c0268011006f483c01b4011800a008c0268037000a0f9400d8011008a010c1188023097610e444d9281121e56a403e8076806f014c0028023009a00dc0118e33008a008c047801b00220114021823123cd00de0118e330036004402280430462008c91f8e28800b001401d8081241e00da040c0530009015e05683a8806f00dc002403f804615847144005808a006c00880430462218421a800511364a0403b808102da015c267803e80af020402b8045086a02f4997802300860a2c71a40bd8036004402180450462226c94080231c4e4b9c02b4081803600440218045046210d444d928100ee21840028081099e00fc00d80110086011401194d32b52389a040c04500ae006c00880430462008cb298e28807f20f448782310c5249640868225023644ba01dc023007d00de29e803b006e02f40888080817b12ec205911881030204022408f822e274a040c01b002223d4021407d8222031471f4045804601147074057804638ca029c0230aa638ca01dc0230a8e158472940378046154c2b08e50804700dc00d80110086008c118802b236e203c4e0803b03ea30e4c8182d321ca486c02882e523b635f46bc832d006600d40bf88570f7a21ac1b1403b803600dc05e4023806e008c00d8e92806f006c0088001008600dc01d8231005646dc4079281138201f40fa8c3932060b4c90d805123b636146c0803305ca05fc3de80e28077008c15d8037806e006c0088043007608c4c8182d3083a154c02b8f6e807700ec00d8011008600dc01181ad320a10ca01dc03700fa006c0088043004606b4219889d13823a6474d8629030e536201bc01b0022010c01d8081006e00ec03e808f0216014c106403b8046006c0088263012601f40fa8043007608c48db8c3932060b4c407835507c614f44e0805101ae04740d981b5028e055c088881d0aa63c4a08ec5610aa63c9a01dc03700fa023c0b680230036004413180930076042c03387ab0f2e15ac8d38b63003600440fa84391136243c01182630126010c74c822d0c52478430391b91649042e011801b0022098c04981f500762d1c57d811d0f2e15ac085916129490476011801b0022098c04981f515f600ec87f8b6b021f1c6c751408f8046006c008996f1d1d00de214802300360044131809300fa07d401d80430c7a1ae44b18b4715f600dc25d83af2956185c3108b6b011e08c40158c3905a6573c8e483550f7e14f4c0f8f8a811f008c00d801104c6024c021863d00761ae403e81f515f6097c0478b1c806f006c008802304c6024c021863d00761ae403e81f515f6097c58e808f0086006c0088231006d023e011801b0276004203ec01b0022010c047808100f9023e03e8043003600448db9281113600ec21c85531ee10206118805680fb008c01d8e9c8047006c000810f2bc2006c0228f4900763d3400881f51af635fc04080430c7a0f840aa82052eca22744e0805101ae04cc11f808f00fa5e241588023064e667c5cf81ce8213103c268827a81c7010c00d8011045a07d44018845243609b41fd8272811708fcb82813f037e038c0e8408180360004040826f1e890206021801b0022098c040808b083e30a4116810903ea5ce2084c01b017b00ec7a6408b8116020600d801104c6020400d826f01163d2400d80110076010c31182630c7a1ae4c0b809707c2293cbdb94d9133e02f2045c01b1ea100ee084812300023a540458123023a00ec1e782c92cc5047609181090576048c01d9223079e006c008826301260424021814502a6188c08e8e9882a7048c01d9223028a0f3cb31844f0b62006c0088263012604240218ef312ce252416e8b42828b048c04581091d35048e022808b0036004402182630c7a048c02380bd0036004402194f71136243caf08f532f4e3d22091c0450116178c0b880bd0036004400080431ea20514a7b40bd80363d2a045c123017a00ec00d80110002098c049808b003602f401d81232abe105c45088e3113620f448792230212178c74c855302a63a8205ed5e10246503c05e8155003600440218f49045a18a4bb2889b121e4be47a98139239a57120aac01b0022098c4bf40bd8246503c2f1801b1e9202f47a8414591362284487883d11c60512091c1090002048c74a404589a2011205ec01b00220934021822d083e0004bb284eb2e72614c44d81ef017a243c3779220828b431c91086ef11fe0514b804153883e0004021801b002255e4126922127e65c043ac8145837202f2091c01b0002043e7a284d1003600047a280458036004413180448213043c00d8011008608c401580752502226c038803b0212048c25d840b23f2088c00d8011008608c401580752502226c000824523d2)))) (q (q (ReplayFast.packedGroup 6 0xf4404c92c923124e94064972b065207b406b842b23a616f423686750872047c5a08b47114222745a485770ae2147c3ee87f9114e1c6c2828b4d169617bc24e878f0e62162441c8914809b001402180030042006402a803b27b23a4478f81f11e71010e00280210032088c026800100860a547ab85611b0e015421c889b250248e4a6985a50c6e3c3a02bc143025d013613782ba8087008417f403b8856474c2ea804107a24624109806d081e42a4aa981d90386149c89395e7156900860018015000a63ec010807100ae010c2678da700763cb40008f5d07a20104109842b23123e048e9820912be08cc9d281d10b722ecc0268f891bd2233201dc005266a015c00186750075005e0468379035604d4077815b002e4cfa021c0570006005433a8f73008600ea026c5d50d5a0decc3686950fe601343ec40578042001402b933500c2133c104823303a2161c314822f0c922374450811d087101860028057266a0084104823327b2074479385870c5208bc8fe864880af00840028057076a07c41114057800a0824279815880a718a4022c22f2d661922010c003002a0014b308e9f31960084022404d8ece11d42b84045800a598474e4021809a08cc0028209000659840228021003663ec6a4862900023a541e880412312661c029846d01ae536421c8e9b1136227423a81d1121e229c0ff85870b7212843ce864717661c6c3a88ea30d5a6402029ca430b26293a026c0052cc2011474c4017802e268a010c005011a4ccc0108004808b00149ec80ce80874f64002400380860004002800327b23d7a021c00100864d0c0014043800a000c02280190086088c026901523f209f444d87071dbd0136001804d04fa0012026c003075e01140218005003201540268053247211942d284eb045208c40a199cf2e62355cb9995a109dd014e002801904463afc2b0822f3299013634f8002809302544d9404580863d7402180052cc2000cc6e8e94808700149ec8002807f56d4a1182f4802310e445088e3083e0934b80822d2af2179c4e54003800600440ac403b80020672014c0fd0add004600180110002361c0ee4011800a000c008822300320ed4002402384660182008c00300023d7c00080031eba107c00080110ab6000cac2889b0046103c79a92e501623c3a011c41f000200440018f352caa3a52008c0112cc20012008c00300023d740f88e94800701340148053000a000c99d8044800701340088029004605a42ad803b000a0f440248435012a226caa980432402113c00191250f5615cc01f83f900ae04441af8f1880af2e945f6812d1f7100fe1e89553215201048e983c72cd600fa008c03b0052008c002801100d2015c8468ef11fd6409c20f856100c5015e03480290076008c02b807d1f8e3fec2a9809e80fb00a4011803b00d2015c03e89c3205d01f60028057083e0f4421491d300fa56d4b29822931bd01f620f80050b6208440e882292ca5015e02b8069800a00a4008803b012a07ea02bc029000a004400d842923a616f401d80231e063b2401bc41f006d00ee002933b007600a4029c0231ee500ee01480230076001499d8f86807700ec026d33b000900ee01d80458052008c796403b800a4cec022803b02e200a40118f7b287e520c44c800727990116002805300523a3c01d800500a600a4011805507a2010404c8e9f33261034227927d0b423a6c5d28115132e3a3201dc0050052008c01d804526764232022c03b000a00a4011804526763fea022c0290076020400283d1008210a41e3847523a6015404c8119008a1034c61927d08b659ac03480571329011601480231f0e00ee01d80050052008c99d8f7280770014014802326763cb4014800500fa08a401180530076107cb29403b800a4cec214805500363ae420f800507a2010404c84351136480474f80df3326167c22791251d1900a600283d100825e4c00c4023805205c4011863d007628e421a889b2402243c02480951e7218f40218003000a0f44aa9844f008a4e44815404980920012022c63d000a0f4485480430b0e62f4001403b80763dd401d800500a600a41e88041274a01142c38e991e4e188c7b7822f2aed00ee014804d010200ec0f88081800a014c750404d805202040f8804d0a823ca2026c00532ee08bc0264081800a00a41e880530c4615c40d48e9a80a70f4404490a901ea554a026c00500820f44ca6858724fa0fb41fa91d304ca0f1a022c04107a24bda014c023005201340229028809b0134014800507a2010421491d30022008c31e93a500a602547e492c932860464be683ad015a2b72029c0291e5e01f41149241009b0014008802900463b2c022c23300f900a602680231e720204011804d1e720474ca695850b0e2274453800507a249f41fa804108520f1c23691d30412257c03e952b050e00a40229122809b014c0268081023a561444d88992502243c03b80752ec2134cc724053809a014c040c22900fb00141e88429041207442d895b50391014e00280111d1e107c31180050852474c2de80110036561445088e30cfa19fc19d8505309e226c48797610f1a244c43183d1329a161c1d6844f0eaa20f4900804d224a46ac1e8927d07ea0104104952b2ff600a2026c00507a2010421483c708f6474c02a8011004618f404c8095034e4c2c96499432b0a) (q (ReplayFast.packedGroup 6 0x16425d842902860724ce7939b003e06fc428401b800a031420f8011000a4f8c00d808f00c63a3cb268f26811f001400893e300c63a3c11b878102c9006e00280031e424ad400280031e9a02341eb80212f363d2c00d8f49286e226444092c50062481a00dc0050006006a043c229089e226c2c380868117113ccfc8010810f4a04a5f8111312a004201bc011000a000c00e8015011a00da03ec011000a005401bc6e5041200da03cc02f002210c4105889a80d710a40a0405b8ca60042029c3d3120a0042026c06d02810046026805300b6029c002805304c600640088f2c80b70044002804d00a6098c00c800107123a7c7968f5d00b60f4c1098f87083e18b4af08f73287e53644508f7b11c6021a02dc01100b63a7a030c041085229b4036812728ce028426393e702ba0b5202dc003000a578411f80a332ae02aa029c0111e7e01340528005002225cc74f404d8022000c7a7401180a6016c00880b90099014e008804d00a60014038806100d60abc052809480d70004c198f3480c3004402d804d005e000ca7f88e880b700440268053000a01c4111805b1e3e0254b1d82af1e55016e00880a50099014e0018005107e0072026c011009a00040028263003208c40018d7f1e8a3c8402091f911364a04a6995dd1e1a0b1c7a4404d8022000c799804d1e42158400282090872226c4878052809b00140018f33256a013200dcd7f0331004600180050022006c02d8061003201ac03e808b0762084c1e9817104b6023c314822d00f25c44a9495771136243c91086ef013e083c7ba83890a05027e1168629113620f4150890f24422284471824d06ce23fcc008195094e12c425782b280f3000c79080791e4d023e00180051e963ca4b738f6f07125c440bb9585045a093478a889b2876243c11f812d0ff9022e03580050022018400c804d04460e24b8881d5000210d47ac89411ead01f600880611e7601ac31480031e663ce403cc38929b101aeaf0805a80c300144b9805a80bf00c485f405b8036001403c80430036016cbaf94f70e1a3a6202dc0111d350096094805e8037004400d8389004a023c02d841d00c201aca94889b2bc244c47b8406b8b1e54a444d890f10ee0e6c03590c7133101aea94889b121e163c8638005003201aa030c01b004a023caf080c880b73de4002808f00b6000c2c795e11ede461c44d808b10ee570c363405b800a00647944025803600440d68025285a3a72012ce91003600440d68061004a10bc44d887700fa016c00d88770b1e0e6c040c4571d3101f677b86151dd9018e002803b8412023401bc00303c6001200dc0110036010caf0800504c6006401b8081032202f201bc00504c601f200dc0110006010c79995e1000a000c04495a516a615c44ab941b046a04445858f490036536432185be8037000c7a540118036004405880370076018c04f8005230e226c43b845701875d64051409f803602c400280798032025415782ba80c701e400880b1000a0564020842904260f4c1e485bd00c63dd203cc01b002202c401b800500063ce417f8213013e0a0a01dc01b002202c401b80050032088c2148213172211b403c803b1e5d01e600280190446084c7e181a70186115ca6a889d2202229cc424037810200142a9800300f20134020842907a60f242de8037041d01e60028553000600047ff80410852084c1e983c9201616f4ac288a111c601e205dc23f015502c600d80bb0022032406780b10ab6461c44d92010006001422b9125013e3c5a067c011003602ec0648f392e263dc2064c0c9000a006407b8f2a8193001400c8f26818f0014062c0191e3d02ee008801b017602040218005000602f404fc4c7013d02f6002823f0aa610e444d920100063c34892844f015502ee002807d803201f2058c55b018d006e00d808f92e60012040c0031e91006e02180810022023c74c801b000a0aec2148213172244046e5846d01ae1a12056c4570939023e0088043011e004474c408f800652e422b808e813f04a450c4081800a023400882090101023e2c7839b10f222748d384388103000c002813501021b24950408184c61b8400b4011abc2004203ec0031e410136000802180063d12008c04d0022001402180210576084c74897131d3900860108e8e809b0014c7480050022000c10482bb04260132008d5e1002101a60018f5080c70934c29403b800a093441d98531e5616f41e995b0802300ec010800505760154750803b0022523444d890f03363a4202ac095055d0046010800323963af40088ed2807763fc7508233000a008402a803b008210a4536806107a62e44ad8847508f6174c2e6877f00c60b5c0a1836b064d018e104837330aa17cc9a7984c807700ec030870d291901860028209000601360a1824a8087000c7494021800a000c00e8021008210a453681988077000c1754021800a000c00e92190002355c0cc400380060134002804107a200ec0388021003202549d2822b00c5000e00180210086005479f404d8002000c02181928077000402180050042006402a8003002a19d474f803b0339010e002804300820f4400180210032015401d8095274a0134030823100c7001402083d12592251c58381c7038202a41d64061800a008400c800300aa010c01d8e8f012a4f6474c855b1a86351c1098e9d0082) (ReplayFast.packedGroup 6 0xfc0018005009212b402080112f1a202ca694041806e033c026801380a60772006c003000a006400d800d08460e2c25693788013000c0028037019e01340048095007e004c024806f003601041e8806503c20fb43ea95b480df028408c855701c2516c408882f030204a40a3836e802712b4009801b07a201940fd83ed0022650c118864d0759004e2ab80e128b6203c40889c121b64a14892803b089e02c2004c037019e013400180050086006400d809300120036024932f002600f2004c16d00aa008408b800900760f3c09a8ad0801300acbee881121b6203c4e0880b216a045c0fa9285139e474407280dd0afe0024006803523760cd439b881710b2209c0a88a8f00de18ac4f340d3ac7e00fa067c457000659ec0024069896601a2064c38911124b72063c5572495004e115802b084a129c9bc935900264cda062c40f0a4209ea05fc22f244a269205ec2630dc204d41bc80e903fa06bc0ad96d481731c0405f408f885a1aa43cb88f3011e457a058c3cf2cc502be314822f239102b6314822f31e102ae3ab921e810f028409499dd028e61a404340a7824e028418480af03d65bf204fc6a915b9026655e8b3309162cc2047da0522dd0236ce7877e8117131c07f4087a28a01da040da0505ad01f61c488ac80f303842ab83a280df22d497d401d811a1b9400e406b82520d7a034c38b024100a68768068803b60ac00e4017826a0de404680170052034a034c725016d0196152965c80c700dc030d5e100050006000862e80bf0004300405d8002109a02dc00111190166000888a80ab00046c640538002363a026c0011e8d01260008f10808700047b5403f80023c9201ec0011ec900ee0008f66806f00047b1402f8002362a010c0011b11007e0008f5480370004718401180023da2003c0011ed900160008f3680073a5c000c0070006006c00880151ea200bc0008f75000a008400c858130a1001e00d80428003007c01b801100360014000863d033a001c13180710032015201bc01b0022005401f8ea0803f007c008801b002a00dc0108f40806f006c0088015000a3a849f18f40803f00f400dc01b003e05b40388007000a00dc04a82af003600040b68071000e004400a8f3502f201241ae86af1ec1007e00f801b0042006c20f8791018d00de00f801b00433564003401f800e004401b98790006006c0008f4500e2001c02a80048037006c010803b009a007c029404d800e004400293e31d363a6404081a312cd00ee010803b0036013402980050ac2107c00384311136228490088e300b2016c02083d308525cbc1e4405b8002158400885f700b901662b084311136480400080110c7a01640028f3913323cd489280611e15014e010803b0ac205b40038005012a000402d83d31d290136010803b0ac2006c20f8007002200149f182151d320004a1f8e95113a10a4ceb88a71722035c23680ac8077001c0088005007600647478243250d00ee008800527c63a3c046807c804300fc010804d007600040b68007000a02542b080531d290136010816d00221044003863d00b2001425d803b0002017c031804107a60264214804d0022005412d80951b05018e0008011328e3a5202fc4bb0022104431e80591d2235dc26a806b1e6900ee00380112d020012010c0050042001c0088003000a4f8c0328011000a4f8c6a481991d1d001e02f80070022005431e80031ea200bc0318f750076160403740638006001c00880151ea218f401d806f00be00bc2b091f9176248f404396bc8077000c002803b0039017e00380438022005412b403d80220054034401f97420042003c01f007a00bcae98006807b00445d08011002a001c131801f008600f420f8561086a226c43b825b1142238c0028019012a3a74040824d2e020e6c58b8b1d0b7a161c07d857680bb3d5cc898f0e80870044ca38011002a001c131803d04b6001400c80950ac2093458b8b1d00ce09043c081430fd20c9a01ec41f000e098c00f803d000a006411180110c7a016408e8e8f1e4e4e3c22b8111029652f403083f6807b001400382630043006400899471d1d007e00d872d000d006e0088ba10085001e20f801b003e1584003802f2a1a161c84c95430222022a003c01b000e00842b0801f083e004401e938f13323ce408894bd095a66a2010c01f0036107c01f8021007900feca38010807b001c748402180221584c3382030861007e0018f33000f006c20f8011003e15840039585113621dc010802f0572495412e95428043004400293e304123a6422b839b0b0e1152003c003000a00449f1801f0036107c31e80591afe3a4c7a494372906226c00380e702063c3200fc01b0042107c2b08079000a00449f1823704120e2400a801f000200fc74a401f883e001400893e3000652e42b0816d0c5a510c2529585113a229c44c8881046e082401e80412562035c075805d003e072202ec00500224f8c74d96d91d1a04accec401f88520014020801127c6352400194b9082218f402c8015003e448c20483cd135611b496a810f094100f6002801127c6000c74a83d700be4b12010c0050022006c00a80010042082411b803d007f050c0e48291306e017401f403d8022000c0028237041205b400a80631e96050cc3d891b13ba00f42ba81630a15018e0088237000a08240018d7f0c7a))) (q (ReplayFast.packedGroup 6 0x3c012803700a2000c0708023101e27049429251037a0012011c02b006201ca00bc043004a0144001800900c600dc0078009007e178c00d80e1268601341f09999157e0004adb400f804a010c01b80510076000c0078017002203c49b9804c802f003c021802500a2000c01b863d00760294142804c801f006c021802500a2000c004803f006e0014007804d002e00448db82311026203c42089c1278e5a3a00bc04d000a002401f999902f6001a007c043004a014401d8037001e4dcc008400f800a000c00d91b7046209fc409400d81b2012a004c019003600bc010805300aa016c267850500c2000c0158009000a024c11580751026202c46e8841216a0034008862925f2001c2b5932f0092045c256837d0082010c3cb81350362008c0da8acf15c6051c0ad800f236a0cac3c7810103a6245404e93e11599003602d84cf002d002602f800d00c2000c02d81170032006c0158053099e002400a8011254a204486d851d000e60741bc856b0d5a28ec3b98bb301790036c6580610006016c267804d107e004400a800c80c356940028061000e13445d080110c52016c11692f911b221e400c801b25ba0132030c00500a2010c5d080110032006c2cc83f107e6103c047804d220e00ea02dc03700c2016c01b800500ee0294032405b80ee00dc02d80110462540c04d844f22fa013203bc03703be016e01b806100b65a7c008405fa65e012202dc05b003201c402f883f00cb483c026405f8c7a19d435d809304b6017c58e405b80b6004411786290032006c015920f009a45f403d91c880c70064048405b802a010a02bc01909090146038805100c500e600c801a804b133c004402380e6248c9bb401980460064002803f004a000c04a8057006e00242ab81190cea00540088231326a57740038811105e436c0328049224a5bdc227875500da14143cb807700722b8c3c4891511f2016c1ac82790fc62b7202dc18501ae02da01cc0230032009404a803f00ae00dc2ab80030232002433a8005002a004411899352bba204486d806500925bdc3aa806d0a0a001c3cb8077173a0134892844f105e00e40c280d7092e4c2c02d83150166033404c405b960a1f9c587403980ae00dc0118005004a000c00c803f001200540089935000e0254032806d0f2e14142ab82312bba204486d80492dee1d54892845108b212b45ce804d1026210446e88150cea015401080392c3e2ca43c486291226279c3ef803b0b12192201cc359109621343ff838f0c4a224402d81bb27e25ca404e814908e6036c01c80c080ef2b5c5858b63062a1e245928b3500df244c426961e80db012401f80370aae00f42b88163029a2baa032c03f006e155c00480150006046404a80650ae20862032c003000a004411881190aae021a02bc0230032009404a8003007e01940248113028624840028053005e08ac5648057009a5424120880f002221e40a7803b04224954394844f0b0e54da02bc14308ca48e42d28057011a2d5a032c023004a000c0028053005e130409895a9278202849f3804d05fa4f4c1159509254e204c0f08841036e52b4a638043002a0042012c025008b578401b4025899e002400a8025027e028c05d88fd32ad00968f7804d08ae030c0118019007e133c0048015002247bc0268213003e115c002822d0c52155c029802f10fa21d443d884128a6436c01e912501160122011c02500220ffc02689730006008cafc9522804b01140128813004625cc03b8002808b25cc1178002804b2374314820912e60114001402392e6000c0118053005e044c08c8049006e1304119802480a3133c020c675001100c608995a90091008e1048023007d0076a2d8811105e031a00bc0150011004e3c3978516de0d548ae8673153d002600480130a42004c0048037009a115c11c813f2e6a020c0428089007e0fb400d855725ba00b4070884310f621fc23690db10124494949968f00a2012400f803103da0f340f083c703ca0d94c144013801a002402981d7006e000c00b803f023200240218049003a004c00882093052161c11782b68027004c006401d806e12b4001803f0232155c00d802b28b601e498d880b101e0d543a890b5138213d493a4017802e0034004805303ad005e0068037000600240218049095a007415393350076007c00b8011142250f200bc04300120034001801d005e014c00b401d806e012408b801b00260044311802b303a1d448e1400d8006013400480a5001a00dc026800301a600dc0048043003a4cbc01e8425094e013400d862d0191003600180370092045c91d804c801300241378009005e014c021800d00820124b9f999b047e025c1f88024808300dc0218009001a00fc02684ad022a010400f84230c5a01f2020c037009a010c004800d007e155c22b9125116221e408a84ad24a6006c5d080110c46185403e803b0146106405d8b910b5e5bb2006c04d006e0064099801b25ba21d40208049271e003400886c1003d010699799a500790036026803725ba21fc404887b21b621d40998457071201b40178053095a4e3c00886230156216c5478007333608fc20c803d07e2568c3cd87732f12599c0548b868013001401b80430006002400f80cf009a003401f85570232010400980110462188caee880b010e514c01e4041808600dc004801f001a) (q (ReplayFast.packedGroup 6 0x3c216800d006e12ec29b853101a2050c009804d00720054008802d002e000c004800b000a55ac407887921c200ec031803f00920584089834315c62b5c56787b7013e001a009c00100120074000800900c6004a00dc01b0002002400e806280370064000800f0f2e001c00680372206000c009804d00720064000800f002a00440058005001200fc015956b102220bc118800d006e0384ab4917d0226113c930804880270064000800f002a004400680372206000c01c8009007e008c91c88130b0e2374082400b80320004147800e8003004c2278001003600e4005804300a2000c015803d084a003401b8465026e01341c4839d10ea007c9c384a52691007e00680370026119402680010016010c0288003007a00640038787020e007c01080f10d621c6c39283e119d5008600f8001001a00dc0098465000e041c01e85490016010c3c3804d005e014c4d5844f0822014400180190126019c8be8b4d16c608a430484ed0ce1007e006803700261194026844f0016010c0288003007200ac1ce88750712000401e8197278235340244013801a00dc00084110036002c0218051000600f400c8013268604dc02699a301e2001c2f1871b0f0e00a41f08a53004233aa009c013000a002c02180510456000a009c0010036002c02180510006003401b803923c6204c4718981007a00140058043084a09640034001803600e4005804300a2000c015803d001a00dc00c80110c4600040268389107e0014049956b046247244058751279e0124092801f09fa15b4009401f8016010c02880030022000402680390056006c41f800527ae55aa009c0070d76004a000c00d006e006c4ce80010036003488d80368003003401b84650016010c01c803d0022188c0248069003e001c3c3800d006e006c09e840b2472488c874803b0d6e000441b8aa1004309a48ae8b568037003401b801b1236012200dc0f90016010c0288063007e000c01e800d006e01240b1814d01a9002e0058003002f0034022400b80160054008800d006e00e400c8071002e001404991b70462203c43c801b0076019c87081f5161a03b4026401b801a00dc00c8017050a01342e58015002200e400291b7101608c401e80530c52050c0fc80492fbe007c02796430169005e01c802b002a0044314822f2552204c46e800d006e60cc324869f0099002e00a8011001a00dc01780530072005c01d801b0006002c2b68025000a46dc407887921c20082012c00d006e002c2b680150022006c001802f00a660cc010d10f0099002e00d8003002e00fc0128039001a00dc00a801100760014c19804d0046203c4e08813108219d401080550c5208bc015927524a2002c01a803303ee531c110833304a1009600d803f0006005c01d8015002200e4ae091b68037005c01d80150022003401b802f00a600e400d8005220e013412a801d8036003402b803680370034c7f8036802f00540068037008e005cc7f8002802f0054023803d001a00dc00a8011002e00fc41f899d0099005e01c802b0bc6003401b80f110020134911801e801b009400b800d0c760fcc01880030072006c01f945b101e21e4017805325ba4ef402681cb003d005e00e80310036018c267812900d9003601880030072006c01f945b102220bc08c9295004a005c00387970a0a005400886290082007401880030072006c01f945b1022436c40789c11026237408c8063005619d40108055009608cc002835706b2016c00f8027007607d4324800d015e439430385892e521d5412488c110b20e342548059017d009e2e7802680b700c4001803900364ef401f404b80962c4c58183310e7657ec489884d10c646ac2568b0105b61382025c30f06262c4c5808b1100de5812020c0310006009400a822f0021007600d8031000600fc08c8063099e007401e8545053d00760188003003600fc08c80631246005c0038025002a004433a80390a0a1e5c57193bd003a051cac4891700ba02fc25284ad06fe012200dc1350062000c00d80390056009400a8011000a02bc3a88629002e001c8db8813108208c41be8041001643341124041804a00540088031000600e400d8005236e203c4e08009002e001c02395610075006e018800300360134004803d094e014c020881121b6075cc0e80490ea214fcb7a4041804a00540088031000608bc8f18038806300c409c93010062002400b8007004a0054023803b000a004401c910709a20132018c017000e00640128015002200bc02980390082013409f804b07e20fcc1f68031277e51949f3805b000a025c883807f031e00ec05383110f2e057435492670101016e0128015002200c402583f10c524efc17e83f30082013400b8007007208e4b9a806b2342091c13b92dd10fa2104c3e822680630104026803f006200e2025c13f00324ff4ae440418032031200dc28f0049005e0128015002201040028017003600fc004803d0eae18a491088d511b6514c86d801f27221464227811100120064084804f0169010600b801b2b4a00fa00dc039003205b400b80c5009a04fc3d58025002a133c0178053333608fcb9f83f1012e006c018d78b0091006ec48970327ce032cb6a81d10172443200bc025002a004401c8003005602b2007c00f0086014400180170022006c9c9804c8037002401f801b0086) (ReplayFast.packedGroup 2 0x390026013401680190002003c00a8011001200fc0068037002e000c00580052ad62044417801d0092006c08985672a8a001a00ec013009a00e400c8001001e0054008802d002e000c00580052ad6203c43c90e10076003401b80530305006e00d80190002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40211 : (runProg 6 (evenMask 217) (s40211,get4 s40211 0) p40211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h82 h85 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u90 := (R u94 (R u82 (R u74 Z1350 74) 82) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R Z7644 u104 104),(R u1 Z3 1)⟩,⟨(R u82 Z1018 82),(R Z4446 u90 90),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1899 101),(R Z5244 u90 90),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2681,Z6668,Z2681,Z2681⟩⟩,⟨⟨(R Z295 u66 66),Z3642,(R Z7816 u104 104),(R Z295 u66 66)⟩,⟨Z1240,Z4662,Z1240,Z1240⟩,⟨(R Z2220 u108 108),(R Z5589 u90 90),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2830 u56 56),Z6875,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3866,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1476 94),(R (R Z4800 u8 8) u90 90),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2380,(R Z5832 u56 56),Z2380,Z2380⟩,⟨(R u121 Z2977 121),Z7033,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4088,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1651,(R Z4924 u90 90),Z1651,Z1651⟩,⟨(R u121 Z2519 121),(R (R Z6133 u7 7) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u94 Z3204 94),(R (R Z7167 u7 7) u71 71),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R Z7665 u104 104),(R u65 Z30 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4526,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z5358,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2700,Z6728,Z2700,Z2700⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3694,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4710 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5684,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z2858,(R (R Z6899 u7 7) u71 71),Z2858,Z2858⟩⟩,⟨⟨Z699,(R Z3978 u8 8),Z699,Z699⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z4824 u8 8),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2415,Z5953,Z2415,Z2415⟩,⟨Z3093,(R (R Z7072 u7 7) u71 71),Z3093,Z3093⟩⟩,⟨⟨Z819,Z4184,Z819,Z819⟩,⟨(R Z1737 u38 38),Z5005,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2573,(R (R Z6157 u7 7) u71 71),Z2573,Z2573⟩,⟨Z3258,Z7359,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3524,(R Z7747 u104 104),(R u65 Z118 65)⟩,⟨(R u94 (R u82 Z1139 82) 94),(R Z4562 u36 36),(R u94 (R u82 Z1139 82) 94),(R u94 (R u82 Z1139 82) 94)⟩,⟨(R u121 Z2093 121),Z5461,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2760,Z6767,Z2760,Z2760⟩⟩,⟨⟨Z534,Z3767,Z534,Z534⟩,⟨(R u91 Z1381 91),(R Z4744 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),Z5736,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2916 57),(R Z6974 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4004 u8 8),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1584 91),(R (R Z4861 u8 8) u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2437,Z6028,Z2437,Z2437⟩,⟨(R u121 Z3136 121),(R (R Z7116 u7 7) u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u82 Z910 82),Z4250,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1801,(R Z5051 u56 56),Z1801,Z1801⟩,⟨Z2600,Z6478,Z2600,Z2600⟩,⟨(R Z3285 u56 56),(R Z7426 u104 104),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨Z187,Z3589,Z7784,Z187⟩,⟨(R (R Z1200 u71 71) u85 85),Z4596,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u74 Z2152 74),(R Z5509 u90 90),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2795,(R Z6840 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u44 Z583 44),Z3823,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1398 27),(R Z4766 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),(R (R Z5775 u36 36) u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2944 121),Z7008,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z771 u71 71),(R Z4032 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1628 u30 30),(R Z4887 u8 8),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u44 Z2453 44),Z6084,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3183 u30 30),(R (R Z7144 u7 7) u71 71),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u91 Z971 91),(R Z4354 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5153 u36 36) u56 56),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2646,Z6580,Z2646,Z2646⟩,⟨Z3306,(R Z7463 u104 104),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7649,(R u1 Z9 1)⟩,⟨(R u82 Z1027 82),(R Z4464 u90 90),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1904 101),Z5255,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2685,Z6690,Z2685,Z2685⟩⟩,⟨⟨Z391,Z3661,Z7836,Z391⟩,⟨Z1244,Z4668,Z1244,Z1244⟩,⟨(R u44 Z2226 44),(R Z5596 u90 90),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2837,Z6882,Z2837,Z2837⟩⟩,⟨⟨Z666,Z3875,Z666,Z666⟩,⟨(R u94 Z1528 94),(R Z4805 u8 8),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2388,(R Z5847 u56 56),Z2388,Z2388⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7053 u7 7) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z807,(R Z4107 u56 56),Z807,Z807⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4945,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2542,(R (R (R Z6137 u7 7) u71 71) u104 104),Z2542,Z2542⟩,⟨Z3232,(R (R Z7171 u7 7) u71 71),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3465,Z7676,(R (R u65 Z34 65) u66 66)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R u101 Z1995 101),Z5398,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6733 u7 7) u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u74 Z489 74),Z3729,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R (R Z1328 u10 10) u18 18) u30 30),(R Z4716 u56 56),(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,⟨(R u37 Z2281 37),Z5691,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2890,Z6926,Z2890,Z2890⟩⟩,⟨⟨(R u94 (R u74 Z703 74) 94),(R Z3984 u8 8),(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨Z1553,(R (R Z4837 u8 8) u90 90),Z1553,Z1553⟩,⟨Z2424,(R (R Z5958 u7 7) u71 71),Z2424,Z2424⟩,⟨(R Z3101 u108 108),(R (R Z7077 u7 7) u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z823,Z4206,Z823,Z823⟩,⟨(R Z1760 u66 66),(R Z5018 u36 36),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2579,(R (R Z6162 u7 7) u71 71),Z2579,Z2579⟩,⟨Z3263,Z7367,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3550,Z7758,Z141⟩,⟨(R u21 Z1149 21),(R Z4568 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u121 Z2106 121),(R (R Z5469 u36 36) u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6774,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3784,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),(R Z4753 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R Z5749 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2930 121),Z6979,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z725,(R (R Z4011 u8 8) u36 36),Z725,Z725⟩,⟨(R u91 Z1591 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u44 Z2441 44),(R (R Z6032 u7 7) u71 71),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u121 Z3143 121),(R (R Z7131 u7 7) u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R u82 (R Z930 u66 66) 82) u90 90),Z4286,(R (R u82 (R Z930 u66 66) 82) u90 90),(R (R u82 (R Z930 u66 66) 82) u90 90)⟩,⟨Z1814,Z5088,Z1814,Z1814⟩,⟨Z2618,Z6536,Z2618,Z2618⟩,⟨Z3294,Z7432,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3613,Z7789,(R Z191 u66 66)⟩,⟨Z1206,Z4624,Z1206,Z1206⟩,⟨(R u74 Z2163 74),Z5526,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2800,(R Z6848 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z592 74),Z3835,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1402 27),(R Z4776 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,(R (R Z5784 u36 36) u56 56),Z2361,Z2361⟩,⟨(R u57 Z2948 57),(R Z7014 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z775 u71 71),(R Z4038 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1632 u30 30),(R (R Z4894 u8 8) u56 56),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2465,(R (R Z6106 u7 7) u71 71),Z2465,Z2465⟩,⟨Z3192,(R (R (R Z7149 u7 7) u71 71) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z982 91),(R Z4384 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z5171,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2656,Z6598,Z2656,Z2656⟩,⟨Z3310,Z7475,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,Z7655,(R u1 Z16 1)⟩,⟨(R u82 Z1031 82),Z4486,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1939 101),(R Z5294 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2690,Z6715,Z2690,Z2690⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3670,Z7846,(R (R Z401 u71 71) u104 104)⟩,⟨Z1248,(R Z4680 u56 56),Z1248,Z1248⟩,⟨(R u44 Z2233 44),(R (R Z5628 u56 56) u90 90),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2842,(R (R Z6889 u7 7) u71 71),Z2842,Z2842⟩⟩,⟨⟨Z671,Z3881,Z671,Z671⟩,⟨(R u94 Z1535 94),(R Z4811 u8 8),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2401,Z5851,Z2401,Z2401⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7060 u7 7) u71 71) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z811,Z4120,Z811,Z811⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4983 u90 90),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2558,(R (R Z6145 u7 7) u71 71),Z2558,Z2558⟩,⟨Z3237,Z7333,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,Z3475,Z7735,Z88⟩,⟨Z1111,Z4542,Z1111,Z1111⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5402,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z6740 u7 7) u71 71) u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3745,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1363 27),Z4726,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2290 37),(R Z5710 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2898,(R Z6938 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R u94 Z707 94),(R Z3992 u8 8),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1560 27),(R Z4850 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2429,Z5994,Z2429,Z2429⟩,⟨(R u57 Z3106 57),(R (R Z7081 u7 7) u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z827,(R Z4216 u36 36),Z827,Z827⟩,⟨Z1765,Z5026,Z1765,Z1765⟩,⟨(R u82 Z2583 82),(R (R Z6168 u7 7) u71 71),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3268,Z7383,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3568,Z7768,(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1173 u7 7),(R (R Z4576 u36 36) u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2118 44),Z5491,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2783,Z6787,Z2783,Z2783⟩⟩,⟨⟨(R u91 Z557 91),Z3792,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),(R (R Z4758 u8 8) u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2335,(R Z5761 u36 36),Z2335,Z2335⟩,⟨(R u121 Z2934 121),Z6996,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4018 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1598 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2445,Z6062,Z2445,Z2445⟩,⟨Z3158,(R (R Z7135 u7 7) u71 71),Z3158,Z3158⟩⟩,⟨⟨(R (R u82 (R Z935 u66 66) 82) u90 90),(R Z4300 u56 56),(R (R u82 (R Z935 u66 66) 82) u90 90),(R (R u82 (R Z935 u66 66) 82) u90 90)⟩,⟨Z1848,(R Z5119 u90 90),Z1848,Z1848⟩,⟨Z2627,Z6548,Z2627,Z2627⟩,⟨Z3298,Z7449,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z247,Z3619,Z7796,Z247⟩,⟨(R (R Z1226 u8 8) u56 56),Z4648,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2175 44),(R Z5548 u36 36),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2804,Z6853,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z603 74),Z3841,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1426 91),(R Z4785 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2369,Z5793,Z2369,Z2369⟩,⟨(R u57 Z2952 57),Z7024,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z780,(R Z4046 u8 8),Z780,Z780⟩,⟨Z1642,(R Z4901 u8 8),Z1642,Z1642⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6112 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3196,(R (R Z7159 u7 7) u71 71),Z3196,Z3196⟩⟩,⟨⟨Z999,(R Z4406 u56 56),Z999,Z999⟩,⟨(R u101 Z1891 101),Z5184,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6614 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3314,Z7480,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R Z7661 u104 104),(R u65 Z26 65)⟩,⟨Z1040,Z4512,Z1040,Z1040⟩,⟨Z1958,(R Z5308 u56 56),Z1958,Z1958⟩,⟨Z2695,(R Z6723 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R Z405 u104 104),Z3689,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1252,Z4690,Z1252,Z1252⟩,⟨(R u44 Z2242 44),(R Z5665 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z2854,(R (R Z6895 u7 7) u71 71),Z2854,Z2854⟩⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,⟨(R u94 Z1542 94),(R Z4820 u8 8),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2409,(R Z5863 u56 56),Z2409,Z2409⟩,⟨(R u44 Z3066 44),(R (R Z7065 u7 7) u71 71),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z815,Z4164,Z815,Z815⟩,⟨Z1712,Z4995,Z1712,Z1712⟩,⟨(R Z2567 u18 18),(R (R Z6150 u7 7) u71 71),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3246,Z7339,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3515,Z7740,(R u1 Z103 1)⟩,⟨(R u94 Z1135 94),Z4550,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5415,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u101 Z2738 101),(R (R Z6745 u7 7) u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z512,Z3752,Z512,Z512⟩,⟨(R u27 Z1377 27),(R Z4733 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2299,(R Z5716 u36 36),Z2299,Z2299⟩,⟨(R Z2908 u104 104),Z6943,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z3998 u8 8) u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1570 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2433,Z6005,Z2433,Z2433⟩,⟨(R u57 Z3117 57),(R (R Z7112 u7 7) u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4240 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1796,Z5036,Z1796,Z1796⟩,⟨(R u82 Z2587 82),(R Z6318 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3276,Z7389,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z177,Z3574,(R Z7774 u104 104),Z177⟩,⟨(R Z1196 u85 85),(R Z4584 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2129 44),(R Z5505 u56 56),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2791,Z6819,Z2791,Z2791⟩⟩,⟨⟨Z570,Z3813,Z570,Z570⟩,⟨Z1394,(R Z4762 u8 8),Z1394,Z1394⟩,⟨Z2348,(R (R Z5770 u36 36) u56 56),Z2348,Z2348⟩,⟨(R u121 Z2940 121),Z7003,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z757,(R Z4024 u8 8),Z757,Z757⟩,⟨Z1623,(R Z4883 u8 8),Z1623,Z1623⟩,⟨Z2449,(R Z6070 u104 104),Z2449,Z2449⟩,⟨Z3175,(R (R Z7140 u7 7) u71 71),Z3175,Z3175⟩⟩,⟨⟨(R u27 Z954 27),(R Z4332 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5140,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2641,Z6566,Z2641,Z2641⟩,⟨Z3302,(R Z7453 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3635,(R Z7806 u104 104),(R (R Z272 u5 5) u38 38)⟩,⟨Z1234,Z4656,Z1234,Z1234⟩,⟨Z2211,Z5569,Z2211,Z2211⟩,⟨Z2821,Z6869,Z2821,Z2821⟩⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,⟨(R u91 Z1430 91),(R Z4794 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2376,Z5820,Z2376,Z2376⟩,⟨(R u57 Z2956 57),Z7028,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z787,Z4076,Z787,Z787⟩,⟨(R u94 Z1646 94),Z4910,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u57 Z2490 57),(R (R Z6129 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u94 Z3200 94),(R (R Z7163 u7 7) u71 71),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R Z1010 u18 18),Z4416,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1895 101),Z5201,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2677,(R Z6626 u104 104),Z2677,Z2677⟩,⟨Z3326,Z7484,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,Z7646,(R u1 Z5 1)⟩,⟨(R u82 Z1019 82),(R Z4448 u90 90),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1901 101),Z5249,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2682,Z6670,Z2682,Z2682⟩⟩,⟨⟨(R Z296 u66 66),Z3644,(R Z7817 u104 104),(R Z296 u66 66)⟩,⟨Z1241,Z4663,Z1241,Z1241⟩,⟨(R Z2221 u108 108),(R Z5591 u90 90),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2831 u56 56),Z6876,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z643 u5 5),Z3868,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u94 Z1477 94),(R Z4801 u8 8),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2381,Z5840,Z2381,Z2381⟩,⟨(R u121 Z2978 121),Z7034,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4092,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1652,Z4925,Z1652,Z1652⟩,⟨(R u121 Z2529 121),(R (R Z6134 u7 7) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3205,(R (R Z7168 u7 7) u71 71),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z7673,(R u65 Z31 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4528,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1970 37),(R Z5375 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2703 37),Z6729,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3696,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4711 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5688,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z2886,(R (R Z6900 u7 7) u71 71),Z2886,Z2886⟩⟩,⟨⟨(R u94 Z700 94),(R Z3979 u8 8),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1550 94),(R (R (R Z4828 u8 8) u36 36) u90 90),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2416,Z5954,Z2416,Z2416⟩,⟨Z3096,(R (R Z7073 u7 7) u71 71),Z3096,Z3096⟩⟩,⟨⟨Z820,Z4188,Z820,Z820⟩,⟨Z1749,(R Z5013 u36 36),Z1749,Z1749⟩,⟨(R u82 Z2574 82),(R (R Z6158 u7 7) u71 71),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3259,Z7360,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3539,Z7754,(R u65 Z129 65)⟩,⟨(R u82 Z1140 82),(R Z4563 u36 36),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u121 Z2096 121),Z5462,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2762,Z6770,Z2762,Z2762⟩⟩,⟨⟨(R u91 Z541 91),Z3775,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),(R (R Z4747 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2313 101),Z5737,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2923 57),Z6976,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R Z4006 u8 8),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u91 Z1585 91),(R (R Z4862 u8 8) u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2438,(R (R Z6029 u7 7) u71 71),Z2438,Z2438⟩,⟨(R u121 Z3137 121),(R (R Z7117 u7 7) u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u82 Z913 82),Z4252,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1811,(R Z5052 u56 56),Z1811,Z1811⟩,⟨Z2613,Z6482,Z2613,Z2613⟩,⟨Z3291,Z7428,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3591,Z7786,(R Z188 u66 66)⟩,⟨Z1201,(R Z4606 u56 56),Z1201,Z1201⟩,⟨Z2160,(R (R Z5511 u36 36) u90 90),Z2160,Z2160⟩,⟨Z2796,Z6842,Z2796,Z2796⟩⟩,⟨⟨(R u44 Z584 44),Z3824,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u27 Z1399 27),(R Z4767 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),(R (R Z5779 u36 36) u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2945 121),(R Z7010 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4034 u8 8) u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1629 u30 30),(R Z4888 u8 8),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u44 Z2454 44),Z6090,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3184 u30 30),(R (R (R Z7146 u7 7) u71 71) u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u91 Z973 91),(R Z4355 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),(R Z5156 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2647,Z6584,Z2647,Z2647⟩,⟨Z3307,(R Z7464 u104 104),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,Z7650,(R u1 Z10 1)⟩,⟨(R u82 Z1028 82),Z4472,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1936 101),(R (R Z5273 u36 36) u56 56),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2686,Z6698,Z2686,Z2686⟩⟩,⟨⟨Z393,Z3663,Z7837,Z393⟩,⟨Z1245,Z4670,Z1245,Z1245⟩,⟨(R u44 Z2227 44),(R (R (R Z5613 u36 36) u56 56) u90 90),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2839,Z6883,Z2839,Z2839⟩⟩,⟨⟨Z668,Z3876,Z668,Z668⟩,⟨(R u94 Z1529 94),(R Z4806 u8 8),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2389,(R Z5848 u56 56),Z2389,Z2389⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7056 u7 7) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z808,(R Z4108 u56 56),Z808,Z808⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4962 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2547,(R (R (R Z6138 u7 7) u71 71) u104 104),Z2547,Z2547⟩,⟨Z3233,(R (R Z7172 u7 7) u71 71),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3469,Z7680,(R u1 Z36 1)⟩,⟨(R u21 Z1098 21),(R Z4538 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1996 101),(R Z5399 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u37 Z2712 37),(R (R Z6736 u7 7) u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u74 Z492 74),Z3739,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R Z1329 u18 18) u30 30),(R Z4720 u56 56),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u37 Z2284 37),Z5699,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2892,Z6928,Z2892,Z2892⟩⟩,⟨⟨(R u74 Z704 74),(R Z3986 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1554 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2425,(R (R Z5960 u7 7) u71 71),Z2425,Z2425⟩,⟨(R Z3102 u108 108),(R (R Z7078 u7 7) u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z824,Z4208,Z824,Z824⟩,⟨(R Z1761 u66 66),(R Z5020 u36 36),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u82 Z2580 82),(R (R Z6164 u7 7) u71 71),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3264,(R Z7372 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3563,Z7760,(R Z162 u8 8)⟩,⟨(R u21 Z1150 21),(R Z4572 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2109 121),(R Z5477 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6781,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3786,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z4754 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R Z5754 u36 36),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2931 121),Z6980,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z727,(R (R Z4012 u8 8) u36 36),Z727,Z727⟩,⟨(R u91 Z1592 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u44 Z2442 44),Z6038,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u121 Z3144 121),(R (R Z7132 u7 7) u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4288,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1815,(R Z5098 u56 56),Z1815,Z1815⟩,⟨Z2621,(R Z6538 u104 104),Z2621,Z2621⟩,⟨Z3295,(R Z7445 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3614,Z7790,(R Z193 u66 66)⟩,⟨Z1212,(R Z4634 u56 56),Z1212,Z1212⟩,⟨(R Z2164 u108 108),Z5527,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2801,Z6850,Z2801,Z2801⟩⟩,⟨⟨(R u74 Z593 74),Z3837,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1403 27),(R Z4777 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2366,(R Z5787 u36 36),Z2366,Z2366⟩,⟨(R u57 Z2949 57),(R Z7015 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4040 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u94 Z1634 94),(R (R Z4898 u8 8) u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2471,(R (R Z6109 u7 7) u71 71),Z2471,Z2471⟩,⟨(R u94 Z3193 94),(R (R (R Z7150 u7 7) u71 71) u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z985,Z4396,Z985,Z985⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5173,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2662,Z6600,Z2662,Z2662⟩,⟨Z3311,Z7476,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,Z7656,(R u1 Z17 1)⟩,⟨Z1032,Z4488,Z1032,Z1032⟩,⟨(R u101 Z1940 101),Z5300,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2691,Z6716,Z2691,Z2691⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3680,Z7848,(R (R Z402 u71 71) u104 104)⟩,⟨Z1249,Z4682,Z1249,Z1249⟩,⟨(R u44 Z2235 44),(R (R Z5634 u56 56) u90 90),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2849,(R (R Z6891 u7 7) u71 71),Z2849,Z2849⟩⟩,⟨⟨Z673,Z3882,Z673,Z673⟩,⟨(R u94 Z1536 94),(R Z4812 u8 8),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2403,Z5852,Z2403,Z2403⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7062 u7 7) u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z812,Z4148,Z812,Z812⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4988 u90 90),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2563 u18 18),(R (R Z6146 u7 7) u71 71),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3239,Z7334,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3508,Z7736,(R u1 Z90 1)⟩,⟨(R u94 (R u82 Z1132 82) 94),Z4544,(R u94 (R u82 Z1132 82) 94),(R u94 (R u82 Z1132 82) 94)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5404 u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u101 Z2729 101),(R (R Z6742 u7 7) u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),Z3746,(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,⟨(R u27 Z1365 27),Z4728,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2291 37),(R (R Z5713 u36 36) u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2900,Z6940,Z2900,Z2900⟩⟩,⟨⟨(R u74 Z708 74),(R Z3994 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1564 27),(R Z4851 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2430,Z5996,Z2430,Z2430⟩,⟨(R u57 Z3110 57),(R (R Z7108 u7 7) u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z828,Z4226,Z828,Z828⟩,⟨(R Z1786 u36 36),Z5029,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2584,(R Z6262 u104 104),Z2584,Z2584⟩,⟨Z3270,Z7384,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3569,(R Z7770 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1181,(R Z4578 u36 36),Z1181,Z1181⟩,⟨(R u44 Z2119 44),Z5492,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2784,Z6788,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z558 91),Z3799,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),(R Z4759 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,(R (R Z5764 u36 36) u56 56),Z2339,Z2339⟩,⟨(R u121 Z2935 121),Z6997,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z751,(R Z4020 u8 8),Z751,Z751⟩,⟨Z1603,(R Z4876 u8 8),Z1603,Z1603⟩,⟨(R u44 Z2446 44),Z6065,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3160,(R (R Z7136 u7 7) u71 71),Z3160,Z3160⟩⟩,⟨⟨Z936,Z4304,Z936,Z936⟩,⟨Z1854,(R Z5124 u90 90),Z1854,Z1854⟩,⟨Z2630,Z6552,Z2630,Z2630⟩,⟨Z3299,Z7450,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3620,(R Z7803 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4650,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2179 44),(R Z5550 u36 36),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2805,Z6854,Z2805,Z2805⟩⟩,⟨⟨(R u74 Z605 74),Z3854,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1427 91),(R (R Z4789 u8 8) u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2371,Z5799,Z2371,Z2371⟩,⟨(R u57 Z2953 57),Z7025,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z781,(R Z4048 u8 8),Z781,Z781⟩,⟨(R u94 Z1643 94),(R Z4902 u8 8),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R Z2485 u104 104),(R (R Z6121 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u94 Z3197 94),(R (R Z7160 u7 7) u71 71),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z1006,(R Z4407 u56 56),Z1006,Z1006⟩,⟨(R u101 Z1892 101),(R Z5187 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2674,(R Z6616 u104 104),Z2674,Z2674⟩,⟨Z3315,Z7481,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R Z7662 u104 104),(R u65 Z27 65)⟩,⟨(R u21 Z1044 21),(R Z4516 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1959 37),Z5328,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2696,Z6725,Z2696,Z2696⟩⟩,⟨⟨Z406,Z3690,Z406,Z406⟩,⟨Z1253,(R Z4696 u56 56),Z1253,Z1253⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5671 u36 36),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z2855,(R (R Z6896 u7 7) u71 71),Z2855,Z2855⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z3891,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 Z1546 94),(R Z4821 u8 8),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2411,(R Z5869 u56 56),Z2411,Z2411⟩,⟨(R u44 Z3069 44),(R (R Z7066 u7 7) u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z816,Z4166,Z816,Z816⟩,⟨(R (R Z1733 u36 36) u38 38),Z4997,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2568,(R (R Z6152 u7 7) u71 71),Z2568,Z2568⟩,⟨Z3247,Z7340,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,(R Z7742 u104 104),(R u1 Z104 1)⟩,⟨(R u94 Z1136 94),Z4552,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u57 Z2067 57),Z5417,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2740 101),(R (R Z6746 u7 7) u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3754,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),(R Z4736 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2304 101),(R Z5728 u56 56),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2909 u104 104),Z6945,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z712,(R (R Z3999 u8 8) u90 90),Z712,Z712⟩,⟨(R u27 Z1571 27),(R Z4856 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,Z6007,Z2434,Z2434⟩,⟨(R u57 Z3118 57),(R (R Z7113 u7 7) u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4242,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1797,Z5037,Z1797,Z1797⟩,⟨Z2588,Z6456,Z2588,Z2588⟩,⟨Z3277,Z7392,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z184,Z3575,(R Z7775 u104 104),Z184⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4586 u36 36),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2134,Z5506,Z2134,Z2134⟩,⟨Z2792,Z6820,Z2792,Z2792⟩⟩,⟨⟨(R u44 Z572 44),Z3814,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1395 27),(R Z4763 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),(R Z5771 u36 36),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2941 121),Z7004,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z760,(R Z4026 u8 8),Z760,Z760⟩,⟨Z1624,(R Z4884 u8 8),Z1624,Z1624⟩,⟨Z2450,(R Z6072 u104 104),Z2450,Z2450⟩,⟨Z3179,(R (R Z7141 u7 7) u71 71),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z964 91),Z4342,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1867 u104 104),Z5141,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2642,Z6568,Z2642,Z2642⟩,⟨Z3303,Z7459,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z287,Z3637,(R Z7807 u104 104),Z287⟩,⟨Z1235,(R Z4658 u56 56),Z1235,Z1235⟩,⟨Z2214,Z5570,Z2214,Z2214⟩,⟨Z2824,Z6871,Z2824,Z2824⟩⟩,⟨⟨Z621,Z3861,Z621,Z621⟩,⟨(R Z1446 u90 90),(R (R Z4795 u8 8) u56 56),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2377,(R Z5824 u56 56),Z2377,Z2377⟩,⟨(R u121 Z2973 121),Z7029,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z789,Z4080,Z789,Z789⟩,⟨(R u94 Z1647 94),Z4913,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u57 Z2493 57),(R (R Z6130 u7 7) u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3201,(R (R Z7164 u7 7) u71 71),Z3201,Z3201⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4428 u90 90),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1896 101),Z5205,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2678,(R Z6628 u104 104),Z2678,Z2678⟩,⟨Z3337,Z7486,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,Z7647,(R u1 Z6 1)⟩,⟨Z1021,(R (R Z4456 u56 56) u90 90),Z1021,Z1021⟩,⟨(R u101 Z1902 101),Z5251,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2683,Z6672,Z2683,Z2683⟩⟩,⟨⟨(R Z298 u66 66),Z3645,Z7834,(R Z298 u66 66)⟩,⟨Z1242,Z4664,Z1242,Z1242⟩,⟨Z2222,(R Z5593 u90 90),Z2222,Z2222⟩,⟨Z2833,Z6877,Z2833,Z2833⟩⟩,⟨⟨Z647,Z3873,Z647,Z647⟩,⟨(R u94 Z1483 94),(R Z4802 u8 8),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2382,(R Z5843 u56 56),Z2382,Z2382⟩,⟨(R u121 Z2980 121),Z7035,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4096,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1657,Z4929,Z1657,Z1657⟩,⟨Z2537,(R (R Z6135 u7 7) u71 71),Z2537,Z2537⟩,⟨Z3211,(R (R Z7169 u7 7) u71 71),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7674,(R u65 Z32 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4530,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R (R Z5378 u36 36) u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2706 37),Z6730,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3726,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4712 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R Z5689 u56 56),Z2276,Z2276⟩,⟨Z2887,Z6920,Z2887,Z2887⟩⟩,⟨⟨Z701,(R Z3980 u8 8),Z701,Z701⟩,⟨(R u94 (R Z1551 u90 90) 94),(R (R Z4831 u8 8) u90 90),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2418,Z5955,Z2418,Z2418⟩,⟨(R Z3099 u108 108),(R (R (R Z7074 u7 7) u71 71) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z821,Z4196,Z821,Z821⟩,⟨Z1750,(R Z5014 u36 36),Z1750,Z1750⟩,⟨(R u82 Z2577 82),(R (R Z6159 u7 7) u71 71),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3260,Z7361,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,Z7756,(R u65 Z130 65)⟩,⟨(R u94 Z1141 94),(R Z4564 u36 36),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2100 121),Z5463,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2771,(R Z6771 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3776,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R Z4751 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2316 101),(R Z5747 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2925 57),Z6977,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4008 u8 8),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1586 91),(R (R Z4863 u8 8) u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2439,(R (R Z6030 u7 7) u71 71),Z2439,Z2439⟩,⟨(R u121 Z3138 121),(R (R Z7128 u7 7) u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 Z916 82),Z4272,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1812,Z5074,Z1812,Z1812⟩,⟨Z2615,Z6486,Z2615,Z2615⟩,⟨Z3292,Z7429,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3593,Z7787,(R Z189 u66 66)⟩,⟨Z1202,(R Z4608 u56 56),Z1202,Z1202⟩,⟨(R u74 Z2161 74),Z5523,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2797,Z6845,Z2797,Z2797⟩⟩,⟨⟨(R u44 Z585 44),Z3830,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1400 27),(R Z4768 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2356,(R Z5780 u36 36),Z2356,Z2356⟩,⟨Z2946,(R Z7011 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z773,(R (R Z4035 u8 8) u56 56),Z773,Z773⟩,⟨(R Z1630 u30 30),(R (R Z4890 u8 8) u56 56),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2455,Z6092,Z2455,Z2455⟩,⟨Z3187,(R (R (R Z7147 u7 7) u71 71) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z977 91),Z4360,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),(R Z5168 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2649,Z6592,Z2649,Z2649⟩,⟨Z3308,(R Z7467 u104 104),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R Z7652 u104 104),(R u1 Z11 1)⟩,⟨(R u82 Z1029 82),(R Z4476 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1937 101),Z5292,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2687,Z6700,Z2687,Z2687⟩⟩,⟨⟨Z396,Z3665,Z7840,Z396⟩,⟨Z1246,Z4672,Z1246,Z1246⟩,⟨(R u44 Z2229 44),(R (R Z5614 u36 36) u90 90),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2840,(R (R Z6885 u7 7) u71 71),Z2840,Z2840⟩⟩,⟨⟨Z669,Z3879,Z669,Z669⟩,⟨(R u94 Z1530 94),(R (R Z4809 u8 8) u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2392,(R Z5849 u56 56),Z2392,Z2392⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7058 u7 7) u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z809,Z4112,Z809,Z809⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4967,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2552,(R (R (R Z6139 u7 7) u71 71) u104 104),Z2552,Z2552⟩,⟨Z3234,Z7303,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3470,Z7682,(R u1 Z39 1)⟩,⟨(R u21 Z1099 21),(R Z4539 u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1998 101),Z5400,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6738 u7 7) u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u74 Z498 74),Z3742,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4722,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u37 Z2285 37),(R Z5702 u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2894,Z6934,Z2894,Z2894⟩⟩,⟨⟨(R u94 Z705 94),(R Z3988 u8 8),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1558 27),(R Z4842 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,Z5982,Z2427,Z2427⟩,⟨(R Z3103 u108 108),(R (R Z7079 u7 7) u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z825,Z4210,Z825,Z825⟩,⟨(R Z1762 u66 66),Z5021,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2581,(R (R Z6165 u7 7) u71 71),Z2581,Z2581⟩,⟨Z3265,(R Z7373 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3564,Z7761,(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 Z1152 21),(R (R Z4574 u36 36) u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2112,(R Z5484 u56 56),Z2112,Z2112⟩,⟨(R Z2778 u38 38),Z6783,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z554 91),Z3787,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R (R Z4755 u8 8) u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2325,(R (R Z5757 u36 36) u56 56),Z2325,Z2325⟩,⟨(R u121 Z2932 121),Z6992,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z728,(R Z4014 u8 8),Z728,Z728⟩,⟨(R u91 Z1596 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,Z6040,Z2443,Z2443⟩,⟨(R u121 Z3150 121),(R (R Z7133 u7 7) u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R u82 (R Z933 u66 66) 82) u90 90),Z4290,(R (R u82 (R Z933 u66 66) 82) u90 90),(R (R u82 (R Z933 u66 66) 82) u90 90)⟩,⟨Z1817,(R Z5111 u56 56),Z1817,Z1817⟩,⟨Z2623,Z6545,Z2623,Z2623⟩,⟨Z3296,Z7447,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3615,Z7793,(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4636 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2170,Z5529,Z2170,Z2170⟩,⟨Z2802,Z6851,Z2802,Z2802⟩⟩,⟨⟨Z596,Z3839,Z596,Z596⟩,⟨(R u27 Z1404 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,Z5789,Z2367,Z2367⟩,⟨(R u57 Z2950 57),Z7022,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z777,(R Z4042 u8 8),Z777,Z777⟩,⟨(R u94 Z1635 94),(R (R Z4899 u8 8) u56 56),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2477,(R (R Z6110 u7 7) u71 71),Z2477,Z2477⟩,⟨(R u94 Z3194 94),(R (R (R Z7151 u7 7) u71 71) u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z989,Z4398,Z989,Z989⟩,⟨(R u101 Z1889 101),(R Z5174 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z6606 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3312,Z7477,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7657,(R u65 Z24 65)⟩,⟨Z1034,Z4490,Z1034,Z1034⟩,⟨(R u101 Z1941 101),Z5304,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2692,Z6721,Z2692,Z2692⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3683,Z7850,(R (R Z403 u71 71) u104 104)⟩,⟨Z1250,Z4686,Z1250,Z1250⟩,⟨(R u44 Z2236 44),(R (R Z5647 u56 56) u90 90),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z2850,(R (R Z6892 u7 7) u71 71),Z2850,Z2850⟩⟩,⟨⟨Z675,Z3883,Z675,Z675⟩,⟨(R u94 Z1540 94),(R (R Z4816 u8 8) u36 36),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2404,(R Z5853 u56 56),Z2404,Z2404⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7063 u7 7) u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z813,(R Z4150 u36 36),Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4992 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2564 u18 18),(R (R Z6147 u7 7) u71 71),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3240,(R Z7335 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3509,Z7737,(R u1 Z91 1)⟩,⟨(R u82 Z1133 82),Z4546,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5408 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u101 Z2732 101),(R (R Z6743 u7 7) u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),Z3749,(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,⟨(R u27 Z1368 27),Z4730,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2294 37),(R Z5714 u36 36),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2903,Z6941,Z2903,Z2903⟩⟩,⟨⟨(R u94 (R u74 Z709 74) 94),(R Z3995 u8 8),(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u27 Z1565 27),(R Z4852 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,(R Z5998 u104 104),Z2431,Z2431⟩,⟨(R u57 Z3111 57),(R (R Z7109 u7 7) u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z829,Z4228,Z829,Z829⟩,⟨(R Z1787 u36 36),(R Z5032 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u82 Z2585 82),Z6270,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3271,Z7385,Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z172,Z3570,(R Z7771 u104 104),Z172⟩,⟨Z1183,(R Z4580 u36 36),Z1183,Z1183⟩,⟨Z2122,Z5493,Z2122,Z2122⟩,⟨Z2788,Z6790,Z2788,Z2788⟩⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,⟨(R u91 Z1392 91),(R Z4760 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,(R Z5765 u36 36),Z2341,Z2341⟩,⟨(R u121 Z2937 121),Z7000,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z753,(R Z4022 u8 8),Z753,Z753⟩,⟨Z1606,(R (R Z4879 u8 8) u56 56),Z1606,Z1606⟩,⟨(R u44 Z2447 44),Z6067,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3166,(R (R (R Z7137 u7 7) u71 71) u104 104),Z3166,Z3166⟩⟩,⟨⟨(R u27 Z941 27),Z4308,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1860,Z5133,Z1860,Z1860⟩,⟨Z2632,Z6556,Z2632,Z2632⟩,⟨Z3300,Z7451,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3632,(R Z7804 u104 104),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1232,Z4651,Z1232,Z1232⟩,⟨Z2207,Z5567,Z2207,Z2207⟩,⟨Z2806,Z6855,Z2806,Z2806⟩⟩,⟨⟨Z608,Z3858,Z608,Z608⟩,⟨(R u91 Z1428 91),(R Z4792 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2372,Z5817,Z2372,Z2372⟩,⟨(R u57 Z2954 57),Z7026,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z783,Z4064,Z783,Z783⟩,⟨(R u94 Z1644 94),(R Z4903 u8 8),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6122 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3198,(R (R Z7161 u7 7) u71 71),Z3198,Z3198⟩⟩,⟨⟨Z1008,(R Z4408 u56 56),Z1008,Z1008⟩,⟨(R u101 Z1893 101),(R Z5188 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2675,(R Z6618 u104 104),Z2675,Z2675⟩,⟨Z3316,Z7482,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3441,(R Z7663 u104 104),(R u65 Z28 65)⟩,⟨(R u21 Z1046 21),Z4520,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1960 37),(R Z5340 u90 90),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2697,Z6726,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z417 1),Z3691,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4700,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5675,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2856,(R (R Z6897 u7 7) u71 71),Z2856,Z2856⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),(R Z3974 u8 8),(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R Z4822 u8 8) u56 56),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨Z2413,(R Z5870 u56 56),Z2413,Z2413⟩,⟨(R u44 Z3072 44),(R (R Z7067 u7 7) u71 71),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z817,Z4180,Z817,Z817⟩,⟨(R (R Z1734 u36 36) u38 38),Z4999,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2570,(R (R Z6154 u7 7) u71 71),Z2570,Z2570⟩,⟨Z3251,Z7353,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R Z7743 u104 104),(R u65 Z116 65)⟩,⟨Z1137,(R Z4556 u36 36),Z1137,Z1137⟩,⟨(R u57 Z2070 57),(R Z5421 u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2753,(R (R Z6747 u7 7) u71 71),Z2753,Z2753⟩⟩,⟨⟨(R u27 Z522 27),Z3756,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R Z4740 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R Z5734 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2910 u104 104),Z6972,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4000 u8 8) u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1572 27),(R Z4857 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2435,Z6022,Z2435,Z2435⟩,⟨(R u57 Z3124 57),(R (R Z7114 u7 7) u71 71),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4244,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1799,(R Z5038 u56 56),Z1799,Z1799⟩,⟨Z2594,(R Z6462 u104 104),Z2594,Z2594⟩,⟨Z3280,Z7424,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z185,Z3577,Z7782,Z185⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4588 u36 36),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2148,Z5507,Z2148,Z2148⟩,⟨Z2793,Z6823,Z2793,Z2793⟩⟩,⟨⟨(R u44 Z574 44),Z3816,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1396 27),(R (R Z4764 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),(R Z5772 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2942 121),Z7005,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z763,(R Z4028 u8 8),Z763,Z763⟩,⟨Z1626,(R (R Z4885 u8 8) u56 56),Z1626,Z1626⟩,⟨Z2451,Z6078,Z2451,Z2451⟩,⟨(R Z3180 u30 30),(R (R Z7142 u7 7) u71 71),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u91 Z967 91),Z4346,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1868 u108 108),Z5145,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2644,(R Z6570 u104 104),Z2644,Z2644⟩,⟨Z3304,Z7460,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z289,Z3639,(R Z7810 u104 104),Z289⟩,⟨Z1236,(R Z4659 u56 56),Z1236,Z1236⟩,⟨(R Z2217 u108 108),Z5571,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2827 u56 56),Z6872,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z628,Z3862,Z628,Z628⟩,⟨Z1447,(R Z4796 u8 8),Z1447,Z1447⟩,⟨Z2378,(R Z5828 u56 56),Z2378,Z2378⟩,⟨(R u121 Z2974 121),Z7030,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z793,(R Z4082 u36 36),Z793,Z793⟩,⟨(R u94 Z1648 94),Z4914,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2511,(R (R Z6131 u7 7) u71 71),Z2511,Z2511⟩,⟨(R u94 Z3202 94),(R (R Z7165 u7 7) u71 71),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R Z1013 u18 18),(R (R Z4432 u36 36) u90 90),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1897 101),(R Z5235 u90 90),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2679,Z6660,Z2679,Z2679⟩,⟨Z3339,Z7487,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,Z7648,(R u1 Z7 1)⟩,⟨(R u82 Z1026 82),(R Z4460 u90 90),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1903 101),Z5253,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2684,Z6684,Z2684,Z2684⟩⟩,⟨⟨Z390,Z3649,Z7835,Z390⟩,⟨Z1243,Z4666,Z1243,Z1243⟩,⟨(R u44 Z2224 44),(R Z5595 u90 90),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2834,Z6880,Z2834,Z2834⟩⟩,⟨⟨Z665,Z3874,Z665,Z665⟩,⟨(R Z1499 u85 85),(R (R Z4803 u8 8) u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2385,Z5844,Z2385,Z2385⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7036,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z805,(R Z4106 u56 56),Z805,Z805⟩,⟨Z1659,Z4940,Z1659,Z1659⟩,⟨Z2541,(R (R Z6136 u7 7) u71 71),Z2541,Z2541⟩,⟨Z3219,(R (R Z7170 u7 7) u71 71),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3463,Z7675,(R u65 Z33 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4532,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1983 u7 7),Z5390,(R Z1983 u7 7),(R Z1983 u7 7)⟩,⟨(R u37 Z2708 37),(R (R Z6732 u7 7) u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3727,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4714 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),Z5690,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2889,Z6922,Z2889,Z2889⟩⟩,⟨⟨(R u74 Z702 74),(R Z3982 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R (R Z4834 u8 8) u56 56) u90 90),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨Z2420,Z5956,Z2420,Z2420⟩,⟨Z3100,(R (R Z7076 u7 7) u71 71),Z3100,Z3100⟩⟩,⟨⟨Z822,Z4200,Z822,Z822⟩,⟨Z1752,(R (R Z5017 u36 36) u56 56),Z1752,Z1752⟩,⟨Z2578,(R (R Z6160 u7 7) u71 71),Z2578,Z2578⟩,⟨Z3262,(R Z7362 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3547,Z7757,(R Z139 u71 71)⟩,⟨Z1148,(R Z4566 u36 36),Z1148,Z1148⟩,⟨(R u121 Z2102 121),(R Z5466 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6773,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3780,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),(R Z4752 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2317 101),(R Z5748 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2929 57),Z6978,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z724,(R (R Z4010 u8 8) u36 36),Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u44 Z2440 44),(R (R Z6031 u7 7) u71 71),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u121 Z3142 121),(R (R (R Z7129 u7 7) u71 71) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u82 Z922 82),(R Z4276 u36 36),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1813,Z5085,Z1813,Z1813⟩,⟨Z2616,Z6488,Z2616,Z2616⟩,⟨Z3293,Z7431,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3595,Z7788,(R Z190 u66 66)⟩,⟨Z1203,Z4612,Z1203,Z1203⟩,⟨(R u74 Z2162 74),Z5525,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2798,Z6847,Z2798,Z2798⟩⟩,⟨⟨(R Z586 u10 10),Z3833,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1401 27),(R (R Z4774 u8 8) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R (R Z5783 u36 36) u56 56),Z2358,Z2358⟩,⟨(R u57 Z2947 57),(R Z7012 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z774 u71 71),(R (R Z4036 u8 8) u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1631,(R Z4891 u8 8),Z1631,Z1631⟩,⟨Z2464,Z6098,Z2464,Z2464⟩,⟨(R u94 Z3188 94),(R (R (R Z7148 u7 7) u71 71) u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u91 Z980 91),Z4380,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),Z5169,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2651,Z6596,Z2651,Z2651⟩,⟨Z3309,Z7474,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,Z7654,(R u1 Z15 1)⟩,⟨(R u82 Z1030 82),Z4484,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1938 101),Z5293,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2688,(R (R Z6713 u7 7) u71 71),Z2688,Z2688⟩⟩,⟨⟨(R Z400 u71 71),Z3666,Z7842,(R Z400 u71 71)⟩,⟨Z1247,(R Z4678 u56 56),Z1247,Z1247⟩,⟨(R u44 Z2230 44),(R (R Z5616 u36 36) u90 90),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2841,(R (R Z6886 u7 7) u71 71),Z2841,Z2841⟩⟩,⟨⟨Z670,Z3880,Z670,Z670⟩,⟨(R u94 Z1534 94),(R Z4810 u8 8),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2394,Z5850,Z2394,Z2394⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7059 u7 7) u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z810,Z4114,Z810,Z810⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z4979 u90 90),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2553,(R (R (R Z6140 u7 7) u71 71) u104 104),Z2553,Z2553⟩,⟨Z3236,Z7304,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3472,Z7685,(R u1 Z42 1)⟩,⟨(R u21 Z1105 21),(R Z4540 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5401,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6739 u7 7) u71 71),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u90 90),Z3743,(R (R u74 (R Z506 u66 66) 74) u90 90),(R (R u74 (R Z506 u66 66) 74) u90 90)⟩,⟨(R (R (R Z1332 u10 10) u18 18) u30 30),Z4724,(R (R (R Z1332 u10 10) u18 18) u30 30),(R (R (R Z1332 u10 10) u18 18) u30 30)⟩,⟨(R u37 Z2287 37),Z5705,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2896,Z6936,Z2896,Z2896⟩⟩,⟨⟨Z706,(R Z3990 u8 8),Z706,Z706⟩,⟨(R u27 Z1559 27),(R (R Z4849 u8 8) u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2428,Z5984,Z2428,Z2428⟩,⟨Z3105,(R (R Z7080 u7 7) u71 71),Z3105,Z3105⟩⟩,⟨⟨Z826,Z4212,Z826,Z826⟩,⟨(R Z1763 u66 66),Z5022,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u82 Z2582 82),(R (R Z6166 u7 7) u71 71),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3267,(R Z7375 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3566,Z7762,(R (R Z164 u8 8) u36 36)⟩,⟨Z1157,(R (R Z4575 u36 36) u56 56),Z1157,Z1157⟩,⟨Z2117,(R Z5490 u56 56),Z2117,Z2117⟩,⟨Z2781,(R Z6785 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z555 91),Z3789,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),(R Z4757 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2329,(R Z5760 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2933 121),Z6995,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z747,(R Z4016 u8 8),Z747,Z747⟩,⟨(R u91 Z1597 91),(R Z4869 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2444,Z6054,Z2444,Z2444⟩,⟨Z3155,(R (R Z7134 u7 7) u71 71),Z3155,Z3155⟩⟩,⟨⟨(R (R u82 (R Z934 u66 66) 82) u90 90),Z4292,(R (R u82 (R Z934 u66 66) 82) u90 90),(R (R u82 (R Z934 u66 66) 82) u90 90)⟩,⟨Z1847,(R Z5115 u90 90),Z1847,Z1847⟩,⟨Z2626,Z6547,Z2626,Z2626⟩,⟨Z3297,Z7448,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3616,Z7795,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4640,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2172 44),(R Z5544 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2803,Z6852,Z2803,Z2803⟩⟩,⟨⟨(R u74 Z602 74),Z3840,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1425 91),(R Z4783 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,(R Z5792 u56 56),Z2368,Z2368⟩,⟨(R u57 Z2951 57),Z7023,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z778,(R Z4044 u8 8),Z778,Z778⟩,⟨Z1640,(R (R Z4900 u8 8) u56 56),Z1640,Z1640⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6111 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3195,(R (R Z7158 u7 7) u71 71),Z3195,Z3195⟩⟩,⟨⟨Z995,Z4400,Z995,Z995⟩,⟨(R u101 Z1890 101),Z5180,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6610 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3313,Z7478,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7658,(R u65 Z25 65)⟩,⟨Z1035,Z4504,Z1035,Z1035⟩,⟨(R Z1957 u104 104),(R Z5307 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2693,Z6722,Z2693,Z2693⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3684,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1251,Z4688,Z1251,Z1251⟩,⟨(R u44 Z2239 44),(R (R Z5648 u56 56) u90 90),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2853,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z680,Z3884,Z680,Z680⟩,⟨(R u94 Z1541 94),(R Z4819 u8 8),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2406,(R Z5857 u56 56),Z2406,Z2406⟩,⟨Z3052,(R (R Z7064 u7 7) u71 71),Z3052,Z3052⟩⟩,⟨⟨Z814,(R Z4152 u36 36),Z814,Z814⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4994,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2565 u18 18),(R (R Z6148 u7 7) u71 71),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3245,Z7337,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z7739,(R u1 Z92 1)⟩,⟨(R u82 Z1134 82),Z4548,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5412 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u101 Z2734 101),(R (R Z6744 u7 7) u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u90 90),Z3750,(R (R u74 (R Z511 u66 66) 74) u90 90),(R (R u74 (R Z511 u66 66) 74) u90 90)⟩,⟨(R u27 Z1372 27),Z4732,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2296 37),(R Z5715 u36 36),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z2906 u104 104),Z6942,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z710 74),(R Z3996 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1566 27),(R Z4853 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,(R Z6000 u104 104),Z2432,Z2432⟩,⟨(R u57 Z3112 57),(R (R (R Z7110 u7 7) u71 71) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z830,(R Z4239 u56 56),Z830,Z830⟩,⟨(R Z1788 u36 36),Z5033,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u82 Z2586 82),Z6309,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3274,Z7386,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z175,Z3572,(R Z7772 u104 104),Z175⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4582 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2128 44),(R Z5503 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2790,Z6791,Z2790,Z2790⟩⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,⟨(R u91 Z1393 91),(R Z4761 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R Z5767 u36 36),Z2345,Z2345⟩,⟨(R u121 Z2939 121),(R Z7001 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z754,(R Z4023 u8 8),Z754,Z754⟩,⟨Z1614,(R Z4882 u8 8),Z1614,Z1614⟩,⟨(R u44 Z2448 44),Z6068,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3172,(R (R Z7139 u7 7) u71 71),Z3172,Z3172⟩⟩,⟨⟨(R u27 Z945 27),Z4314,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5135,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2639,Z6564,Z2639,Z2639⟩,⟨Z3301,Z7452,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3633,(R Z7805 u104 104),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1233,Z4652,Z1233,Z1233⟩,⟨Z2209,(R Z5568 u56 56),Z2209,Z2209⟩,⟨Z2817,(R Z6857 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z616 u108 108),Z3859,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1429 91),(R Z4793 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2374,(R Z5819 u56 56),Z2374,Z2374⟩,⟨(R u57 Z2955 57),Z7027,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z784,Z4074,Z784,Z784⟩,⟨(R u94 Z1645 94),Z4909,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6124 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R u94 Z3199 94),(R (R Z7162 u7 7) u71 71),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z1009,Z4412,Z1009,Z1009⟩,⟨(R u101 Z1894 101),Z5196,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2676,(R Z6624 u104 104),Z2676,Z2676⟩,⟨Z3322,Z7483,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3443,(R Z7664 u104 104),(R u65 Z29 65)⟩,⟨(R u21 Z1051 21),Z4524,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1961 37),Z5356,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2699,Z6727,Z2699,Z2699⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3692,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4704,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2246 44),Z5680,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2857,(R (R Z6898 u7 7) u71 71),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z698 74),(R Z3976 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z4823 u8 8),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨Z2414,(R Z5871 u56 56),Z2414,Z2414⟩,⟨Z3074,(R (R Z7070 u7 7) u71 71),Z3074,Z3074⟩⟩,⟨⟨Z818,Z4182,Z818,Z818⟩,⟨(R (R Z1735 u36 36) u38 38),Z5000,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u82 Z2571 82),(R (R Z6156 u7 7) u71 71),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3257,Z7356,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7746 u104 104),(R u65 Z117 65)⟩,⟨(R u94 (R u82 Z1138 82) 94),(R Z4560 u36 36),(R u94 (R u82 Z1138 82) 94),(R u94 (R u82 Z1138 82) 94)⟩,⟨(R u57 Z2076 57),Z5430,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2758,Z6764,Z2758,Z2758⟩⟩,⟨⟨(R u27 Z531 27),Z3763,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),(R (R Z4741 u8 8) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z5735,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2911 u104 104),Z6973,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z4002 u8 8),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u91 Z1580 91),(R Z4858 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 Z2436 44),Z6026,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3132 121),(R (R Z7115 u7 7) u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4246,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1800,Z5039,Z1800,Z1800⟩,⟨Z2597,(R Z6464 u104 104),Z2597,Z2597⟩,⟨Z3283,Z7425,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z186,Z3579,Z7783,Z186⟩,⟨(R Z1199 u71 71),Z4592,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u74 Z2150 74),Z5508,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2794,Z6839,Z2794,Z2794⟩⟩,⟨⟨Z582,Z3820,Z582,Z582⟩,⟨(R u27 Z1397 27),(R Z4765 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),(R Z5773 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2943 121),Z7006,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z766,(R Z4030 u8 8),Z766,Z766⟩,⟨(R Z1627 u30 30),(R Z4886 u8 8),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u44 Z2452 44),Z6080,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3181 u30 30),(R (R Z7143 u7 7) u71 71),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u91 Z970 91),Z4348,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5150 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2645,(R Z6572 u104 104),Z2645,Z2645⟩,⟨Z3305,(R Z7462 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3641,(R Z7811 u104 104),(R Z294 u66 66)⟩,⟨Z1237,(R Z4660 u56 56),Z1237,Z1237⟩,⟨(R Z2219 u108 108),(R Z5581 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2829 u56 56),Z6873,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z634,Z3864,Z634,Z634⟩,⟨(R Z1470 u30 30),(R Z4799 u8 8),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2379,Z5829,Z2379,Z2379⟩,⟨(R u121 Z2975 121),Z7031,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z796,(R Z4084 u36 36),Z796,Z796⟩,⟨Z1649,(R Z4917 u56 56),Z1649,Z1649⟩,⟨(R u121 Z2516 121),(R (R Z6132 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u94 Z3203 94),(R (R Z7166 u7 7) u71 71),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u82 Z1016 82),(R Z4444 u90 90),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1898 101),(R Z5240 u90 90),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2680,Z6664,Z2680,Z2680⟩,⟨Z3341,Z7643,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40211 ok40211)
