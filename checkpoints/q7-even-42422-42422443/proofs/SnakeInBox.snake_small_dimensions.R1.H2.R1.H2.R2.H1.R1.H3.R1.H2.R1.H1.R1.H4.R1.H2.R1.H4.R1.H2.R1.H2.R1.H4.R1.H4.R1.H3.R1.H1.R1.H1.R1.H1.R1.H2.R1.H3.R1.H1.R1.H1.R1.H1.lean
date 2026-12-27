import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s28470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 127552744914956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803303)) (node (node (lf 9740205143286557491204) (lf 3309933) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7181033517) (lf 1080987066341130268) (lf 7181033517) (lf 7181033517)) (node (lf 14698569875) (lf 7231817312605183361044) (lf 14698569875) (lf 14698569875)) (lf 110621361578709332567834702)) (node (node (lf 99516071190661) (lf 878300893987373086) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639465) (lf 7084387492795500675124) (lf 3825639465) (lf 3825639465)) (node (lf 121510733455517) (lf 8781532969282489057306) (lf 121510733455517) (lf 121510733455517)) (lf 16443416757)) (node (node (lf 51131384569883) (lf 123158390063162) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 81372987424776) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108474425509) (lf 8117450201319434911804) (lf 128108474425509) (lf 128108474425509)) (lf 8389533761))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 8855274908481676066840) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 8707863078881247084556) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579047833768)) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 59927477723149) (lf 8486340030305348829214) (lf 59927477723149) (lf 59927477723149)) (node (lf 990909030104334484) (lf 120956211920916) (lf 990909030104334484) (lf 990909030104334484)) (lf 8855513644349823500462)) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 1008911882130030650) (lf 12416524441) (lf 12416524441)) (node (lf 123710025195735) (lf 1343524) (lf 123710025195735) (lf 123710025195735)) (lf 16980599003)) (node (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341883) (lf 107761266884616) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 8707854102468317904964) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 3154436131) (lf 7822176177757792567324) (lf 3154436131) (lf 3154436131)) (node (lf 1925339) (lf 7231862345302922264590) (lf 1925339) (lf 1925339)) (lf 68726792478765)) (node (node (lf 1163400) (lf 900827138058944536) (lf 1163400) (lf 1163400)) (node (lf 130854635823270) (lf 7822320299542938452008) (lf 130854635823270) (lf 130854635823270)) (node (lf 999917328870719638) (lf 8707754996888236507156) (lf 999917328870719638) (lf 999917328870719638)) (lf 16175186156)) (node (node (lf 84122707067016) (lf 123158389948460) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738222026805) (lf 9150666030031676768320) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918370892693662) (lf 108864268189756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 114852565098911132447113276)) (node (node (lf 2080563215) (lf 1117009268907638868) (lf 2080563215) (lf 2080563215)) (node (lf 106115624304824) (lf 8560181037701221892104) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143297191) (lf 129757942218856) (lf 131407143297191) (lf 131407143297191)) (lf 3490073))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786378440740) (lf 8855247889082935050268) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13893165199) (lf 8781532962685419290638) (lf 13893165199) (lf 13893165199)) (lf 132507057823917)) (node (node (lf 29139004497941) (lf 878307490923020316) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 6862999537914772619308) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846151899) (lf 107762474844186) (lf 16846151899) (lf 16846151899)) (lf 8121131061)) (node (node (lf 120407194820755) (lf 1144021519413788718) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661785629) (lf 1144046261780856944) (lf 33538661785629) (lf 33538661785629)) (node (lf 8634112179769926238370) (lf 130855172161606) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 14093884496544365527102)) (node (node (lf 999903581552427150) (lf 138553498624124) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940559313576148996) (lf 6936642381429482881036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 57731273269289) (lf 3522857)))) (node (node (node (node (lf 155655) (lf 3440955) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 7379400274593406222360) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 103363488743436) (lf 57729259987013) (lf 57729259987013)) (lf 136904835915945)) (node (node (lf 10268778631) (lf 3342703) (lf 10268778631) (lf 10268778631)) (node (lf 1342130966965354530) (lf 8486529180390187106332) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 64327672045637) (lf 8559982885914686996500) (lf 64327672045637) (lf 64327672045637)) (lf 132507192090855)) (node (node (lf 6641530511650192507012) (lf 954870333990141982) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 8412580087702768582708) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 122056126218266) (lf 139103322218653) (lf 139103322218653)) (lf 136905574121656)) (node (node (lf 4093878285) (lf 1116999922454822970) (lf 4093878285) (lf 4093878285)) (node (lf 139100905906333) (lf 8559955857719852957704) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081112293) (lf 129754989428796) (lf 134706081112293) (lf 134706081112293)) (lf 1729451534196801600))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 1026943870544150552) (lf 99517413499013) (lf 99517413499013)) (node (lf 127556839325832) (lf 81373390077966) (lf 127556839325832) (lf 127556839325832)) (lf 893035)) (node (node (lf 1216014782356905990) (lf 3375485) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130304812884109) (lf 1026943870946803742) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269653250196) (lf 130851816718356) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1974385)) (node (node (lf 10671546503) (lf 1026927928699289640) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 1008922877246472250) (lf 1531963) (lf 1531963)) (node (lf 140202833862863) (lf 130852890460196) (lf 140202833862863) (lf 140202833862863)) (lf 17114816699)) (node (node (lf 121508719730829) (lf 123158725681224) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575599) (lf 127552476479496) (lf 12953575599) (lf 12953575599)) (node (lf 57731273482279) (lf 8707908145663846449220) (lf 57731273482279) (lf 57731273482279)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3473751) (lf 9463472261) (lf 9463472261)) (node (lf 11745435815) (lf 9150341751067296202780) (lf 11745435815) (lf 11745435815)) (node (lf 647239) (lf 1163278) (lf 647239) (lf 647239)) (lf 13429788193594314408036)) (node (node (lf 5570207763) (lf 1080947480969371672) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 9298059825442386935848) (lf 33538930286613) (lf 33538930286613)) (node (lf 8255152219) (lf 130851816718356) (lf 8255152219) (lf 8255152219)) (lf 1666398940121808978)) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 9372062987713613070400) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101313244) (lf 130854501072956) (lf 15101313244) (lf 15101313244)) (lf 139104664527069)) (node (node (lf 52228882882575) (lf 1026938375871692886) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953567416) (lf 129751499767816) (lf 12953567416) (lf 12953567416)) (node (lf 1071984270166769830) (lf 8781695135152958406748) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3277083))) (node (node (node (lf 4764852231) (lf 3391845) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 8412553052910864777244) (lf 128104447402149) (lf 128104447402149)) (node (lf 184725470298184) (lf 127552879132686) (lf 184725470298184) (lf 184725470298184)) (lf 1080994218402152620)) (node (node (lf 83417800140907063963435012) (lf 123158389817372) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296204436) (lf 7084387488397454164012) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675162) (lf 122056126218266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 7852564565)) (node (node (lf 8043618171440365453450) (lf 954870335466537012) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557187765) (lf 9150666050922397696102) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930430971973) (lf 1933420) (lf 59930430971973) (lf 59930430971973)) (lf 140204511707326)) (node (node (lf 4362313753) (lf 1035953271707844708) (lf 4362313753) (lf 4362313753)) (node (lf 1026930679425286276) (lf 84671790792716) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66527500738633) (lf 3326251)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 1008893188150378520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 8560181039900245147660) (lf 57729259986953) (lf 57729259986953)) (lf 136904835899593)) (node (node (lf 7379454317793297612932) (lf 3473779) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3020201997) (lf 9150666010240467468316) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785989) (lf 7231862348601457147924) (lf 121510330785989) (lf 121510330785989)) (lf 140203907735759)) (node (node (lf 7822230220957683957892) (lf 1080971123556745246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639513) (lf 8855337974269622157364) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 8191345245313766752282) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056315)) (node (node (lf 51129237020685) (lf 954870336271843392) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401632412) (lf 84671522357256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134705812644005) (lf 8560181070686570725444) (lf 134705812644005) (lf 134705812644005)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 6862900449926877265948) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 876635) (lf 8191020979543525720078) (lf 876635) (lf 876635)) (lf 16040960235)) (node (node (lf 11745353871) (lf 3309953) (lf 11745353871) (lf 11745353871)) (node (lf 1433647) (lf 1135030262003892254) (lf 1433647) (lf 1433647)) (node (lf 1540282755446259734) (lf 7305793440084505690132) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 7584211049)) (node (node (lf 1253401) (lf 1135014319756378152) (lf 1253401) (lf 1253401)) (node (lf 138001528627387) (lf 1135030263882940474) (lf 138001528627387) (lf 138001528627387)) (node (lf 122610245099679) (lf 8781541981979301953572) (lf 122610245099679) (lf 122610245099679)) (lf 2072701)) (node (node (lf 990895282651873420) (lf 1117002671837872200) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819325087) (lf 8560136001704948105224) (lf 12819325087) (lf 12819325087)) (node (lf 13208364209916567371814) (lf 127556637229126) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (node (lf 11745419399) (lf 1008900885000323100) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 129751902421006) (lf 6375989319) (lf 6375989319)) (lf 13429788193594314358828)) (node (node (lf 10403094675) (lf 1144021517937393688) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950966136852) (lf 1080987067146436648) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107586587) (lf 8781650059574266019860) (lf 6107586587) (lf 6107586587)) (lf 2056419)) (node (node (lf 10404224882845128286226) (lf 878307492130979886) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860077) (lf 8855473093253559795784) (lf 68723570860077) (lf 68723570860077)) (node (lf 7181475939) (lf 122058944790596) (lf 7181475939) (lf 7181475939)) (lf 1139548161054703836)) (node (node (lf 122606218076303) (lf 1144031966183538774) (lf 122606218076303) (lf 122606218076303)) (node (lf 1614019) (lf 8560289124092278980616) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 8781713156148537688168) (lf 66527500755045) (lf 66527500755045)) (lf 3277089))) (node (node (node (lf 13355786375) (lf 3457383) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 1008911880116764700) (lf 128105521160329) (lf 128105521160329)) (node (lf 22549495880) (lf 8707863079980758712334) (lf 22549495880) (lf 22549495880)) (lf 1957999)) (node (node (lf 83418980840616371656237060) (lf 1080971123422527516) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515687) (lf 9298023798844391161900) (lf 1515687) (lf 1515687)) (node (lf 1567320846287716436) (lf 7305757414586021543962) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 16712114405)) (node (node (lf 1946378253) (lf 1035935128759353396) (lf 1946378253) (lf 1946378253)) (node (lf 103916399665325) (lf 9372081032898448162936) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162274341) (lf 129757136912476) (lf 59930162274341) (lf 59930162274341)) (lf 8523849849)) (node (node (lf 158333969596440) (lf 1144039662764933220) (lf 158333969596440) (lf 158333969596440)) (node (lf 56630687899719) (lf 90169349013516) (lf 56630687899719) (lf 56630687899719)) (lf 66528037642281) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 7896017195049270280216) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028745) (lf 130851279847436) (lf 7047028745) (lf 7047028745)) (lf 132506789159081)) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 6862999530218191224862) (lf 7315234829) (lf 7315234829)) (node (lf 121510330671253) (lf 8781388850795878055956) (lf 121510330671253) (lf 121510330671253)) (lf 140203773452463)) (node (node (lf 5838675991) (lf 878296496611885096) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 1135030263480287284) (lf 16711622837) (lf 16711622837)) (node (lf 12913288357382577635406) (lf 8781695098869074690074) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 8389615675)) (node (node (lf 103914386186389) (lf 1026927930309902400) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592303) (lf 7231862342004387381256) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 129755526299716) (lf 130307497435301) (lf 130307497435301)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 6420223628153316507676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 8191048001141289992206) (lf 1925327) (lf 1925327)) (lf 16846282987)) (node (node (lf 9530605704) (lf 878300893584719896) (lf 9530605704) (lf 9530605704)) (node (lf 11142328850567594819598) (lf 7084387486198430908456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122060220809414) (lf 8560172037099036901396) (lf 122060220809414) (lf 122060220809414)) (lf 925801)) (node (node (lf 10330428896601853558792) (lf 878304193461829676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004373065261210) (lf 1080987068757049408) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9371954918371161194702) (lf 129753378816036) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8389500989)) (node (node (lf 2080595991) (lf 123159530987604) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 8781532959386884407304) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 127558113624156) (lf 131407277777095) (lf 131407277777095)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3293533) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 6862972507520915324956) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989263) (lf 8117450176030667472910) (lf 6375989263) (lf 6375989263)) (lf 139104127639781)) (node (node (lf 945840594210685075) (lf 878297595318222876) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 101716973625493) (lf 9150620980841263448104) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853203) (lf 90170288537626) (lf 14832853203) (lf 14832853203)) (lf 2007157)) (node (node (lf 87421711769747) (lf 1026927929101942830) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311925) (lf 1135032465456332900) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 1622086) (lf 15369789603) (lf 15369789603)) (lf 9335178535360133824700)) (node (node (lf 855771350710796430) (lf 131956428636227) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 8117206980551277395980) (lf 1613893) (lf 1613893)) (lf 62129454243913) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 8412670146501176623132) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698586323) (lf 8781713106670514438158) (lf 14698586323) (lf 14698586323)) (lf 62129856897071)) (node (node (lf 117108525670547) (lf 1144021518205829148) (lf 117108525670547) (lf 117108525670547)) (node (lf 1368215) (lf 8486340039101441851438) (lf 1368215) (lf 1368215)) (node (lf 1567320846287667228) (lf 107762474844186) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 16980549845)) (node (node (lf 33537051025429) (lf 1144021519816441908) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557138589) (lf 6051171642093026263048) (lf 106115557138589) (lf 106115557138589)) (node (lf 107598678058756990325784612) (lf 130856782774366) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 8523817025)) (node (node (lf 11208532131) (lf 1144040762276560998) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044231) (lf 108861046964236) (lf 127008023044231) (lf 127008023044231)) (lf 132506789404901) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 1144050657881211000) (lf 55528088969251) (lf 55528088969251)) (node (lf 8486466157489704943750) (lf 129751768203276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132506789404873)) (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1342104577880981538) (lf 1117015863360159772) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8043744303020015894674) (lf 7305604288900155785236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 110620845065368920025317422)) (node (node (lf 117108257235077) (lf 878304192522305566) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639449) (lf 1008908583192444980) (lf 3825639449) (lf 3825639449)) (node (lf 139103053766813) (lf 108861986488346) (lf 139103053766813) (lf 139103053766813)) (lf 2039929)) (node (node (lf 1946329101) (lf 1026927929907249210) (lf 1946329101) (lf 1946329101)) (node (lf 103915996946589) (lf 7305577260705321746440) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681093) (lf 8560172059089269456956) (lf 130307497681093) (lf 130307497681093)) (lf 8121098305))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 9150422813661565763608) (lf 95119098552453) (lf 95119098552453)) (node (lf 127556839325892) (lf 8707908114877520871436) (lf 127556839325892) (lf 127556839325892)) (lf 9150666052578913616040)) (node (node (lf 11611119757) (lf 3539321) (lf 11611119757) (lf 11611119757)) (node (lf 103915460010125) (lf 9150422816960100646942) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364884) (lf 122055723565076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372026984762365821102)) (node (node (lf 14429659287) (lf 900827139132686376) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 8855301948771138011194) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862875) (lf 120957285662756) (lf 140202833862875) (lf 140202833862875)) (lf 16980598971)) (node (node (lf 103914386137229) (lf 1144021520621748288) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 1114120) (lf 4228243487) (lf 4228243487)) (node (lf 9003074083391570215076) (lf 8560289157077627813956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 6912532515) (lf 1008898685977034780) (lf 6912532515) (lf 6912532515)) (node (lf 1794187) (lf 90169483231246) (lf 1794187) (lf 1794187)) (lf 68727060930661)) (node (node (lf 1147016) (lf 954870333587488792) (lf 1147016) (lf 1147016)) (node (lf 130853629116558) (lf 8486403086197690269736) (lf 130853629116558) (lf 130853629116558)) (node (lf 1794139) (lf 120956211920916) (lf 1794139) (lf 1794139)) (lf 16175186152)) (node (node (lf 101165338640532) (lf 1026927928967725100) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738222026797) (lf 9298239982621621616704) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371950412022486253726) (lf 1540156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139105067180253)) (node (node (lf 6375596055) (lf 1135023667417153620) (lf 6375596055) (lf 6375596055)) (node (lf 106115624304824) (lf 120955406614536) (lf 106115624304824) (lf 106115624304824)) (node (lf 1071984270166999238) (lf 130857722298476) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3162395))) (node (node (node (lf 2617319431) (lf 3342687) (lf 2617319431) (lf 2617319431)) (node (lf 89464347826474012186542088) (lf 7084387479601361141788) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16040845519) (lf 108861181181966) (lf 16040845519) (lf 16040845519)) (lf 139104396091565)) (node (node (lf 46731190542357) (lf 900827138327379996) (lf 46731190542357) (lf 46731190542357)) (node (lf 846777897163456660) (lf 7084360466799689891884) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14967070875) (lf 108861986488346) (lf 14967070875) (lf 14967070875)) (lf 8389566565)) (node (node (lf 6862900449933387776138) (lf 878304193998700596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810925) (lf 1135043460572610680) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1802332) (lf 1876069) (lf 1876069)) (lf 140204578824415)) (node (node (lf 2080612377) (lf 138553499082876) (lf 2080612377) (lf 2080612377)) (node (lf 11953940565910645915652) (lf 81373255860236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 66528037642341) (lf 3162411)))) (node (node (node (node (lf 286727) (lf 3473723) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 1008892088638734360) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 8117414146134136815628) (lf 40136939708425) (lf 40136939708425)) (lf 136905372803301)) (node (node (lf 11342651529) (lf 3482023) (lf 11342651529) (lf 11342651529)) (node (lf 1342130966965370914) (lf 8855464061865049227292) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 51132995510293) (lf 8707556838504631844884) (lf 51132995510293) (lf 51132995510293)) (lf 140203907735787)) (node (node (lf 7822122132367603810436) (lf 123158389833758) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120705081) (lf 8855301945472603127860) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 127553684439066) (lf 139103053717661) (lf 139103053717661)) (lf 16712106168)) (node (node (lf 6241361933) (lf 1135014320964337722) (lf 6241361933) (lf 6241361933)) (node (lf 7084401006900703232156) (lf 8781316786604770230280) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307766132933) (lf 8560280145480326545468) (lf 130307766132933) (lf 130307766132933)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 1035951069798907928) (lf 125906229502117) (lf 125906229502117)) (node (lf 127556839309448) (lf 6936642382528994508814) (lf 127556839309448) (lf 127556839309448)) (lf 8255299691)) (node (node (lf 1216014783430647814) (lf 3416479) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103365704188044) (lf 1035951070201561118) (lf 103365704188044) (lf 103365704188044)) (node (lf 1761367) (lf 8117414150532183326740) (lf 1761367) (lf 1761367)) (lf 62129856946281)) (node (node (lf 14429708439) (lf 1035935127954047016) (lf 14429708439) (lf 14429708439)) (node (lf 4228358203) (lf 1035951072080609338) (lf 4228358203) (lf 4228358203)) (node (lf 123710025097375) (lf 8117414159328276348964) (lf 123710025097375) (lf 123710025097375)) (lf 16846250171)) (node (node (lf 846763051944411276) (lf 1026930679290298440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 129751499767816) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 8781695121958818873412) (lf 61029942616135) (lf 61029942616135)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 6641602571436743295004) (lf 15503532199) (lf 15503532199)) (node (lf 778319) (lf 120955809267726) (lf 778319) (lf 778319)) (lf 13429734148749317144620)) (node (node (lf 1812127763) (lf 1080971123154092056) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 1008922876038512680) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869851) (lf 8560280123490093989908) (lf 6241869851) (lf 6241869851)) (lf 2056437)) (node (node (lf 32437673631771) (lf 1144021519279570988) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504349) (lf 9372081002112122585152) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843422) (lf 108864805060676) (lf 1843422) (lf 1843422)) (lf 139104664527037)) (node (node (lf 52231030431759) (lf 1080981571400237142) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953551032) (lf 130851011411976) (lf 12953551032) (lf 12953551032)) (node (lf 1071983720075411622) (lf 8707908159957497610334) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3326235))) (node (node (node (lf 9597689991) (lf 3457381) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 8486340029205837201436) (lf 101716168319113) (lf 101716168319113)) (node (lf 22549217352) (lf 129751902421006) (lf 22549217352) (lf 22549217352)) (lf 1135039063399415980)) (node (node (lf 83418980732527781374738436) (lf 1026927927893983260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675319459988) (lf 1008908582655574060) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810525) (lf 127553684439066) (lf 1810525) (lf 1810525)) (lf 7852564533)) (node (node (lf 8043618172539877081226) (lf 963877534721294388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187757) (lf 9298276037806919712880) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930430971941) (lf 1949806) (lf 59930430971941) (lf 59930430971941)) (lf 140204511576254)) (node (node (lf 1297071879068287000) (lf 1080989267981631588) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8412670170696942895236) (lf 6936669403027247153164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66527500738601) (lf 3440943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 1008898685708599320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028805) (lf 120955675049996) (lf 7047028805) (lf 7047028805)) (lf 136904835899561)) (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 7315234853) (lf 6862945487022662680606) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785941) (lf 7305649324896429572116) (lf 121510330785941) (lf 121510330785941)) (lf 140203907735727)) (node (node (lf 7822230220957885309060) (lf 1116999920575774750) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 1035951071677956148) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703452) (lf 8560280126788628873242) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8523849851)) (node (node (lf 51131384569877) (lf 963877535526600768) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298010295745849426076) (lf 8559982879317617229832) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108474179749) (lf 120959433146436) (lf 128108474179749) (lf 128108474179749)) (lf 3318163))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 7084261378811794538524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1486246157188972610) (lf 84671925010446) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 15906726115)) (node (node (lf 13892837519) (lf 878287699444989976) (lf 13892837519) (lf 13892837519)) (node (lf 3154436111) (lf 1144037461258649630) (lf 3154436111) (lf 3154436111)) (node (lf 122609976631495) (lf 107762072190996) (lf 122609976631495) (lf 122609976631495)) (lf 925807)) (node (node (lf 1677910025) (lf 1144021519011135528) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393243) (lf 1008916280579260480) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 120957285662756) (lf 140202699612319) (lf 140202699612319)) (lf 8389615725)) (node (node (lf 8117414155484147122316) (lf 1135017070347386952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325179) (lf 7305793433487435923464) (lf 17114325179) (lf 17114325179)) (node (lf 13208337187768711561254) (lf 130855172161606) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3195229) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150359765465805717532) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 130851414065166) (lf 7449731143) (lf 7449731143)) (lf 132507057873125)) (node (node (lf 14161191059) (lf 878288799225069596) (lf 14161191059) (lf 14161191059)) (node (lf 11363716797751741415444) (lf 1117015864165466152) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8255135771) (lf 8707908119275567382548) (lf 8255135771) (lf 8255135771)) (lf 2056403)) (node (node (lf 10404368998033204142098) (lf 900827139535339566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860061) (lf 9150620998433449492552) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778806307) (lf 127556503011396) (lf 6778806307) (lf 6778806307)) (lf 1139548161054703804)) (node (node (lf 122608365592731) (lf 125359359549540) (lf 122608365592731) (lf 122608365592731)) (node (lf 1630403) (lf 8781695088973470040072) (lf 1630403) (lf 1630403)) (lf 57731273498697) (lf 3326241))) (node (node (node (lf 10134610055) (lf 3506535) (lf 10134610055) (lf 10134610055)) (node (lf 828755251310133384) (lf 1008916278163341340) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5839167571) (lf 8781650056275731136526) (lf 5839167571) (lf 5839167571)) (lf 69826572574827)) (node (node (lf 99516071190675) (lf 1116978478823964700) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515671) (lf 1008922876306948140) (lf 1515671) (lf 1515671)) (node (lf 1567303803656110108) (lf 8117414153830718210074) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 16712114389)) (node (node (lf 4093878299) (lf 1080971125033140276) (lf 4093878299) (lf 4093878299)) (node (lf 139100906021045) (lf 5682227753418909384712) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328208785445) (lf 130856648556636) (lf 64328208785445) (lf 64328208785445)) (lf 8523849841)) (node (node (lf 1335331) (lf 1080990367493259366) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 7231862344203410636812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129453998121) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 8855247886883911794712) (lf 99517413499043) (lf 99517413499043)) (node (lf 128106595147973) (lf 8191345237617185357836) (lf 128106595147973) (lf 128106595147973)) (lf 136904835670185)) (node (node (lf 147336437276676) (lf 3408249) (lf 147336437276676) (lf 147336437276676)) (node (lf 33538124849165) (lf 1008905283181117470) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007206549) (lf 107762072190996) (lf 134705007206549) (lf 134705007206549)) (lf 140203773255855)) (node (node (lf 5838725143) (lf 878297596123529256) (lf 5838725143) (lf 5838725143)) (node (lf 12953526441) (lf 9150611980239078457396) (lf 12953526441) (lf 12953526441)) (node (lf 12913148743045081579550) (lf 8781713113267584204826) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 8255135803)) (node (node (lf 121506572230805) (lf 1035935129564659776) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592287) (lf 90169080578056) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 130855037943876) (lf 134705543946405) (lf 134705543946405)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 6641584557038233780252) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 8559982882616152113166) (lf 1695883) (lf 1695883)) (lf 1126030764565946594)) (node (node (lf 9530605704) (lf 837753102903230488) (lf 9530605704) (lf 9530605704)) (node (lf 131403384938639) (lf 1008908582387138600) (lf 131403384938639) (lf 131403384938639)) (node (lf 122060220809366) (lf 108861583835156) (lf 122060220809366) (lf 122060220809366)) (lf 132507192107241)) (node (node (lf 84122774184073) (lf 878307491996762156) (lf 84122774184073) (lf 84122774184073)) (node (lf 137451571470490) (lf 1117015865776078912) (lf 137451571470490) (lf 137451571470490)) (node (lf 8265145767599913156766) (lf 130852890460196) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8389369917)) (node (node (lf 2080595983) (lf 1026937276360065108) (lf 2080595983) (lf 2080595983)) (node (lf 1581121) (lf 108860778528776) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 129757136912476) (lf 131407277777063) (lf 131407277777063)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3342685) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 6862999529118679597084) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731087) (lf 8191237152325639897102) (lf 7449731087) (lf 7449731087)) (lf 130307900350637)) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 9150666016837537234984) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846135515) (lf 7305649328194964455450) (lf 16846135515) (lf 16846135515)) (lf 8389599349)) (node (node (lf 120407194837147) (lf 1080971124630487086) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221912093) (lf 1080990369439416422) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 120959567364166) (lf 15772475619) (lf 15772475619)) (lf 1139544861982818492)) (node (node (lf 999886538786652302) (lf 131956429316208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 55531042054213) (lf 8559928838321111941132) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243881) (lf 3375401))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 9150539909450900865052) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14295916691) (lf 6051225691885624573972) (lf 14295916691) (lf 14295916691)) (lf 69826572574767)) (node (node (lf 117110136283283) (lf 878294296917508126) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465954029718) (lf 9150422825756193669166) (lf 104465954029718) (lf 104465954029718)) (node (lf 123709890978005) (lf 8117450182627737239578) (lf 123709890978005) (lf 123709890978005)) (lf 16980549813)) (node (node (lf 51129237069845) (lf 878307492936286266) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472885) (lf 78074452492296) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304034852) (lf 129757942218856) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 8523751489)) (node (node (lf 15235063971) (lf 1117024662070427760) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489772093634) (lf 1146892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 136904835916005) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3359035) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1144052856904466556) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 130851279847436) (lf 1646665) (lf 1646665)) (lf 132506789404841)) (node (node (lf 9740205152083657170950) (lf 3285391) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342130966160048162) (lf 1135030261869674524) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1744981) (lf 84672327663636) (lf 1744981) (lf 1744981)) (lf 110621361578709332567638062)) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 9297996781644673400884) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 8707755000186771390490) (lf 139103322218709) (lf 139103322218709)) (lf 1693419988130267192)) (node (node (lf 4093878293) (lf 1035935129162006586) (lf 4093878293) (lf 4093878293)) (node (lf 139100905971885) (lf 81372987424776) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497681061) (lf 122058407919676) (lf 130307497681061) (lf 130307497681061)) (lf 1729451534465302640))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 1008911879848329240) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514207752328) (lf 8781695091172493295628) (lf 110514207752328) (lf 110514207752328)) (lf 1925227)) (node (node (lf 774704907278172292) (lf 3187075) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884133) (lf 1008922875367424030) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098995421161226388) (lf 127553281785876) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9372026984762097385646)) (node (node (lf 10671546515) (lf 954870334661230632) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 9298023806540972556346) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 122056797306916) (lf 140202833862871) (lf 140202833862871)) (lf 17114816747)) (node (node (lf 121506572181645) (lf 954873085252239432) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 120955406614536) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8707863109667572662340) (lf 1892455) (lf 1892455)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 6912598055) (lf 8412471988117571960860) (lf 6912598055) (lf 6912598055)) (node (lf 1925259) (lf 107761669537806) (lf 1925259) (lf 1925259)) (lf 62129722662957)) (node (node (lf 1204243) (lf 123158389784600) (lf 1204243) (lf 1204243)) (node (lf 130854635823246) (lf 8855337967672552390696) (lf 130854635823246) (lf 130854635823246)) (node (lf 6376104027) (lf 127553281785876) (lf 6376104027) (lf 6376104027)) (lf 16175169768)) (node (node (lf 101165338640520) (lf 1080971124496269356) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026781) (lf 9372026958916594040896) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101313244) (lf 127555966140476) (lf 15101313244) (lf 15101313244)) (lf 139105067180221)) (node (node (lf 6375596047) (lf 1144030866671910996) (lf 6375596047) (lf 6375596047)) (node (lf 106115624304824) (lf 122054918258696) (lf 106115624304824) (lf 106115624304824)) (node (lf 1071984270166999206) (lf 8560289170271767347292) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3195163))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 7379535384781250838556) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14966972559) (lf 120955809267726) (lf 14966972559) (lf 14966972559)) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 954870333855924252) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675520925860) (lf 1008905284120641580) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698569883) (lf 1261594) (lf 14698569883) (lf 14698569883)) (lf 8389566549)) (node (node (lf 8043492070650799079562) (lf 878307492533633076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 1144050659827368056) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162520133) (lf 1818718) (lf 59930162520133) (lf 59930162520133)) (lf 140203773386943)) (node (node (lf 4362330141) (lf 139653010251902) (lf 4362330141) (lf 4362330141)) (node (lf 125908377215173) (lf 8117234002149041668108) (lf 125908377215173) (lf 125908377215173)) (lf 62129454227529) (lf 3195179)))) (node (node (node (node (lf 548871) (lf 3195197) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 8412417942723020161048) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 107761535320076) (lf 7047028807) (lf 7047028807)) (lf 132506789388489)) (node (node (lf 13490135177) (lf 3359091) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 90169885884436) (lf 64327672045589) (lf 64327672045589)) (lf 140203907735783)) (node (node (lf 7822230220957885309074) (lf 1026927928028200990) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825541145) (lf 9298023803242437673012) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 129752707727386) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 136905574121656)) (node (node (lf 6241624093) (lf 1144021520219095098) (lf 6241624093) (lf 6241624093)) (node (lf 9298023808194401697964) (lf 84671522357256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307766132901) (lf 8781695117560772362300) (lf 130307766132901) (lf 130307766132901)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 1080987066072694808) (lf 125906229436549) (lf 125906229436549)) (node (lf 745551) (lf 81373390077966) (lf 745551) (lf 745551)) (lf 909419)) (node (node (lf 1216014783430770703) (lf 3359103) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 129754989961380) (lf 1080987066475347998) (lf 129754989961380) (lf 129754989961380)) (node (lf 1540282755446358038) (lf 8560136008302017871892) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 7584211053)) (node (node (lf 14429642887) (lf 1080971124227833896) (lf 14429642887) (lf 14429642887)) (node (lf 4094124059) (lf 1080987068354396218) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862815) (lf 107763145932836) (lf 140202833862815) (lf 140202833862815)) (lf 16846119099)) (node (node (lf 990878240020267148) (lf 1035937878545055816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 130851011411976) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 8781713136357328388164) (lf 61029808365639) (lf 61029808365639)) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 6862963500321660567580) (lf 11745419427) (lf 11745419427)) (node (lf 909391) (lf 122055320911886) (lf 909391) (lf 909391)) (lf 13429788193594314407980)) (node (node (lf 10109185061857406386195) (lf 1116999920173121560) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 64325524299797) (lf 8855392010868080934952) (lf 64325524299797) (lf 64325524299797)) (node (lf 8255168603) (lf 8560289130689348747284) (lf 8255168603) (lf 8255168603)) (lf 2007267)) (node (node (lf 50029859676187) (lf 878300895061114926) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860085) (lf 1008922878185996360) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843420) (lf 1605700) (lf 1843420) (lf 1843420)) (lf 139104664395965)) (node (node (lf 87421577519247) (lf 1117010368419266646) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 8560280116893024223240) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8781695136252470034526) (lf 1908841) (lf 1908841)) (lf 3178785))) (node (node (node (lf 10134560903) (lf 3359079) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 9150422815860589019164) (lf 128105521160357) (lf 128105521160357)) (node (lf 184725470298184) (lf 8560280120191559106574) (lf 184725470298184) (lf 184725470298184)) (lf 1135037413930598572)) (node (node (lf 83418980840616371656237074) (lf 1035935127148740636) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1396149973103722518) (lf 9297996777246626889772) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718605909) (lf 129752707727386) (lf 68725718605909) (lf 68725718605909)) (lf 7852433461)) (node (node (lf 1286173) (lf 123158390014004) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 9372063014101892137072) (lf 106115557187741) (lf 106115557187741)) (node (lf 57731139018789) (lf 122060555403356) (lf 57731139018789) (lf 57731139018789)) (lf 140203706269886)) (node (node (lf 158331687895064) (lf 1117018065000661092) (lf 158331687895064) (lf 158331687895064)) (node (lf 1026937276495052932) (lf 84671790792716) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 57731139051561) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 95119098552483) (lf 8855193843688383250456) (lf 95119098552483) (lf 95119098552483)) (node (lf 4899512329) (lf 122055186694156) (lf 4899512329) (lf 4899512329)) (lf 136905372803273)) (node (node (lf 1171595) (lf 3539315) (lf 1171595) (lf 1171595)) (node (lf 4094009357) (lf 1008898686111252510) (lf 4094009357) (lf 4094009357)) (node (lf 117112149942421) (lf 90169885884436) (lf 117112149942421) (lf 117112149942421)) (lf 131407411994799)) (node (node (lf 1237015) (lf 1135014319085289502) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1080987067951743028) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232471708) (lf 8707863086577828479002) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8389615723)) (node (node (lf 51131384569869) (lf 123158188351552) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 8781343808202534502408) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 122058944790596) (lf 134706081079493) (lf 134706081079493)) (lf 3514795))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 1008893188418813980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695939) (lf 6936669404126758780942) (lf 1695939) (lf 1695939)) (lf 16846266603)) (node (node (lf 7600842271574514024582) (lf 878294296514854936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7449600047) (lf 6862972514117985091624) (lf 7449600047) (lf 7449600047)) (node (lf 118211661586583) (lf 8117450179329202356244) (lf 118211661586583) (lf 118211661586583)) (lf 7584194665)) (node (node (lf 1677893641) (lf 878297596391964716) (lf 1677893641) (lf 1677893641)) (node (lf 104466222637210) (lf 8855337980866691924032) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202699579551) (lf 122056797306916) (lf 140202699579551) (lf 140202699579551)) (lf 68727732019261)) (node (node (lf 990895282651824268) (lf 1144024269602144328) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777123) (lf 8707863110767084290118) (lf 131407277777123) (lf 131407277777123)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3244381) (lf 13221601413) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 9297933718055750565916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 8560136005003482988558) (lf 5302181903) (lf 5302181903)) (lf 139104396091627)) (node (node (lf 14161207443) (lf 878294296783290396) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1135030262674980904) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608357357961242) (lf 8781695095570539806740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1859795)) (node (node (lf 10404369013426501156891) (lf 954870335063883822) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977645) (lf 9150666034429723279432) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913024035) (lf 129755526299716) (lf 6913024035) (lf 6913024035)) (lf 1139548161054572732)) (node (node (lf 122606218043535) (lf 126458871177318) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 78074720927756) (lf 1728707) (lf 1728707)) (lf 57731273498665) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3539303) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 8855337961075482624028) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6107619411) (lf 8707908115977032499214) (lf 6107619411) (lf 6107619411)) (lf 62129856929839)) (node (node (lf 117108257235091) (lf 1116999920441557020) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564839) (lf 1080987067414872108) (lf 1564839) (lf 1564839)) (node (lf 1567320846287716380) (lf 8560136011600552755226) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 16712114357)) (node (node (lf 6241361947) (lf 1116999922052169780) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021037) (lf 76974940848136) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280612) (lf 127558247841886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 8523849793)) (node (node (lf 303139) (lf 1117019164512288870) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 8117306059743079727116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500509225) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 9150395792063801491480) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 8560280119092047478796) (lf 110514274869385) (lf 110514274869385)) (lf 9150666052579048063144)) (node (node (lf 147337511018500) (lf 3449251) (lf 147337511018500) (lf 147337511018500)) (node (lf 59927477723173) (lf 9150395795362336374814) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470204565) (lf 108861583835156) (lf 134704470204565) (lf 134704470204565)) (lf 9372026984762366017742)) (node (node (lf 10268893331) (lf 878300894658461736) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 9371972909123995729972) (lf 12953526425) (lf 12953526425)) (node (lf 12913288357382577569822) (lf 107763145932836) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 17114833147)) (node (node (lf 103914386186381) (lf 1080971125838446656) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341807) (lf 8191093033839028895752) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 8191345268403510935620) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 3154452519) (lf 6862945485923151052828) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 8707556835206096961550) (lf 1794243) (lf 1794243)) (lf 1941613)) (node (node (lf 9530605704) (lf 878304192119652376) (lf 9530605704) (lf 9530605704)) (node (lf 131404458745999) (lf 8486340035802906968104) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211594469526) (lf 8117459186528457113620) (lf 118211594469526) (lf 118211594469526)) (lf 132507124990184)) (node (node (lf 101715094446217) (lf 900827139401121836) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451705688218) (lf 1135030264285593664) (lf 137451705688218) (lf 137451705688218)) (node (lf 9371954918371161194654) (lf 8781713118765142343716) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 68727329366077)) (node (node (lf 4228112411) (lf 1035944475614822484) (lf 4228112411) (lf 4228112411)) (node (lf 532541) (lf 8117459179931387346952) (lf 532541) (lf 532541)) (node (lf 128108608413863) (lf 130856648556636) (lf 128108608413863) (lf 128108608413863)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3162463) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 7084360458003596869660) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 8560172033800502018062) (lf 14966972615) (lf 14966972615)) (lf 139104127639725)) (node (node (lf 15944596496403) (lf 878304192388087836) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460773) (lf 6641611587432091074604) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853147) (lf 90170288537626) (lf 14832853147) (lf 14832853147)) (lf 8121131109)) (node (node (lf 120409073885339) (lf 1116999921649516590) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311917) (lf 1117024664016584816) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 122059079008326) (lf 15504007331) (lf 15504007331)) (lf 2089087)) (node (node (lf 999903581552459926) (lf 136354475368568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565910847266882) (lf 5682263784414951669772) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 66527500755017) (lf 3408169))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 3154485283) (lf 1026943870812586012) (lf 3154485283) (lf 3154485283)) (node (lf 14698602707) (lf 84672327663636) (lf 14698602707) (lf 14698602707)) (lf 61030076833839)) (node (node (lf 99516339658901) (lf 878296495940796446) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 1008922876441165870) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8191237158922709663770) (lf 139103322218715) (lf 139103322218715)) (lf 16443547861)) (node (node (lf 33537051025421) (lf 900827140340645946) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557073053) (lf 78074452492296) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132963) (lf 130857453863016) (lf 130307766132963) (lf 130307766132963)) (lf 8389599345)) (node (node (lf 15235080355) (lf 1135039060579942512) (lf 15235080355) (lf 15235080355)) (node (lf 7896134315035445444742) (lf 120955675049996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 128108608659657) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 6862891440528599253016) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 7231970430594467725324) (lf 4899528773) (lf 4899528773)) (lf 136904835915977)) (node (node (lf 9740205152083657170948) (lf 3309935) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342130966965370924) (lf 1144037461124431900) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 51132995625029) (lf 8117261028144852451348) (lf 51132995625029) (lf 51132995625029)) (lf 110621361578709332299202606)) (node (node (lf 117110136348821) (lf 900827138461597726) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543145) (lf 1008911881727377460) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 120956614574106) (lf 123709890928797) (lf 123709890928797)) (lf 16712106216)) (node (node (lf 6241361941) (lf 1080971125435793466) (lf 6241361941) (lf 6241361941)) (node (lf 139100905971869) (lf 8191020976244990836744) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 127555966140476) (lf 125909316706469) (lf 125909316706469)) (lf 1729451534465237056))) (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 125906229469349) (lf 8855301930079440338968) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044945627757707400) (lf 6051198666989325418510) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449976939)) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 1008923974879068190) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 129752305074196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9372022478413690945710)) (node (node (lf 14429642899) (lf 123158389915688) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 8486403096093294919738) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025162911) (lf 129753378816036) (lf 123710025162911) (lf 123710025162911)) (lf 17114816731)) (node (node (lf 121508719730837) (lf 963880284506996808) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575611) (lf 122054918258696) (lf 12953575611) (lf 12953575611)) (node (lf 57731273482311) (lf 8781650085962545086532) (lf 57731273482311) (lf 57731273482311)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 11342766243) (lf 8855193845887406506012) (lf 11342766243) (lf 11342766243)) (node (lf 1053962173398139018) (lf 108861181181966) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 68726792429613)) (node (node (lf 1812111379) (lf 1026927927625547800) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 9150485872852442087464) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 129752305074196) (lf 6241869907) (lf 6241869907)) (lf 958563)) (node (node (lf 101165338624136) (lf 1116999921515298860) (lf 101165338624136) (lf 101165338624136)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101313244) (lf 129754989428796) (lf 15101313244) (lf 15101313244)) (lf 139105067049149)) (node (node (lf 52228882915343) (lf 123159665205334) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953567420) (lf 127552476479496) (lf 12953567420) (lf 12953567420)) (node (lf 1044962122311188646) (lf 8707908158857985982556) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3244315))) (node (node (node (lf 1543626759) (lf 3375461) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 1008908581581832220) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714383) (lf 122055320911886) (lf 16040714383) (lf 16040714383)) (lf 1135039063399416036)) (node (node (lf 46732801187861) (lf 963877533110681628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925844) (lf 9297969755648862617644) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16846119067) (lf 120956614574106) (lf 16846119067) (lf 16846119067)) (lf 8389566517)) (node (node (lf 8043618172539944263818) (lf 900827139937992756) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 95507501207548606221221916) (lf 1144052858850623612) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 55531981545509) (lf 1900648) (lf 55531981545509) (lf 55531981545509)) (lf 140204511707358)) (node (node (lf 4362330137) (lf 139653010710654) (lf 4362330137) (lf 4362330137)) (node (lf 954873085387358340) (lf 8559955859918876213260) (lf 954873085387358340) (lf 954873085387358340)) (lf 62129454227497) (lf 3309867)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 9150287705672744402968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528713) (lf 8191237151226128269324) (lf 4899528713) (lf 4899528713)) (lf 132506789388457)) (node (node (lf 13490266249) (lf 3391859) (lf 13490266249) (lf 13490266249)) (node (lf 4094009381) (lf 8855473069064303984668) (lf 4094009381) (lf 4094009381)) (node (lf 12544308438262509879316) (lf 6936714443421567451156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 132507192058031)) (node (node (lf 7822230218758660702340) (lf 1035935127282958366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 8486403092794760036404) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 130852219371546) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 16712007864)) (node (node (lf 33537050976269) (lf 900827140743299136) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401697948) (lf 7305604282303086018568) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705812644037) (lf 108864805060676) (lf 134705812644037) (lf 134705812644037)) (lf 3219847))) (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 9298239960631389061144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876623) (lf 8117234003248553295886) (lf 876623) (lf 876623)) (lf 1007723)) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 129754989961356) (lf 1117015863494377502) (lf 129754989961356) (lf 129754989961356)) (node (lf 1540278906820018198) (lf 8781496937186935144468) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 7584211053)) (node (node (lf 7895918115861830975622) (lf 1116999921246863400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091610) (lf 1117015865373425722) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202699612375) (lf 8560181053094384680996) (lf 140202699612375) (lf 140202699612375)) (lf 9372081034554964132026)) (node (node (lf 990895282651873428) (lf 1080973874818842696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819325103) (lf 103363220307976) (lf 12819325103) (lf 12819325103)) (node (lf 13208364209916567371846) (lf 120959567364166) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 7084324429206577840156) (lf 15503515811) (lf 15503515811)) (node (lf 647183) (lf 127552879132686) (lf 647183) (lf 647183)) (lf 13429788191944845590572)) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966136868) (lf 1026943871617892392) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6376087579) (lf 8707863083279293595668) (lf 6376087579) (lf 6376087579)) (lf 2007251)) (node (node (lf 50031738724379) (lf 878304193596047406) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064438813) (lf 1135030264822464584) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040483) (lf 120959433146436) (lf 6913040483) (lf 6913040483)) (lf 139104127525053)) (node (node (lf 105014032031887) (lf 1135024766928781398) (lf 105014032031887) (lf 105014032031887)) (node (lf 581699) (lf 8781641045777941495816) (lf 581699) (lf 581699)) (node (lf 62129454243941) (lf 8781713150650979549278) (lf 62129454243941) (lf 62129454243941)) (lf 3211553))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 7379562406379015110684) (lf 128104447385737) (lf 128104447385737)) (node (lf 22549495886) (lf 8707854072781503954958) (lf 22549495886) (lf 22549495886)) (lf 1135039063399366828)) (node (node (lf 83418980840616371454885892) (lf 1080949681804935196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564857) (lf 1008911881190506540) (lf 1564857) (lf 1564857)) (node (lf 68725718556701) (lf 130852219371546) (lf 68725718556701) (lf 68725718556701)) (lf 16980582645)) (node (node (lf 1946378261) (lf 1026927929504596020) (lf 1946378261) (lf 1946378261)) (node (lf 139101174472891) (lf 9372081028500401651824) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 127558113624156) (lf 64328745918533) (lf 64328745918533)) (lf 1148555359906676926)) (node (node (lf 158333969612828) (lf 1135032463510175844) (lf 158333969612828) (lf 158333969612828)) (node (lf 1630279) (lf 8117261023746805940236) (lf 1630279) (lf 1630279)) (lf 66528037642313) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 99517145063587) (lf 6862999526919656341528) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729259970569) (lf 129751768203276) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803241)) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 7315365933) (lf 8412490003615593103390) (lf 7315365933) (lf 7315365933)) (node (lf 134705007206597) (lf 8117306064141126238228) (lf 134705007206597) (lf 134705007206597)) (lf 140203773485231)) (node (node (lf 2080579607) (lf 1144021518340046878) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 1117015864970772532) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 8707908122574102265882) (lf 1826911) (lf 1826911)) (lf 8389615707)) (node (node (lf 86322065875085) (lf 123158390112320) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 90169080578056) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 127556503011396) (lf 134706081079461) (lf 134706081079461)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 9150296715071022415900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 84671925010446) (lf 1794255) (lf 1794255)) (lf 16040943843)) (node (node (lf 9597722761) (lf 878297595049787416) (lf 9597722761) (lf 9597722761)) (node (lf 7449468943) (lf 8855247895680004816936) (lf 7449468943) (lf 7449468943)) (node (lf 122609976533143) (lf 8191237155624174780436) (lf 122609976533143) (lf 122609976533143)) (lf 925805)) (node (node (lf 3825410057) (lf 878300894926897196) (lf 3825410057) (lf 3825410057)) (node (lf 137451705696443) (lf 1026943873228505152) (lf 137451705696443) (lf 137451705696443)) (node (lf 140202699514015) (lf 127554355527716) (lf 140202699514015) (lf 140202699514015)) (lf 8389501021)) (node (node (lf 1302559) (lf 963886881576763476) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 8560172030501967134728) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 8707908146763358076998) (lf 128108608643271) (lf 128108608643271)) (lf 3391763))) (node (node (node (lf 11074183301) (lf 3277149) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 9371720694350722990108) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 107761669537806) (lf 7449862223) (lf 7449862223)) (lf 132507057873069)) (node (node (lf 14161240211) (lf 878296495806578716) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 8855473075661373751336) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967087323) (lf 8781713109969049321492) (lf 14967087323) (lf 14967087323)) (lf 137455329886418)) (node (node (lf 10404369013426366930962) (lf 123158389964846) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 1026943874570682452) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 130855037943876) (lf 15504023779) (lf 15504023779)) (lf 1139548160517701820)) (node (node (lf 122608365592719) (lf 131956428857456) (lf 122608365592719) (lf 122608365592719)) (node (lf 1859779) (lf 78074720927756) (lf 1859779) (lf 1859779)) (lf 66528037642343) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 9150485866255372320796) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 8781695092272004923406) (lf 14430150867) (lf 14430150867)) (lf 69826572574823)) (node (node (lf 99516339626131) (lf 1135014318951071772) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564823) (lf 1135030262943416364) (lf 1564823) (lf 1564823)) (node (lf 12839492372788973043740) (lf 8781496940485470027802) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980549861)) (node (node (lf 15944730714125) (lf 1135014320561684532) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557138605) (lf 76974940848136) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598382910851810972958756) (lf 129757271130206) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 8523817073)) (node (node (lf 319523) (lf 1135033563021803622) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 107761535320076) (lf 127008023060679) (lf 127008023060679)) (lf 108807456308923179341512744) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1008908581313396760) (lf 125906229436579) (lf 125906229436579)) (node (lf 128106595147913) (lf 8707854071681992327180) (lf 128106595147913) (lf 128106595147913)) (lf 9150634525732254580904)) (node (node (lf 147337511141389) (lf 3473785) (lf 147337511141389) (lf 147337511141389)) (node (lf 59926403915789) (lf 1008908581716049950) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364932) (lf 1212436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372026984762366017710)) (node (node (lf 10671562903) (lf 878304193193394216) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 8855473082258443518004) (lf 16711688377) (lf 16711688377)) (node (lf 12913288357382309134366) (lf 108862657576996) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 16980599019)) (node (node (lf 121506572230797) (lf 1116999922857476160) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 8707601867903835865096) (lf 4228341791) (lf 4228341791)) (node (lf 9003074085041039229092) (lf 8560280149878373056580) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 7084306414808068325404) (lf 6912548903) (lf 6912548903)) (node (lf 1925315) (lf 90169483231246) (lf 1925315) (lf 1925315)) (lf 68727060930667)) (node (node (lf 1163404) (lf 878307490654584856) (lf 1163404) (lf 1163404)) (node (lf 104465350049934) (lf 1008911880922071080) (lf 104465350049934) (lf 104465350049934)) (node (lf 122060220711062) (lf 8560181044298291658772) (lf 122060220711062) (lf 122060220711062)) (lf 132507124990184)) (node (node (lf 828746454143238280) (lf 954870334929666092) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 1144037463540351040) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161129118) (lf 107764756545596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 68726792364093)) (node (node (lf 6375596059) (lf 1080980471888609364) (lf 6375596059) (lf 6375596059)) (node (lf 532537) (lf 8191246156226359771144) (lf 532537) (lf 532537)) (node (lf 131407143526599) (lf 127558247841886) (lf 131407143526599) (lf 131407143526599)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3211615) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 1008905283046899740) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040714439) (lf 8707745986390446866446) (lf 16040714439) (lf 16040714439)) (lf 139104396091621)) (node (node (lf 46730922074131) (lf 864776899690758172) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460757) (lf 9297942734051098345516) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967070931) (lf 103364428267546) (lf 14967070931) (lf 14967070931)) (lf 8121131093)) (node (node (lf 102815008776339) (lf 1135014320159031342) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311901) (lf 1135039062526099568) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442787) (lf 127556637229126) (lf 15772442787) (lf 15772442787)) (lf 8523735135)) (node (node (lf 999903581552459918) (lf 136354475827320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953868501719538221060) (lf 81373255860236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66527500754985) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3260781) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959808045) (lf 1035951070067343388) (lf 3959808045) (lf 3959808045)) (node (lf 14430134419) (lf 6936669407425293664276) (lf 14430134419) (lf 14430134419)) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 878297595452440606) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362543157) (lf 1080987067549089838) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 8560172040397571784730) (lf 139103053766869) (lf 139103053766869)) (lf 16443547829)) (node (node (lf 51129237069837) (lf 954870335869190202) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 6051198663690790535176) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474425541) (lf 130857722298476) (lf 128108474425541) (lf 128108474425541)) (lf 8389599297)) (node (node (lf 124255955353763) (lf 1144046259834699888) (lf 124255955353763) (lf 124255955353763)) (node (lf 8486430125394151096454) (lf 122055186694156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608659625) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p28470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac08748539ce2214a79bc4930dad3cd6026826f04710f9e1e883e69e673ccc5f5817518153cce0b8818b19e53cc63cd87a3914e1e8a797c22504ed3cb61ea84469dd70f4402d83e8910b025c775485790ae221440c4f2b8e4e1daa794c73f0c993c9e17782c09e4b0ec419c4f23831205cc0c68bee9e430f5425e4f1f85e20b0278ec4770dad223e44786c89e3701440cb80d102213c6601082329e2f008c2234f1589e63c4e77b883290f721ec45388328f731e6c043c8a70f7102160438001010921f6712856910f93c3e1e88f0f0a193c4624b84911e0d3c3e24b84911e113c360638156908f2274423424984920b020f5c1eb0f871f0c45287cc9e1707c441d87d3901e1f4a784c4471e0f18e431b86d69deb025477a4f05818e03a2781c02d088d3c06098810a9dff1c8c19b4efd87ae1b5a406c8a710193bee18e83c09df304f417d47ab901e1eaa3e8c8850fa13bde45388529deb02d4779c06b01853bc60c684f49ddf0f4402a859307d13bb604b80d10eb53bae06884e302c93ba601a809c9dcf00d404147c9910a1f22772c04f01213b8e038841d07fd3b8615f86a69dbf193442cc88110b13b762dc841b07fd3b6e398864c9d3f20ec42d846b085a13ca6f3c0411d3d009601280190149091e1e98de705f60ffc200824708761174018847f097509c6138813d01213b6602c849907cd3b5e01e818301353b5611f8dd29103218444045418642051229ec541086e14f2769c439088214ea768c6910d16111a767c1270975398e1d98e6286e30dc417382e5066a015c10d80d10061277607e831705cd077e0ef89dc905f20bc2194ecd902a20ca765c0411d930274763c46b1d8b1eac407883a9d870ec419a4ec186321c2a75fc14b19cd1e7644b879c8e1f0c7c30a870e9d7b0afc129869c9d77229c43d4eb9864a383275bc6171c693ad61d6831f07913ace0c58ce69d63052c1974eaf812602fa756c097012a22be17982ef03b122b645788ac9d57024c754c095017d3a9e26781c702a53a9617b83c8902b229c40a487d90fa0f8274fce9f01353a8e30d8e3c9d4311dc25e4e9f87be3a763d5880f10391fce44e87f29d3703941684805915e201274cc60504953a5e6af84071aa5092e12585c69d2b15f436b49e193c20b4272fc3231cbd3a2630987089ce70c147394e8186461bbc30b870893af0edc350499593ba26543c189d69cef1bdc73b49e593ca2772421c6df1bd61c1474488429bfb09841768dfd0fb5279674089e49d2706546564e9183262fba477c71d0ecd20f6455883c91bf237c3c188ee9d1f0dec1898e8d8df60b9a745c0970126009400b810b021e0e1c0d847f985da1c143fc8e89915e226273fc30f1cfd1f7e44587de9d0f1ca419e4e858cc61d5a741c6f70ea93a063bc89949cff099473ec7051cf71f7c445889e9cf30c4c1734c7f82e231fa73bc65f0ea539d618786e1040a39ce38282cf13c31fc444d41df93c21dfc4ca41db83b60bdc0ef4e71914e1f3a737cc7f02fe32aa736c6fb0ea939ae1d683c89cd32124438c88b10e1399e3788e6505e21c22446c6f506321c223cbc797111a1b223dfce510f7d39962ab85c68fe322ac3f84e638e521daa730c7970ff20bb2436c8af10d9381e7038dea9cbf1bbc3844e5d8e3a1b5a72dc6ff05d11f0611785a28f2b1e543e04e598e521b5a72bc2910526300a5f8cd2705322fc272ac20704c1394e43688af0fb539464578842858b1c743b442c385860bd41624e4f83f209523ddc8850f75393623b84a48eb713740b247578eb61b2c3ab4e4b8246392623b84ba9c8f1bdc3ac86d10b3d2db637c87588797093c2ae85c4828f1b2c36984a28283051c1798140878f0f2c17783c696d72cfc5b0878316c92d065a08b6b0eea2db2722c6fd0b39390e1d6876a90ef0c8413c47938f2621da43ec87d102f225c40b4e41863e1c3a71fc05507d11fae15c82ed0fd622743fe43ff87a60ffa71ec3230e1d17262e482f70ed938ee345844708fa14bc39384a989760bdc3b544a189421b3c2544e398d961b4c24f47ed91161fb271bc1230289172625d86d30ecd09ee12585c884ef09dc178827a9c6b0c8c3864e33820a1292718c3250e1d38be192870c9c5b094c715c5570b8938a637887069c4f04ac29a83b909761b4c3b54e0f8822383a3f1c8a50fc51f961e6856900760f823c7c78f0fca0a12712c5690c95388e18983c48f4f1e9c710c88510ad387e1e68571008e0f8270ec6311c3a00bc00d81ff0b8e166434e83ed0cce1c9c37c84790dad3876127824d0d41386e01c825d01051f9e3c987e69c3318c4223479187c21e4440b4e17808e0f341f082131c2b206c3ebc8610fad384e45387e49bdf37bc3f24e1189c6111a707c06501053836377870a9c170c741e44e09895a381e36488451c0b22ac44747918f221e9404e481f914a207a701c6290c9538061678dff85da1fbc6fec8af0ff137ee09a81ec9bf31f8c45287a09bef01a40554df587721c746f447ad914a1eb26f9c8a50f8537c63e28def914e1eba6f6c56b0c9537ae23984ac9bd314b43b54de784960bea6f2c3b30679378e1d987290671378623380b49bbf0c740a24ddd8d32376e12985ca9bb3092c2e24dd78b9e153c2ba4dd5824612ea57dc39707322bea6e9c54f0b61088e10a82230061287617f83091439) (ReplayFast.packedGroup 6 0x1faa7ddc4531f7540fe27084df203d40f640188a2a07709340ff4f3780d211540544f0180760f7c7808080898f1324263803b08160fcc04081191e6d3c062428f009e6f0f7c1f083f307ea12242a78e088937126c79b4f6f81a23c6c7b780a4a07308ac17250378c522002127c557049e08740ff4fcd88423f3281ac45f1e1140ce31482849fbf05a47ef8164a0631cdc27c502f856e37da816c2f9058140ae81580ea8a1f144428786f90e3e1b5a815c009010140a60638ffaa04f1ca4812c3b30ed1408e1d881689f3f01147cf502189ce139480fc5830b2a1b5a80ec065006e104476e8f851fa9406e7b48def1bed1576127855d03fd406620e8ed8a02f130c3fe5015825612fa809c6f70b3d404622b87fca01f0f6c4cc500d85760af417d449389263f1a805c1d52013075c17d5007890a3e42802c19b200703440b45001888e05a439583369fff034c25984829ffb087c0184ffb837e133c0a940758c5a0a12039c07300ea0bea76ec4531db93cee0e78f3a9ff321044144ff79f8e111a41fc4730a9e123c2ba8861107d12b623984ad091e20f442247c38f8607b23d9c4cb03761ecc0a94ff5804208d27f9ce610fb609926fcc62905320a246fc809e9fe3153429d4fef9bde02b27e7c3d31f9d3fb609d82fa9fd701ec17d4fe788b23f9a7f4c0c701d53f9e0e280a89fcb1d2424d85129fc718c4708c0971c213f8628981691fbf0ec477f4fdd8b3238ca7edc25d1c1d3f6618b81449faf017c0404fc99f92026a7eac13501013dee2b18f7a912b117c44a4fd38b1638fa7e8c2a700a602927e7c6311ead3a7674e8f4a9d831bd47604fcd8b163d727e5c1090e02042a792c7231e493f2674e83e09f8f18d47e2c6330dad3f0e084810b0e020b927e0c3f5056216943504f698c5a07d47b44fbf9e721b5c31a84469f7b18b43fe4fbb8c5a20027dcc3d1088d3ede36186689f6b1b5425d48b18c62117c35d88b0838f11640e34fb381a6120a7d8c02b0465044e2cc8eea821b044c00c810c9e633ba47988ee69f5f160c2ca83e51e72144c32cc659088d3eb627286d69f5721bc42785749f53199c796c7490e863ce479686d69f4f0ebc77f41c7838e02a27d2c4091f41224e3d487a10fce1eb44494fa3883a16647ae4fa18ada0f827cfc48b07bd3e7639886669f37016c2cc83ec8edf0ecc394876e9d2b162474a4f999bf20a127cbc73109ed3e562b186689f2718c435d86689f2313142794f8f896e04ba3d5c7ab01353e362b6841707c13e2e10383e09f13165433686f907d93e1e37c87549f0b207c3cc4f838cda142c1f64f81818e05ec0a94f7f824a04a40184f7d8f5a02a23d9c7c90f6602a27bdc7310c9d3de60fa82849c23118c7084f7787ce3dd637e859e9ee712141f64f719eb60f827b7c10b0dfe08ac18b82e48b0307ec2c04f6d87ca043a3b2c76505f53dae42e886e9ed30adc1424f6788c201dc15880b49ecb07e40184f63892a1b5a7b0c05907d93d7e21884f48b37161c2cd86d69e97122c1f14f459be6132c7a281529e8f37cc26581571e8b00443fe4f0d89963c3276ec5ab07e920961fa8683110e2092739c0d102c938ee01a809a9c67016424c83ec9c3b106c76c48b18b721a82455c45f07f916062c085b50ac1229e23080770169229604683fc913b1ca41d98336912f002405448958b720ffa407c077101d224e055800b0509224621b8e1c911f1a4471d488b88923d2a435c4491e8d21a62248f4490cb1b847394791879a1e42138c04b04e120463808e3287bf0f341ef43e3879a0f8a1eec3cd07b90f861e683e087eb0f3c1fa43f3879e0fca407c45f1db91f8640887e08f6f22743db47e9901e1fa23ecc80f0fb11f2e40787ca8f7b203c3de47b5901e1ed2400c8a71001004e45380128fab229c3ea44d590ca1352425c86510952106432884090c3222c435485d9156223a066c8ab0199213e4558868900f22ac403482d90c222c2411c89710451ff645287fc8f1722943c5482b914a2172364c8950d9120a644986c8904f224436444d5909e1352219c82b0865200641484328fff20b421947fd904e10ca176c80105d91fee3ff82ec8f6f1ff4176478d8ff60bb2066c7b70199004e3c680128f171e2c0094df788aa37da7aec04f07d13b3e23f8ece9d130c8c7444e678bf6399a3adc0970eb5059e04b816682c7025c0b14169812e05a20b5c09702d51f9620b87e488070f4c20143fb87a60fea6f0c0951bc102d604a80b4943b0c2c50e4165812e0592241c3d50905029604980a488030f4c20043fd87a60ff22b0c3d70ac10fb61e883ec87d70f441f543e987a20fa27acc3d11eb13b661e88ed89c7f0f4471f4f5b902a1e6a7acc05b092e166c1f64f5788be111a79cc4db1e71221e43088869eab15fc2c786d69ea70f4421483e89bfb1d7c342482180d20f3c3cd87af1042020404180a901560fcc08c83a3047a37f23c8c041053e15c43c84f5180da01bc17d4f4f8c4e1a126fecee701020c346fe4e539ca609827a6c40700823d242364f4b806a3d2a3cfc80f0f3d3d2e7a28f4990661e8c04d4f47881a11b27a2c40f08d93d0e37b87529e8310b479fc73f09e93cf60328ee69c0b0bb43648e050ff508e613682fa846308e400d82309e77073417d4f3989b21b5a42cc8590c9d200e176881110051f1645387c49ce3)) (q (ReplayFast.packedGroup 6 0x1cec3c351878316027a8c2c04d05aa09ac11750a3a14621aa8c1c1a922f546060cf80a48e9b1d3436b517b80a645ea8bfc43f0d4d45f60e780d1200145ee15180a49bf7061c6fd5179a0e211c279ec065081e3cf2139c2f904e53cf679e88688d0f07fc018468180ee20e4343888708621a027a3c0691db92036196862d1e8d0d9e06380870f8a2034074815103ce0d9a8bbcf1309e945d621f8030a0d741ac234406780ce07040544fdb9f96127c0854f19802a3c62010c02107960ffa444c0391fb51fa634187e9111145ce03883fea2e3155c2e14f85889e017c2368f3da0e2020a707c40f10d241c479e441180ca10447078f851db945be196818102ad0b8e18a82e2a2db0b6c117516b8332412a8b4c26703f208ba8b3c0cf0276043a8b2c5970b0a1b5a8b1d0d921a91a1e23088391062221c415851d0a3206dc25580b508060ac42d28686a2c3112c237515f809e0faa8aec39f100516ce2a785b2a2b70dfc3ab515988ce01dc2df83fea0b700ec4198831106a205440f879d20b60f828abc44d0d5e11ba781c09709ce0ccc7815155889a11b28a9c41321f6442a7e0c58d054e3e4a3ffc0690f5a207c7e080aa85bb08cc11881fb05ba1b5a219c629052e0cb421987ff0f921f9c0ab800f21ad4546265817502a53cfe0c684c51e7d453e43d864aa29b00ec20a83dea29710847ae41f783ee374a8a4c4410caa144a8a3c06507e9451642b84f0a28704ac25d485b8b1a19ba3d5c4f50f56216a8a0c6f9094544fe875809ea08341041444feb80f23faa89ec03d01363b1487b4d47877a351a89dc08b064204fa89cc8a30e0944de35c8470a26b02340a0513394ce29c41a08a5ea26301541f6507fa0fe0202897c02b0036043a738c0571ce208da896ce7d04c10abe05182aea25717a4382448f88e6123a894c33702d1449e41b846a9eaf0f4c7ab4e058a9e3812892d0710109448e03b846107f9448609184bca23f0bdc1778144a23b0ff422e854a9e073c0c0b4511b882a11aa7fac0151fe9415601582349e1b013c1f64af188aa3c32576c44f08d52ba628286f90ea12b8e2968ae187721db256cc0bf078e1534527c1a90149040e25e9055097503d608180f5006129360fc843d08860134037803086c3166c1adc05b07d90d3e1ad8361069e2c02525ca4d158e292c1a08a4e958f29341a2834b15c52b0e56c8ac70bae2b0a526ca4d15c20d5c5744ae7a2362bc4573834115d9446e88d8ae9069a2b8a88dc34706b22b8288cc40f082a363a7b8c03b1ee24452880c1052201445e1f88db08243048408e8030a22b105401d8080a227010404e5111889e02aa887c7c9106d44363d1883308d9442e2b4841307c144262be8f38a20f20543f24fc980823f22882c1270061440e2df8402a2031c0417450ff889e02b287ec413081a10645d950fb9d9a11b287cc04507bd2d4e52f8a67069a2a1256cc5f10bb62d4a2ecc5d90bde17cc56c50f7889211b287ac05f010543ce02b81089d4f103c5e34df19be23a9a2fec5fd1cc943c6313844d0ff943be238864b080a158c1f5451f836e12ac28f50ed912e054a875c7a709e543a685d840721cf20cc40a8f9ea1cb13142258800a1c701a41fa50e180824202786c06907e513de78680ef069a13da7c0c4cb1f01437e42b84f68f971f2c42d50dd87be436e42b84f2a1b33b1423750d78c520a2286ac03d0322026a869c06507e5434676683dea19f05fc866c0410135432e11f85d504c5432611782330c162232863c76d0ece0bbc365870aa18b094c2e250c380fe17d473f50c189c6059a126c031049a0bea390c71f0e42111a85fc5d11ba542f600a8021046d225620f8071112942ee203846aa1731b8438250b786f20f1285ac6e506120d6474d42c5876e1a4c16244a98d961b3c29284a8a1671a343b649dd870e2772858c44f08da41cc05550af8c6219aa856c71d0ed542ae26284f4a153135c2318446a0db016c83650a7807e0a7c04e50a5889a1ac423650a3a0e637da850c0651dba1ac484fd06510d142760c5909b9e9211aa142c4391da614e41dc876883ef07dc1228284a13318c433344c780ca13142635097859e098484ac7df0fe9408e8118e72a11b09848468574a12720cc23550919fc20592847c4410cd1423642787dca11701440d280a49fab00dc7ea5089893a3d8a843c4e3210b065c73950839d8e00d4840c18b013541fe838846aa0fb13740b4414f9c261e8c31482991002027c04e814f000a0a227e2c66f0cd21c7c7e2507b8b1638ca83cc58b1f2541de31a8633092e124436b4f7d9efa20c2839c7b5107541ae3fe88308fb30a4c3ec4883a0d641ca3ecc6b50c5215ac32590690fb2220a83ac6b520e700e47ed886b20e31e7c41d506f80260336066878ca0b7416c1fa506d8b323d4a835c79b0f321f5440f820f0b9e0fd2834c1f5041d419e2728482a0cb208c41a50639e2613e2830c881107211b282fcec5013941762658800a0b71754707505987a615642ab803108020ffc22e8ecea0af1174725503587a640d282ac45d07fd414e18b8142a0a3138c0f0504f84560432826c6310d4520be3da882ea09707444425049886e02cc7394f6f80aa3dba81cc6ff207120761f0881b103a1f5c3cf820f0016020a823c4291c7d411619b872b088d410e2b18e3e9c2b38541075041873a) (ReplayFast.packedGroup 6 0x20d43ce8831103e112479e911521a6451c0998deb1cd23b5271bcecf0222042c18b8e36a557422c94f8edb851a3b6a954c1fb0ac14a9e09a808504ae014c052823102da0b1c91f52a5865a05cc5314f6b88ea3daa951c38502213fe62398ff9091d3d060c68f40a5431d8c397529f834a144a7b3c05305464a7a0f7cf6703dd4a7e0d182db022200ac11b40df81be1e2a801c19720053eae2a78fab0b614a7642e886f1da94a6e92e80c2a1e721b444c870490832104439500990da219a09ec13d21e516ee8068de10b7640221c1c38304694a6626590f0a05b0bdc816481b903622043285297a1f6387a94ac833102a4a4e70f8d20a52315c4690528f8892112c6ae528d808a454a945c0471f414a26025813b019e042a943c26b04ce0bea942c19902d14a0e4258deaa1e70b6487952818276033c097415f824a057a7a7c75d1e9d3de631482931ef13b367668e1ea4ff1ad43578d7ca4fb1ad46b3527b875e0b02936c04d04d649b27b3c1b71ecd49e6015822e83af075c93bc2bd114d49d639c864ca4e73b3c0184fe1899649ca479cf1b032e137484588f31fc149ce0ba84f2a4e3132c23790f1106109a615190d4847309a411c4f4588de3d14418526f9066455a727c19f09ba144a2ddc5bb1c9d49b616c822e8a3706fc267851a9dbf3cfc39f8edea4d705cc2194807865e1e36403878ca4cb061c932526981a2065c085526781a20664879526589163e42931c19f09ba059a910c4e32441498616d8142a4bf497492f45918b221b5a92fc4151745143e2878446a4bb02dc5fd525b880e36c20afc3b102be077292cc1971ec9495e8a79160a4ab104c5e3517d89ba45f2802c4dd2009494e1de81eea4a3060c7fec1710316321a116c22d1ff93ec600c8fb098ff06240c18c7ea49f06d491081b0a49b07446f0801f02d5492e220866aa49319bc8a4866ca1b7122c86d8f9ea48f11dc24f4d2f852234ba922d05f08d92b1e2b681f5158d01d60fa8074a487062c7c85241899e1ff2808c4c50c5a404291fc1351faa00240744155899e06fc0aa523d824a047c879523b880e11b291cc40721ed48de03e80c2a46b03440cc805705b60442919c4e71f5948c61ef922f9d9a11c2916c4410cd948ae4199160a2fb0254776819b22f9436686c809aa45310ac1ff5227803a00bc117522588ca02d2911c2d504614886068816aa43f10e4336521d8dfe0b9290dc6cb0da2168290cc54b0a21485e09582faa42b15b48fd4dfd88ae37f2909c041080e47fc87b521187c23b348f2520f823e050a8b7c5630e6219ba70ac2db046137660938dd8958f011c70a480d830220323d9c1750f650d3e1a78ac6a177112485d4f71882a3dc2850c41921413dbe7b79130a257132c8b742839c520a0a753c6dd22552b0e2068ea68bb3176456150b7862642da7d2c0471f493e3601c8f8c9f1f01e47c74f4b808a3d2a33cc5cf0cf1459e0259166a36b0c148da5169809a45a2871c45521c5440e22f9102a1730c1485c4ed58baa3b5273cc3791cf1483602a83e6a2030c5c88049dd8df62772750c1231d41160631b85809d131bc4744520b887219aa904c62d0511481e2099205a3fe11b2901c78b0f32020a900c4dd1ead47fe76683e088b70adc0e2845aa3fb0c4c1e451fb88260f8476690a4a2db104c85244ed89da19227edc67b0a39376609184b51fb5275e4eb869c8bff155c2ff8dd8a1ab015c8b64e9d80823a7486a51538d6a454a6f3c3cd1bcd47e602a80a4a3ef04d40744eed83363bb28fac41d1eb944560329114a1cf439c23551f38892103c8a351f189ba068428951ef864a1c2a8f6c46f1d8a461a8f5d1e5221e40a28f4c45d088d479e2038e1e89fb13f422351e5889611aa8f1c4471dfb0f5477e4fe1834a034426e8fe1210940a60b79028a3c3065c0688f00a3bf0a9c33651dd885a11aa8edc4150076122c09a81871d3e1e7c3de902aa3b3065c8254fe982de3fa28ebd14f10d11f6601c87d8a3ab17342144f098de61c1a107c00b041d13ee1e8849109f63c228e9c44d0d5e11b2775c5931dd511461e784c508a21ff28e8c6a10d3e0ee431c8de88fb309743ec4f5380b23d4a8e7c1070461473627991278896388489351cb809e10741f351c984ba106401c8f849c2b38541f051c780a202928e2c4c5202121f61e6887ca387103476e46ab8c4e1aac3254fa78d6a21aa352c3751f4d1a7e35284390d3d3d9606881629e670f4c03d8f648d37048c0a146978d2e1a6c2234f239e463cca33cc2450cf2374a8e0c20b059d3af6222843b012a3af416151bf900a1fba8dec07f04c946ee11e8260a3731b9c16851b78c2e38f28dac6e1059d46ce37d82e4a3630c7c70651af8a1215328d6c6ef0e0d46ae38c832ea3530edc3b651a7871e46961d7833c9fdf0ebc3514283804e005c7608e3d0469055e3f18df3050e0a0c218800f02ad116e22d8fef1ed1468e16d8291053234e21f1c5130ac612141f151a185b606b2684c1c51a11467e14a8d42a33b35348cdc4131acd46661528d20a32f0c64173519586321bd417247ff88aa1ffa479c3850a25237e46f88f29cf31c040838e789d6705c4759519382e2060c6425191852234ca633c1bb037e319a8c7c74f0cd5385e0fa8e1697db05ec5f6512187a60f54890518d85ee12ea431c7b510c5462e1be83c6a313))) (q (q (ReplayFast.packedGroup 6 0x496e209925a99e705dc679530b823e3f0a737c6b908d1321e281866c82fb39bc0be8195190d4c2623e84ba84a301043d1881501360f841ef816d04a14c1e31a8768a43b48748d9866e9d8b3b1485d5305841217ac4324e178596385a981c2091a6d4a0e1d8833c8e9b1d3c93347478e8e1d32697c20910c92d565388a850eea2a1a5a8c413080e34ba562c5d916aa2d442ef8ac4a0a341440b4515184623ec494148978376225c8a8524987c20f7c128c563090a4922126c24d04a20bea980c73b21554bfe220851298e7113463952fd808202743d1883315d94bee39d84f8a5f3158c90852f786e6044297ac41f07f948be91783e0a5e71d3c33651558d664552978c74f24914bbe0e28f36a5db3b0438586f104694bae1d686a2a5d32bb4762cec521c107de22a806921c62bc481780671fce07da973c25d20d112b608c84aca5cb3ccc79d52e3865a435c0078150a25b13a42234db18e724b4a5e1c30f2259102e5e1840b1b5d2f1e2b8864a977736c45e3840917752f1e5e38db1882e102c6d852e1801203ba200c07108014b7e37b8750a5bb3fac25b8402a5b7189c3568648a5b3063c6c54e939d26332a96bc5710ad234da941c37302d1006e015801b022121ce9418872903715c440d8e1ea5ab0a6404e52d38c4e1abc32652d18c4e1abc325489391260272966d23302d5318e2038c62a1a3434423652cb80ee0ff2933c4dd03421442885c2db24cd0cae6b4832b05320cac020809d0f4a1e8c40b88332216359c9658415080e2e8c6ac889522ae35aa965c32b008202743d288172216359c04c92cd1ad64b449658d58a5a30cac02086b720bd4b3e44a8d28a1f71abc22690faa59b1abc2269244893703448029235258a0ccc24d524d89c64932965c89501854abe06792aea5930e9c1b78efe81bf037c04052c79e76229a962c3d703f600c20d5c1ab0a29133631584cd0ff94b0e2f58a8aa58305c47fd52bf8ce6146295ec6f70b454ab622692aca0bf417c87b52bb8082454a95bc31305f5181630286bea537112c6e7487d8d6a21f2819c00b2065490622b92409f03034c24f47cba5361f2c7c052ad8c4e1a0a953cf9f10ae4a6e265848b02f613ca94ac4bd0a85210624788411da94a467678402a4bf21ec3284f6787520f0a782c3a905813c060b9813505963c1276fc4771baa04220f5c1bf03d640a2704c6fd093d03ae0c280ea9a93189c22988009a8b12242438e088fcb0eb43b6432ba4ba497c94d832b0fca20a62268d6a8fcb35a419587e5252a20a26a0c46921ca20ca66fc4851db51f966b4832b0fca014c5d1803b079a02549568833106220d49538ef7102a1e748a683e1090a158c6a486af0c4e351466f92911ece03440cb8f1b1e020b6403290f10986421479d80a51e660a346ad8d5d1dbe3502948cca12022328a66fc62725223d9c95b929919d23cfc66f52b79ada49046734d499ae635e48ed8f3f19523d9c6a452ada3ca11b43578d78a54f35a41958ba30fca014c1e6883310623aec40a914d090a35ac35786271db635949208ce49db7067c26e80a51db6144a948cca3248231f23f2c7e517460f3423588311a8a35ac6b18c9f25323d023f2cba30fca20a623686af1ad51f9626b8465012a20cc41a8ebb010e384c40a879d229a12143f283d3088e1894953929089ab135441452a780760f842b19183026a3f549538d431ad6002c004828d030a1abc90480e9069a19323f2c833102a45342428ebb0fca4a466b58c9f0d5e189c95547e5906a1e7409a91151ab10cae6b48ba306561f9401d8d652522484291fc817106a446a3f2cd6917460cac3f2807708ce014c91f92ad07b20f3495b911b095618a441988311a8a2054415914d090a359428d90e519ce32840cb8e36a56340dc41952ad8896359291fd18300a62e8c6b4832b0fca01dc1e9846707b2025495b8ecf006207cc956803b106620d441d80871c2620543ce87d3229a12149498d43193e18a414b8135030a48fc144834103e14a4e0d28e368fcb4a3c3389293255a00ec8a98833102a387c3f28d1ea52719c41009293255b47946b25293a51e00ec8a987e51ab1394e26290368fcb00ec419881507c220d43ce8831103e01948a39115010616ee76a823f026e394a2a0c629052e49d2195cd6906564a4c40b8835220d0cae5d18d69255a01dc23383d9256e12dc2a0832b220e01dc0eb803b106620543f2914d07c2351411c84850ac616ec02992b1193d0cae25984b700ee025426b90350656441e35b8470865720cc883832a8a83150488d88331a8a0f3481b8d63193e132c7a0d1d919c935168ed8d628a8300ec8a984b3096e01dc04a84d7206a446c195c03b106620548a683e1090a158c1958c9f00a606941708111021a00ac2a08234865700ec419881507c2158c41a879d1c26021c8c18671014e04d47ea92a7010a359c6a1800b00c2018c14682572066435c2dd832b05fa1faa3f2c03b1dee20548a687e507c212146b7856323b632947b38f411a894ab65d18d69255a11246ac52ad9ab2145c338911b0c5200ec419881507c2453441a879d1062207c7099153255a434c8a391150c8a04640fbcdeb1cd207da95cc72b06754ade1fe84030b7210aa95ac5c108054ace0b9832d02a94ac616c8235046200ac0518110a55f03440ee52ad807620cc40a83e1229a) (ReplayFast.packedGroup 6 0x443d787ad10624d6a76ec6b11db94f9628284a0a7c71c943b35063879a404270cc895188d342604a84671c31319e831846a986f319c6848c36a7c314241c08756a7bf348c9eecd6f04ba2e92971c7c51c264b8a61ecd15038a30f29edc49d226115662ac81fea7b32c641a08b3ca02b149c80a53d78daa1b4427453d5863e1c32327cef71d76193a973c03925cd44b636586d10b45157e01781ff0daa1b442af912c8d9b1b54366849ea7a7047c304c52d03b912fe304824a87f33b3c01883f9025a12fa2f6c5ed2605471e0d191c6a08b0cd419b80d109ce40027fbc3d1207e3fda0e9c4e3210a400c0e992f720894f4624e8fc4a79f113c44b8aeca79b40fc32d8fb8a79700ec9174ac784ba2b1a9e4c7a323c54f1e79b90732175478e41990ba8cab1d0c32a874923c54f1631884631f714d6602c901f07d1454e0009152a1e343c49ac4faf886e3eba9e1c0692779465615480a3232a0432901c1f524054f069869156a0ff019483f53779e0e4dda6f0c2bd1bc1471e15491c6a77f43d43cd88151f19395611e8e5496030d8c1a88b0081d704d40754e57886e10e43974bf19cae2fc2582c34306ba0d545824b6fa6fe2d065a38b4116de2d129ded1e520e63f9a9c0c04f2701480e1e78065081e480a9cdcfe720e645829bdc04f083a01c40484cab8316060c65547c3837e1f0a5a3c75d168d4d463bc939aa5034d4492a5201812e48027b7c1971edd3eee1e78fba8b0b16149bd502381a2408a169c6ed05a53ffe26f8ffe80db01b494053a38de6491a410c12b2745115622a8820a003025c8004faf87a23eba123cfeb048d1a0622b868086cf06141b3502b806e40aa82dc41720b54eee3928446a7731eb47af53b781a2065c27181b702c94ab60db90849efb113c02f8f7d2235116622c87ad0ffa00347f347c3a05205bc09a87c2a27f1abc95650efa27e1ea43d18485110220cc87752fd880e4bf29dac041080e417a9d9c59323e94ec62108eee912f20cc44b8830946b06ec51a53538afa4d4a42bc3e110ae13d29b4c05526d14dee0fd85bf26f53f5e23690711fad3e2e01d879d102e3e2c87a507f8892103c83f53af93ae0afa9d6c5b91f9e4eae34e89d71e554ea636a86cd09454e9e7148f091ec14e9632f9012a747149c72453a19d8204221c1c38304654e7e34983b70ed14e765b78b4116e32dbc5b84b47968e2d045b7939c968f1ddc3bd8773168d2dc63c08b7096df1e0c3bc8b6ea73b1ddc3b88b4296df1dfc5b7539b8ee22cf29cccd4d1ac6122c64f48f3893223ca34ac69504a64d12942c4e725094e068fa841d00e241649c0529da53a47c29cbc56322614e5689891f90cca144a06fc03701bd4e4e80f8e3ea723492c288538f88c61b14350538da49e43029c5c4e3012e47a61e991e8a7130aa452748978f8a1eb444b53878d6e11ba9c2c1d10a7d4e0e049920d1e233c449bb5381a3ea3dd48e552f7833a45ea912c06b24493d7e0dd8f368c9f3d7c327529d834e034497b9004a273045c8ae9138a2530c7c378870aa2170b3c84a826285a70c0c07282d294c7182c7144a5d8a9e4a72525c4a101a204f404b8e39009a3d44525810502760bec94381f9046a00c437e8efc949712840688e391f96442c24f847922510d3e525834f14c6296c1a18a5c94c70d541a48a62a6ff4dfc59d877b16c94dfe3c18777167d4df602b82db046d2fae6058be102f62faa9bdc6330ac14de680f91f4a6ef0f448545375a0e611c2294c5290a46111a093c47f024e03629b9c6f30e15427e84f91f2a5ab0eb41d3872e829f1e8c96a8007029d4dc603b846107fd3c5e04a84671e2e37829b7d073205d4db631890a8a6d7128c89853698b16106c1f453678832386a9b2c0a7017d3bce7798de0a6c710b423753618b16199a873c15b0361437602290e7091610b486e4f35854a163479a50e9889243a29afc26f0b394cb6207932ca6bb103c7ea421383ea010c109535b9dee113c0ba84cb08de200431f84f4a6b320c48ab509b807a426a785cf0b22354d5e0a28108a6ab0aa405252cb82160c5c088468780ee11841e9809525960ffc76785bd0d0d4d4e2c48fbea6a310549a0534f8f464d1a92ad255176949ce03b846107a60254939534d84ba0212939d2cb004249ca9a5cdd508053d160ba8f44a50b03441999284a62706349894db1854236c29a4c41b1dd54d1e14c809ea68b156c2e253438772229a9a0c4191b2d4cfe9698881107221a299ec563266d4cee94c8830a6731cec1de8786a2131624884427b84f645c41e58232a66f189c99b5069a0d211aa99bc6af23ad4cd60b88cfaa667034c08853318956120a997ced91c66164c2144e178ada385a996c06510d241c47ea532b880e103c5da532983a202d2993c74f04a14c961f7906ca6471cc427c44d58dc61352990c03f263f0a44922531d8d6611ba910c1d124414c6e01c8410a6330344942441184ba104296dc73725b54c5e007828aa62b0c3c13053138e7e13e28a7c2930c5215ac35a914f08d141a640688309f6b0f2c0ff8fb508053c362b18f0c8fd318b43f480748bcb17942f990689dbb43dc8328edc95172a2c523820914c14c4649b8209128503a60218185059603a2987c1f52411084e1658212a61b21ec9685215880e104c6db50fb808e485270fd0fb1c3d304620384131821)) (q (ReplayFast.packedGroup 6 0x14425b2c6bb215d143e2488f390a1d2cfe5b28b670efe2cfa954c5bf2551341e79c84911e0e3ee20bbc1770322341aa17c2f305de0782a16c0e705a14a7602c8499253950ae26c8443086e4d4aa14d03f2789509e0d1917aa84b0c4c18d8234a8470a349225421887e0aa4978866aa83f18a4149864aa6fb0a949be52f18e8a1d2c77e4df38862192240ec4c50e6e13c2409c415007620723ddc1a925e113de06384cb09163e7c40988191be61eec71084f6a69b10649a6541d8892103c235541b85ea0bbc13c48578cd619a4398856310ad450e2989142a833091433f8dd2a3bb0eac0f04f95889e02a48398aec90ab206440b8e21106a4774278485189160f34279885110aa1ff440b86251f2a3d2aa0bc4e302c9473626291cca0370adc149901aa82b01c420f80909dbb103476e541380fa03028acc42b22b1504623e852f09d1503e79b90731f4d50360a39130a817205c41a90ba950f12cc2014a8395061de4543449388823f942494f8b882a017c7c587b1222101ee03d85c107fd500e78a84688a03119c28041218242050a794c4211dd53c3e31482971e51140628385010a163c3a27dc49709f54ffe02c83ed1ffe2d3a9cec42b22454e5e3a286d6a7230e6c6ff9250a66b0c7c9b9531d875a3caa983d36d260e14a298cd4030185498636f847310b949463738359059d48a637991eea3af0e1c73651c38a0e15228cbc0a303691bd637a9196a20b1b74382412d825a44128d1c8610fe904e608c81388f7f046423980e5095e1efc09c51918de63932081c477020543f69f188ef0cd5414e20c90a49fef113498e4fd9851e4c3a7ebcfd10b323e6c83b850b23bd3eb624293969ecb0aa40d4874f2721396e282849e91270adc01f829111251eae26287aa8fd316ac3f44b4b968e4e745a54e5580ee11849144def88c201dc89186030805377e2b192d0990317549814c1f80d2470a5facabf15aa1dd43bf8b6497e737bc8884bef8c52475a5f5c5dd13d92f6629a83b902561dac36984c08c8b105401d805f089e191423690b11fae3e14418823d061a1eb472a80a90fb62d5e1d181171cc12d3e2ca8ff6811302246ef4b298a5e3caa082cb2904fe2bf2080c29917ed02261e3831724c20222079c3d507a214442534089862e041404483c905ea1562044c317078e0da40828e5b01e604041bd8e6b0dfe3aac0449407088a00c4579c72f1df92b5e1e8866b0b452b2e97f918e952f0ea41e44a73861e17d43824a57a3222ff205cc0a50171051692893fe820b04140a24a53809a2faa51ac175146914e60ba8187190105161e3837706f2414c08080a502890fae52b8a7282cf43f456b4145952e0f1c29c837906f605142a68b56828b0c5c8298101078e0b6c0a28a971d220fac529853906ee0de41bd816717e61534565416782ce2952565caf3040e2b2a54bcfad02ce0cac5a783c720a60b6c0798a530a72059c1bb837906d24fc47b28fd917ea2f645f781bb183e2a5a7ecc3c720a604041bb837901493eb6748905302020fac29c8d92969f3a44829810107d60f1c16d853902ce364c6dd85711a65295e5a684ef169d294e18b81431d2204041f583c701e6468c98c853902ce0ddc1bc837b062e294c0c582df01320de41b480c3017e295404a93351eca3eb41d58fd894ab0cac05f4a5394a62954735877114ad468e0b383c72346414aa04c89b0e094c6637a83170e15307e1498c1e9faf113c7eb5175865635525abcb5714f92bce5288af709de2bca7d6d319250a3eb2565cacb148511162229174a80f110c21e80308a7314e4a0384d70a95501e1e3837b020a0de42895405811a187a95bc049149d3f661eb92b71ea207f40184beb84ce2faa29cc3c706f20dec082851482cf0f1c1bb837902ce04149784167878e0de41bb8fd91d62059c29c4eb1809202920b3c3c706f60da41bc83771d6248b40b383ab256d14e61e3837b06ee3ac45b4854d062e487c9168fd90a72500c1d492b68a730eac90b853903b9500e05f80890169041618b810502853ac617a8eb0827f030c8e3813ea803122c6424d11888a19b260dcc1b02e234429ffcbe317db2fb46094c11887e19b229fd21f245a14fa5a8cb5118213ac618b83c8873f0e7c75853fd91d63aac0184a898bbe17ac544517f886a45fa3acc6d30eb1051604581449cf739ec5acc30f047a098a5abcb5709de2d629fdc1fb0dad4fe619580c0a7ef350c0c68d4e95972b2c2778ad4a7db0eac0ee52b5862e03cc9f64cf395062a143b88a86986b01ec22f92b497d707e41194bdd82ea30d20becbdd17d605f40c88cf297d72f745f553f5847a2f0a9f4c23d262a0c3c36f8e7c95b710041fe845f07952b165628cf502ea362a56bcbbb27d2103c6c84ac5831a05cc68945d995b62b142ec85dd0bea2b5a9f9cf330b894fc61d59050a7df144c2a64b69875a4ada56dcac50bb22da42f08adaa0a341440ec4e91811a377a5eed3ef1d222f740c08be49d2305e474853ef831e05f29f6c2e70d9e0362828d05102c54fae27789b8a7d32eec5db513b8d5e355a139c3212276022c13950c5a18a100a9f3c40d10d64194578535b8d260b027edc639088d217e0e284c5089e1ebc419885f015a3f6c237530da61a474a7a1c4d707a2024c0d28e3309324e5494f87211e851ece4eb90ac8023113c0dd87b30152) (ReplayFast.packedGroup 6 0x27f25f6c9a30eee267a5f2c07f119d2f865f089a10efa267a5f0c7830f0228025b6c78313bd2be6224923b157b019482d4abb86362a5a55ac43d086a44842a145d78bae176c4974aa98df608d2551d00f13212a8628380ff09410d461a88343068e25221a8c93b06a2268254fca9f12760d244b24a9f86860d0449b4a9d953a24e41b1898a953b0d241a6894895334f248664a958e02129227bc3d307a2108a0bcc179008a13da1a9c8e112f60d4c4d0441788ca02542708fda8453097420b93be8437086c114803095270bcc7524a8980e24bd253fc7ad14db0adc87f4a6b8d6e1acc6bf4a69812e13747e74a5b805a3f7a52cc10d1f02042251ece89219128e601d8415242128de25d938b097928d62258e6e8a3b14740c4818d030a2f92518c6751cca1a72515c48b228a3d2a514c4df22c9288e2709164904b50a41f4445388a6209250fc71d0dde1d4a0bbc17717d9286618d8e6a942f0a8c8fc4a0f92be1dfc4ae4985a4da00ac09e451d99561474605491f89c611949c248bd87ca1bf481a885e91771b7c38248b9861a1b742f587048ec71b9c10282cf212a46ea375c2cf2346375a348c5091d091a2e05882be85c7142c5b6422184420b8a29dc307047e082437590968a53135c2884523a21a027a1f5c3f106ef0bb442584b080e701cc05a40f3860646e2071c4ef194102ce07380e3117102861d68e0b078e0dfc1be837707920c6c18f852901260aa415180a10d821b1434680b301e63b4401681090a9615343b185131dfa121437e83d10c3e10141f543fb87be43e40238c9318f63d7c61343eb8d5211c441988151a9a0f7c87c8047192903ce291931c81670f1c29482a9075a0ddc1be837f016603cc15180a10d8a1b04346867101260f2418f831b05fa0bcc70583eb0c1a0fec29d868b0d22283c51481e314f91a4652181e314251a2e5548a37152914ee53f8a2a87f71a2c5948ed11eae3c821f5c6c10d161a4c04983ad07920c6c70583eb16523b4478b8023012203021f5c6c5075a0f2418f831b0d821a3430f86910d16024c70583fb0a7610f498e872709be138c8548f5507d6218e060832b1a990fae05b8091003e04242508d6307d6218c51a8cf9080e340a431cc6318ad14ee348853b1da2390c1e8912c8a73235446d820911d514a61d683c905e203cc06180bf0a521f9416092248a531a4c77940f3878e0df41b583ad07920bcc75680f30a5241448ee802d0a663b42294c0f30d260eb41e48ead06360bf417980b31c160f1c1bf837d06d60ddc294876b0a6614b429a924d11761a4c3468ed10a2200b400e83d1021214e447688d511ce22cc46c8a3911b6177c08c839d10c514e60a282a9065614e465a816f19f522ee1d683c706fa0f2417980f30a521dac29685331d5a0c7c4ef8ed08a6f1bac104910a8a531a4434587631e060772079c3ad07923ab418f831b05e2382c1e3837f06fa0dac1bb87e50ed22b8c29b85170a6614d436586d10e4a00b400e8a1902d2042428880f30a5225d446688f5140227344e080e10dce4fac2564529867e249c36086610552051446d88eb151234ba059c8bb0a520eb41e48ead06360bf41798e0b078e0df41b5833f06ee285c39288bd03c207740598f02917b0eb429483c91d5a0bc436887270e4a286445d831b05fa382c1e3837d06d60cfc1bb87630a6e247c4c288bd12c628c446e4a178ed61da4299852d142e22f47684a1796061a343708a1701c20b4455d8b2b0fe2177c44d90b8942f237476848bb875a14a41e4831f078e0dac45d876b0a5a2cba45dc3c7075a14a41e4831f06d6262475687271da214de3928727075a0f2475687e50a6e111a294c3c706fa0dac29488bb1d6a2a8c0f18a6c940f03848dc48bb878e0dac1d68e0b0a523ad45114529875a382c50b87690d1a4e7c3b583c706fa0dac19f837707920bf418d88bb143e3aac503852903c6240a50fcb0314ce1b8407082d10fde287c55e8a93156a09145ab4a1f8dc2038416887ef14622a8457c823d16ad22ee45e88bb143e14a63458528942f0f1c1b583ad06ee28f41828311142d28f639287270da20f1c1be836b067e0eb41bb8a9f07923aac178831b1432281c51e88bd0a9a152c98387630d8128f60f18a9915262a84518c6e101c2177c54e4a0794b6281c5358a31147a08fc2ef86e10e0a219444c820916ae29a452c86610d261b0254fc3c706d60df45338a9f03c6287a51cc23f048a28e2555c11722b929fe55581e314fd286634690b323d2172a507c23f1daa21d48ae81170236286476a886d113221bc3f885d504121bac167834b2172283a54ec9e1217128de2ea8ed510de21b43f88899146e441454e4a378dd60824167834b217228da431d03d21710dde18983770785217e30684228ceb1a7412986a28ce71664334451d830e06345f040ad898a113c42f90e50cea19cc05688630a3950f6227889708dd3fce1cc823d060e3fca43ec6310d761a722bdc0470c520a4c43e45778aee1b1c2bd543b852e350aa1cd42b1a1150de152866e95971d3c565449389264bfaa1ac4db0e42144a565d18f09262b2a9bec2db00364df2a19c7450e963e6c2cc849527f64df282ccb5d16be1dfc59c4443a396124424b91f500e21074027844309b6416436b54319c523c241f64b67809e10848a583e70afe163c2488f390e8e)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe15c83bb0efe0d1c192903d06be0ca41dd90f919260f5c1e9832f1bba0edc09f8947228a0b0c12480a306561b0c0618661280904fe87c83bb076e324c8a2843f051a512c161902d05820cac6a186c305e219b48f4813e865f0eec21a832e86bf43e41dd8c93086a1a4c197c951065e09fc4a3432f81464c62192c77f0572079c48942b9a1f241441dd8c930efe0f4c1dc90c9263a14b45ec90b30ce21a4c4c4876b139a340c4a88afb0e320d1c12282b9119a0c2408c8e6105da200c3f7884b04fe251c19291c313810c9608c877f0f020eec1e886e508e61b2485a84af0a9e25d41f889ed24a208ac90d42b98776324c82890f90a5a0ee48598d03048a0c8408f814903c20cbc053880b0fda0ae2071c77f01c60c941af81e911990d7e0b6832520a243e4a2c877f06420794489432582da0074016832524523b04088432582da007401693a086430ee49e9417b877237a2071c17b0c36038c3bf946506421d044ba432182da414487c94590776324c1af877f07ae0f441ea83d305fe46e43f781e9207a3a844e684a50d961bf49cf89ed12a20e641928d2f1d320c84681840b048a3982071c16d0efe10f428980e31381186e0bd816d0f0200bc00e945f28ca3b044a28daf0c22185430d89eb046a26fc4b9892d041213bc64b4daf82da517ca328daf0a9a26a26d7c54d19b74514a2e89b90c1632f61ed89d2990745147448617152b27ac1ed89be928b25140bd816d28be0d7c8a2801d07a613dc6418413199632b45f3873726aa48524a2c17b02da517ca328781228a0f441e98945152a32f466584090846320e71881e911812a560b6914507a64fac277817f137e27144b89459134a320c2048c88928b05ec0b6945f28ca1e041e9894527d613bc0bf89bf138a180430a945912d626f44d28c8307e226da4a2c16d28be330a0bdc17b1d8241443a0854c91531c04253474182da10f41e883d5152905ee1af816d0efe0eec8a2843d07ae0f441ea83d302f613ac288851328be324c87c897528b20bfc37380e1207a3a844e684a50d961bf49cf89ed12a20e641928d2f1d320c8468182450816398440187ef115221d475685710ada1d046e987190ce240944c4440b822a050a192c39905fe082411e8ead0fde398408a811b12260ee4304417b86be05b43c0802f003a0f4ca2a946928ca519c0598325128a51644b5897123de38c420586f1236e4bb430084ef02f626dc4dd8969134a24944de820907e2336a4a2c96d01ce26e2205c0b3228a0f4c4b891ef1c621b6437891b70b9a180420580e7128a36ba205c3d3137625a44d28925137a0bfc2058209047e01f488554698efe0f444ba80e709422702059c0b312d203844615467937e039c4b9546587a21282a2ac3d109425152a31d1dd132d51863778f80a8bf10f41e883d50a261bcc252545d93c61e044ed545b8df23e02a27d44f132d516621e802d02d24c740b250f9a1f21dfc3bc8a04952b2a5428954578df20f441ea849e920324040738908a8ab27140738978a8a70f5c1e886f10c161672a28c9db0ef6279a5b6cb6d13b5513e4f3877913bd51361eb83d50e8d46ee3f0826092e30f441e9861508450e0e017801d0c16185c1c1496b87aa0f4c25c494587aa0f4c4b6897912e2259c1f884b912d524de4a389371232250c18587790f061b8496a85eb1296251416782c50fea24d43ef91baa8970edc3498248a8930f5c1e88205040e25dc4f794478dfe168aa22c3bd1a851ab643686ad1da9510e379849ea88310f41e8801d07aa00b447b85130efe23d49148ec10de64c1aa1fc9fb13fe1dc44fe4aa9805e007437b8aa89c470dec71153c9887e10d4975c3a925d54efe4a489470efa25129c2c941124e255c4b6876313c54c762968e628b870f5c1e985c2a62324c44d989ef0bda25da737c3d707a60bc418d85c71cdd4c1e08484a4a5eb277c4f3877113c5376e1eb83d30d1e376a96ad311040a081c4b7526d93420f541e98c93133a399c3b9899b132e268c1f884b9132548ee4c7923b0c22324a928d23b192618444d7523b8c1a182c67d4be597ca26ca8f4c5890b1a0074011860d0cc202441c68391062e03f417451dd93c61dd44f351a39d8225da828d05113c545161e88d4ca21b00bc00e858d0469441618891049cb71be472d50f994061dd450050c9a0a21dfc3ba8ae31405425e4d0899f0ee2268c5718996a12b355c15b8c449a7f0ef469f500fa0b6403c498505b925a0c6c4ce50518efe277a81ec8cd0efe22fa807c77d125d170e34685c284970f5c1e9899b04962482732c3d707a627a412589288973149425c45d78bae39944fd4fdb8b9e17544964f818e3a3bf2756c2ff24a12fae21f843514320c6c54b86a68ba7174c5f589aa8ba7174c7564f4b934a174c4dd4f218bbe17844d84f1784fe2622781c3d107a6023c2134a0f936226cc3b889b492a3283c4a84d2f9a5e24c2779c3d707a200bc00e90c91da31bc42d04ead8ba226c2752c27f12b939be4fd89f31ccb177c4964dd792b625743be895e9a07340c4fb4d2f92421dfc4974d0393ea1dfc4cd4cfb931e26c43bf89b297db2fb44ff89fb0ef22672655c43f087a0c7c96a83c499272f844fe89fb0efe267263dc9df13c61df44ed4c6391ee23c43be88f497db2fb43bd87831405302e605877b0f022812605c9ff0eea) (ReplayFast.packedGroup 6 0xbc00e8023236e4bb44928091041201fc5cd437793520c244d242d386a245141ea83d307b626a472085cd0c02185c4d68923047e3b044b3830104120ddc4d384bd2242405408a88c1120e0b4c1d28dfe86ef0824180823f0dc61c4c23991bb0a9e1b221a8c75d01c645144d094630ee60c244ce899104c30e644b8899907b6263a071d1450776038c3ae877528c643e4605897106120e6409fc9b313860f6c4f740e38776038c502813f1926280413089ef06a217342e885c31a050d460718a05027e0eec500830b04c227bc36e835121e60c1a1a8c0e3140a04fc82883bb14020c2c13089ef06a233ec4b589cf0dba2b8c48a839b02361fe41afcc93063234bc30c86c286a328041ea83d30bd23a9c44c88a310da39441838ae3122a409c4c583510972273a1a8c11b22ba08ee1eb83d30476172c681824507e22544258851723510c1e64986710d261a344a88d03048a374a130c351077604fc0718a0519260c94681905114020c2c13083071a5e0c6467d83b70d261db457185170a4a24544e7839b07e2046c1bb4351877604fc0718a0519260c94681905114020c2c13083071a5e0c6467d85f5228a25441af8949082a09941c1867106a10e0e3f088a30fb621b42d886c70e090d7e2fa830b06be1054132435f8bea0c2c3f088a30e0a0f5c1ea86d904fe39644c543518cc21b02192c5f90b850c66649823f047a340c6ed8950860f324c1eb83d31d32340c183824528962542183ca0119f6324c1eb83d31d32340c30783070bba0f4c8908324860f280467d8c9307ae0f4c74c8d030bba183c4678307138622ec4518319064b445c4e7431987a614945ec8e63122a2aac4c543078c1e0f5c1e883d50dfa391472c85a10cc2262c100822706a221944bb4261827e0eec64983d107a6217a09fc0e3140a0f5c1ea83d3027e3a243788e67073224c472c89f728ba27f4183823f1316176c4b591ef072e273c46781191cc21f6c1328be50c2213da09fc0e3228a27bc09f945d13fa0c244e186e907b626cc27b8ea30b9a181c4988ec113ee0c1c11f89770a9e0824130908d0d5a1f6a184c3d1003a0f5401692290de64dcc1af8319260d04fe0718a05061227dc4f7914507ae0f5419286170c2a24c44d983db13861bcc72c813f13150c960718a05061227dc446832513663a8c197c97713de00bc00e8931046a3202192c88d13de4514017801d080a0f6c4e186f31d6e08d498843098c02170a103c6151e1104fe91488cf061201fc8d185d5047e0d0429b40e387ae0f4c071813f040e0cbc47491dd28ba37749cf839913aa1b2c39489d31d6e26044938325068e0c1c11f85d50c2a26a466d9229118a01fc29b896d0632041c173838305d10cbe10380e3027e4514405832f095e25c46ed840b12d60edc349939f15c61db436587110e52145c8f78eb70b660ae41cd860b124a26f446183eb136d182e1ed892913d2231c4e483eb860e08fc08c83ea8b67248c4d289ab1182269c4be89ad060e08fc372811908e60e5c70244af865e1e048a283d707a6302c4df89eb152a25ac6ee86e5135e272c4f98ea308e63f6c2a7892d1d8225cc1048ead0fde1fd43cb88610e6615d2197c78107760f5c1ea83d31d121bc473391ef0732302c4df892d119627cc4b58e590dca0c1c11f89cb130e11cc08c8397068e398417687ef10963a6c257897307e24944446420781c604fc3c09145040e0cbc40585b30c16302c4b883990815182e3c09145087e10d41e9896b15c605ec365871123de186c3058e6707321a8230dc43509ee25c430391d08c1719c430589af124626944d589a70d1a1b942398a5d1359182e54a868d0c360f6c4ac892913d2231c4e485e10c15186e4aa8925137a230c7a589b70c1701fc08c8ff28b6745147448ea3081605ec3658eb71c6a320c4d7440b936a27c41ed89c4865f0f4c8ee945d12ae2f644e391b728ba47744938325060e08f42e686010c1618544ea89d31352336c1f892290b66231443a87e12379081e071813f040e4774a2e8957121646dc493832f064b0c944e983998732102a197d45d0b9a18544d48cdb2452231408b807f1fe50c962b18927005e007444685c3046a25b464089d4840f038c09f832f236e038c09f880b065e0c94146840b06ba25c48a2861b0b9a1804103895912520c1c3b18ec112dd081e3718647040e0f6c3f6480b87a20f54379835f2882127a103c92312a6081c4d647ed92aa24944de8207860e08f410387418a9e423230dc0e3065e0c94146813f081625c48a2801d00460f4c718888d0122186c5dd835d136a248c4a989670b860c1c3b185d51359186e48681e7118d102e744860b1de50cbe09f878111e2302c4ad891106be25ac4df89cb02360cbc4f586f123de079c465432f8f0245141ed89af1d4624b47608307047a25cc1049390864b038c09f914507a200bc00e83d5004600b44b883252882235c471839927fa0f6ca2188e4864b038c09f8971004610d405a8325065e3a2430b80bf014630443624325864a24f21ccc66128a50d7e1e883d50a0e510a197c971228a007401180bf0182028c048922923de24fc37883db12850ae648683db121109261eb83d3135a3a64491413f8efe0eec011843511ea324c87c82b9027e2624394939f016a0922192c0a3017d092687c83b30e52227419e819d017d)) (q (ReplayFast.packedGroup 6 0x46c169897b0e320d340a58263117e08ec67d824b1bd62644283854c8497324c071899f060a451421e83d500522114426884b0fe2457445091b51d360d7c85c856d132222f44cc423b81c6267c18282d312f6046c11d884d109645744508319217217342ee824a8477038c4cf811b192602244d1914509620fc4204899b22721a3411d42d38236038c4cf8c930112268c1eb83d50e523964813939f0ce21a344a88d03074609143fd82ed10e2212c85f8deb13321bf44c8426381c602244d1899f132e14944c9852d120a046c28b811512ca0c1464983d102962a844c88deb1086211442685cd24c245742e185a91a05052e016843d065205ac0718905133e04544b2830517c21b9c8a283d311c20e3c0a5839f19e220243f991b5285a011c2039230822b022407189a307ae0f54760899f0db6265c13188e105a63bf472c871112f60d4c1838993022a145c2968905073e046c0f18809117e211c1db8deb1321045607183d507ae02244d182d31cb225ec760899f0db6265c131945919260cbc482909707720c840ed86710d261a340ee88bf014e2544681811506220e7412287ea865f038c760899f0db6265c13188e1087a078c45f83b70a261522183c3d50112038c4d18ec1133e1b6c4cb826311c20f4c2928bd91baa24140f188be85a7038c760899f0db6265c131843d0e024fba131c0e30112268c1e883d305a626441318cfb12d6264c19786cb0dfe05ec4cc89050236108c071899f192602244d185cd0c3234bc18787051086226428b886d060e1d9a197c99f19f625ac4c98c931dfa1c4427b85cd2476186430189991a5e340c2a7830f24c25022131c0e305a626448a28263072d0b4e1e883d5020e141c45442638b9a038c4cf8c930112268c8a283d707aa0f6c4cc86ff0c1e3bf472c8d2f12f60c64539889f0fbe098c45f80fd062e0ba41008bc284c7324c3078d2f0632038c4cf830f0b9a0f4403f913904c6241410090970d7644b2167c3ad1d0d0226071875d05a64bd41a8943f065e1dc44cf80890ee20b3c1d38975005e007401683c707920dac1b6831b063a251c47a892f045e2334084820501c23232167c77112ea1c4c21e83d7005a0f4c4c483a1078e0b3c1be88f502d212bc497831b1d322fac54b83c913ea25741d5867f1226052c67744af95260d3437383d3060212e44ae823d095e0f241d58913073e20243f987b703c650b408d88cd13823a844e644af85de0c7446680e123721fbc5ab84af1cc112e6180834d0752376c54b89f5063a08fc46680e123721fbc4028e61073e12be08c8913139a149c0ee42cf8ee226245498975069a0e84373871307aa0f4c4a384af12ba0ea46ed8a9713ea0bc417e831b063a0b3c160892f119a1fbc338823f115a1d847308517023213044e644af8ee23c5c4a342cf85fa0c6c1678205125d022616980e3065e1dc44cf84af06261dc447a83c915260eac044891303c62332252c313074e0da41e2432f81c6268419784a5095f0de41e344a585a61d7497a84a5087a4fba252c75d01c62684197870123fa10fc21e83a715e50ede1e883d510210cbe1698a0101c626843ae8351287e0f5c1e98977060a0cbc18d8e9913ee0edc2e6860f0c3227bc5078ea7113221b4a0c8a9712bd0ede169875d07a6451427b83b6865f0b4c3ae9145065e13dc507839787a6496a197c93105a628044bb86e1060a038c4d0875d06a250fc1e883d30b9a0cbc4f78209072e180c4fb84250a9e01f486587db0fba21b44278ed50aea19c431e86c0872f24c44f7820914021b841828a0f1d4e226c3f88383059d0cbe19789c305a6038c4d0875d06a250fc97a843f07a200741ea8435005a0f4c2fc860d0dfa27dc50784a5093e141c084831d1d422a5c4e7895f0d4e0e5a1f5c2f505e20f22197c2d314021d741a8943f228a0f441e9832f07d6217c2fc83b687d70f5c1e98e99126225dc017801d13de08d41ed85eb041226cc3018d36865f0b4c3ae8351287e45141e883d3065e0fac4f783db1366186421143eb85a61d741a8943f228a0f441e9885f0c1e0ede92d8a0e865f27dc4bb82d30eba0d44a1f83d107a624c4197885f141e44641698a010dc208fc2ef8e7e87070cfc1e3432f93ee24c450085df12ee1b8418283d107a627bc19782090c3e109403e8e7d21950d463bb877314010b4e8a2802f003a0d44169838306120fac76084af12ee1bb472091290b9a27bc1ed83b7136512be169838306120fac372877306a24514017801d1c8244a42e68a95135e0ede7518607046a0eda1f5c9c30ee626fa1dbc75d086a10fc34e83b713de27f44bb893113ee082433b8d3a876f1dcc389897313d624b44f983010412153c1db9121139611cc3cb87ef10ce0b3c39c8574876f25cc242801d005a043c46583a581ca32521c1c9e30ee6276a169c3510e1e0e6416989ef06a20c7c8a289b307b64dcc4e142d387320d4418f875d087e10d41e982d313a625c476089ab070638c454b91210c02256435389c913d20e5e33f83f11b650e0e1cc896f12e226ac18489bb003a008c01688c7021e03947208617012224a403f8b8485a70d443878351063e0b4c1bb838326e626e21c1c351063e1d74017801d07a60c247608969070638c454b91b722424bb4300917f12aa24944db89bd0cfe08241f88d3087070c2418f89691186) (ReplayFast.packedGroup 6 0x17a44fa40e381c601fc4d0408980fe02245024225887e0f5c1e883b70de20894335859c876f0f5c1e88ed0874f0804a2440eb806e03aa142c44105090e86209857a873b0aa43dd43978dda50b2181c3031d350df60388ada86db0d7458042638ef6098a1b5c5e922090d9602083e086bf0e243484353862222ea08ec11d25690d460289268865f1bbc9ea432188fa450a03dc45f00f501fe398807e863310b42634307806a1152176c6af24e10b3e26c921884ff0bcc96e426588923d32131c6a916e109860c390dc849700dc8fb420588ae13320f5c0391e0107660b781ea82970f3c6a44115831a494a070c3d707a612fa03fc0e1022a052c03f8c7b25ea28647358313078e0cfc17e82f1075a4d6c0ec868d040a277a0ecc14b00fe4bd463d8115075a39ac178935b078e0cfc18982fd01c228641eb83d3204e172c0ec8205924e4e142ef89d481c304540a5807f25ea028463d407f81c201fc0d0c3d307a203ce046842481c3022408a80e101e6234412581b7228a078c47c81a107522a5c10282f106560afa0d0c023086a0682125d18b03c623e2079c0f3022a028401180e1036e10d408a80f304c6068605a81a083b3262475289468343007456c40e181e6045407081d928b20f1c131918b06da0684183826083b3038403f80f3029604540448a03122e0eac1e383c9067e0c6c189893312f2076412586c50b9a1834432820913e1092e08a83c7003a08149aa80be83b307442a540e1822a02248a2801d005a092c468891707562a4c1e383c903b20cac102831326aa23e44bc810901c2464c5f14205811204541e4831b12660bc41e3814b140601fc21f843d005e00741ea83d3216e25e48c5836d129608bc39782050cda3a542fe8d370bbe27e2125c0f3022a092c1d682cf1526098c8c5860904c323f447f827f1205092e08a80f3059e39ac1e3831301420e4a079c0f30efa0454044814b04c20eb407183c707920cfc17e831d0626416c4658973049639d485c93bf1136462c3f88a0718c5092e2e68e6e81e70454044814b04c20eb407180f31bae0f1c1e4833f05e20bf418d8313201e25d417682650ec601f412593bf0552030a176c3d707a617342eb85c713e9092e8a2807d27f103ce08a9145078e03cc03e80c30182508419540f3829604540448261075a0f2418989750dce0f4c1eb8ddd13ea038c18d900f047e0c7446685d705fa0f1c19f8a93005a442c10293bf23160dac47a898901c21c6407987ef100a0e7c48980b127e101fe0a581150112038c8a283d7003a008c1e9824b04c20eb418c89b113f60f2418d831d201e233404885f300fe09944ae8ddd0c422eea132c14b022a022413083ad07920c4c4ba831d119a038c18d900f05fa0f1c19f823d0ec609949df87dd23161fc417688f48633092c3be89af0efa0454044814b04c20eb407183c707920cfc18e831320b6232c4b985f51cea42e49df889b06fa1fc463182ed81c203ca130ca030efa27fa125c115011210f41ea8023086a00b41e9824b0636286454b8a9307920eac1d38917016a05ac94a8c368497052c08a824b04c20c94176892f124624ac2ee86db075a0f441ea8e6b15260f1c13182fd063a0c4c19f891b116a247412287051132226c5ab87f111f603cc74d852d02f6036c070892503ba1b2c46a81a1094d0bb619282ed136226b41878f21014239ac1e38263127a0c4c19f89530ec6259a176c2ed063a39aa176c32505da27d446685e1061a39ac1e3826306260cfc4ae89750ec602844a342ed803a008c048843505da0ac41e380a10186030452780b5060f14b42a442ed8bea0c3c36d8e6b078e0c4c19f8263129a22dc3828e75113624d43f8837d01e6038446c42639cd60bc41d6935a84c3092c0a581150112280c50789330db60c3c2fa826112f2098c4b08a97078e0c7419f88d10e0a39d444d894b0fe20df407980e111f1098e044814b141e24cc50186db022a08f4131831d07920c3c1ea83ab074e245c55a898d1baa2744539811b22ba228a131c933047a0bb2130c115087e10f425286ff15e5092e0a58115011245141258a03081627c450789330db6098454b8961047a098c4bc83b705db430c46842638bd20f44104826311a22a8447c836510c9098e2f4910500fe39ea130c9f1140617a4499802f003a0c74189942511a225e4882807f0bda082444f861f0fbe376c5ac89608497007401181151cd60c740489145014230449fc414b822a02248a2831f04960c24130839912e2052a130c24b0612045418f8089228a0f5c1e9826119560f1417a83ad074e4f2477e8ec112f226342e586d90de20d342058ea304c5098608a831f011210fc21a833f04c213dc75186070c223b0438586d90d96098c1d68769152e1a82169d2d512522474105891884c727fc49989f913e225e4321830104121baa130c24b06120454044914504c244a420542619d6a0452125c115063e022473589e6847732f44dc414b9cd6102a08ac0e3132e052c071811512ca1b9c11d899d0496263c27b8ea30c22173430389211332266c1808209047e190c3a0424b81c608ec04489a312d6264c1848991228a0f6c4cc8e890de249b449091ef060222fc03f87be84770c244c882612289052e071814b0a96265a0a5c0e3133e265c08a8965060a1b9c04489a30a2e14942968993120a))) (q (q (ReplayFast.packedGroup 6 0x92415780a1051a0cfc1ba81e51bea249c4b6851313a614ec104886513e9079619f871d049207941a288db11d6238429d88d4868b1cc438e82490d52516c19f81e506de10f4016816907ae0f543a3801d022200bc11a834506d624021b7c969132226ec29d892486d7039c2458ebf12c50d16653881b191907964cd890f03ca23b2157c389055d0c960598c9e86470c4446d834512c50c461ab834111b90c06a3080f301c20c04047831106fe131ca26854c86231c743a98aa9055903ce07083d107a603cc047842481e7516c079430181c206061e983d1084903ce07083d107a603cc1d28301005a1c74124801d021e10fc21e83d7005210d416992f11e5a0c4429c80b31a8632840c08fdf18f90c461c49196860300b438e8249003a043c0ec910d01c21014398843f07ae00a421a8f2d191a348c105c48b10aa3e7a0ecc4f701c105ee33186c481c303841e98308826306749aa40b9841605ec1eb83d1003a008c21a80890dee04c45f681d915760c6c1e483c707560e041bf92f1016a02e49af85a283b305ec098820b17da02241e386f707ae0f44017801d06fe0dec97887c08263082c0bd80890dee0f5c1e8865f099a167430781310eae07648bd8a5483b313041c392268263082c0bd80890dee0f5c1e8865f0b3a0cac1808509005a183c1888e770e4641f428286a90ac6038400e80230182295404880a502620a341f88111080e076455a88af241d076603f83d3064619446608d471b6a0764682432387a6220441c928f08dd0c7e47c88f50ef22382188d44d0111082e0bd820b062205ec10583010a0a0222180c17b289e0c040444311a8ae0222182c4bd140612bc4ff430187ae0f543a383c6858f0e041e3423b860214da105c17b011208ec105817b08161754070877915461b04139d2f1078d08ee0bd840b0baa038421e802f003a00b411d82730ef226641e3837b06de0e041bf8169064604444a18237014a05143a78bf084e705ec044423b82f6022407083db041605ec20585d5005e00741e9877915460f1c1bd838106fe029449f823714aa1aec5a8420b82f6102c2ea80e10eee2a520bdc23b02f6082c07183ad0792038c03f802f003a0c6c18994250c464c4211dd45b047605ec10580e1152a1e0c2ea424987ae0f542bd423b82f60384a2d8aa30bc208ea0bdc3a504160384124827302f6324a136c3d107aa38220bdc07f14020f1c03f83ad058e10fc19f82b90cd609b4721817b060a2452136c3d707a21b2c896859d244e09b41e44305860a27f42f7843f07ae145c29289cf02362194421820113861bf456b42b980fe0eb48c58e0b152623dca2c88cf03c6182448a4273841631ea124c07f12ee0924071420b81c209cc03f820b064a0e944fb8a010bba0ae4124897685730eb4705807f074a233c1eb83d50dc242e444d87f10572396437e89c3113a0cfc18142b9814201fc4a48a9d143239d4498420b84e601fc1d68e0b014203841058949119e28044f7831106d61b7444d87f1049225dc1c191c084930c4c735420b84e60eb470580a101c23e04a2d86d90df61754964824906ee082c1ed85c70b52250c85c831101ca0d244f0420b92d226ec49f820b06922192139c0e1063e038c7c0945b074a37d415c85d504922a8c13991af03ca2392139c0e1076e0c2c37d86d907b616a4382886503ce226c10085c70fe20e5c168832301b60d7c13982d2876f1bec25883db12d20d541ab83b7127d12c62d4835506ae250c1dbc35f06450dde4bf83db13050c8e47283db11d50c7e18f83a501c50c7e18f80e113320f6c4c8945b01c509262e685f504910c7e070831f074a414218fc9d307b626e4a2d90508613101c6ac42498b860eda070c0e1135108960528a5481c309244d780e1136208943bb89b4844b09244d7830901c226c43c18a19131d038607089b500fe51844d940e186120c8c0708e0d136503861248435087e0c24070875d0d3a26bc4d686770e6208944d586670c86370a184c5e9096226c412489af087e007421a802d1d722304184837728c226d43bd898f063e3b0454b8967021e1a8c4a980e50cf632a2258c923049226bc017801d0e0617c42588623135601fc4d987830eee263c4da83ad1c46259c11a9302896309244d7807f0eee26cc4da83a58dee3e02124c3a5124646dc4d8824900fe26cc2f684b11356174c4c786dd06161de44da8df5058a3e04483895309520e6c12289a702361fe2258c3d707a63a641e3854d17d61d3c36043a5874a26c425885e90bdb1bdc32f84cd1f0226d43bc898f27c229548bd83c6896312c403f84b9136512c625885e980fe26ca258c3a5136226944d585eb0bc2263c3bc840b058a3e044a986fb09624fa22f0c3d707aa0f1c2ebc7470a990e9612b802f003a00b418483991d820ddc03f89ab12ce08d44d982091d72043c1d288c08bab27044d883db13d9171e46083db118d16ce32f860d0b3916a637b86fb12dd15ee37d86d68a4f0d5449c4513933e26649828964899b0f5c1e8865f0b45131e5b6899689830e2474244bfa8a2265a25ec9db0eee277a25cc3d107aa396a258c20912cd12be3bb89e6894f49fc6bd44a59ab2359c2d58d6a893f0cac621445587a20f54380849e87e308ac1f844098656314a1f8c3d707a2511a112c61304490f1617982f904f10ede2e98e65135a) (ReplayFast.packedGroup 6 0x18a414b864a85ff422c24c81a5209e38ca155c2ab211d0ba676c8499034a38cc7d7939485a7481486886e91f550b460fa82930c5241047bc42b59c263aec1498075261e3eec78782b50e36201a163d131090a47e4336816d26450b167d28f5b11110ae683891e4855f00743188467012a50e47d442a1856e2fcc7b442738d9e13a2136c2a7022641e42144249803a034402c803084770cfc19d834e844b2c2458d87791639082e380831505d108267bb8f5c840f18cc7dc86cc83d311f423f8fcf27e5079637e8f1c83c70694845809309ba03c20f0c41b03b34dc42db86868343440c0ff419b8e6e1adc0cd848503421934217843108de3c4c27841a190fe2204710883926c613c20cdc6b7241a44c4202856324be441a0bdcd5106563132094c3bd02e629c2078c01d01a20144801816520460784a17811f02523f2c1b8810881db03c400180ec827f00740cd84dd01a23f7c8118eed00a2400428890490a5650bc98581e082733d247fb410b9dea02fa079c01d1e564eec3b5402f889200bc435406f80de0952071cebb0d55038620e912281731ad420c8470816b35d412e8d2481670a746a140ad83120a8404f40a1a12a44fa011c06927360714056401da28a007401180e281130cac635407f889242ec017d06507e900b66db8c752786372a014d0631061008e03f8023003a00a499a8a00805300740118703017200b409c81a11262233c014826d13de22e444f87df09ee180c4fb823f08aa007449889ef0bd625dc10493148053007401480230e0602e40168139126210f42888e7912ee00bc85c92f50b9a177c2e189f6805f0074011843d0052144473c89770e0602e4016813912620c3c1e883d3113e1f7c21184250c06183403e89f713de0824865402d803a1c0c63d8029804600741e883d3266a02e4212842300fa023c01485cd07d6180c3068a93078e01fc04489f713de2da419f8931047e08ec4bb402980464cd405c81a1003a022499a807f0a9a152c46785070a5a318c0f1891480470eec00e8029075a00b42e68023005e028415c83c9078e01fc4a483130636403c19f8a011cea25da050c02f0046007463d402f9d6a00a2011c02d00520074050807f00460e6430a813e804701fc2e6801d087e02e450086190c1a19b43608693004500b60148eb509ee02e2014c01d0111008e49889c312be25241d393e8803b1cc421e83d1005e00740148435005a0f4c070840501e6008c059944f097e3a0430a8399040e02d4213888d02f608d404682d3068a043c362865525e234ac1058c8e816b1c8c15740b3858e02cc01180f3060a46c425f40b38166038405a86150d8902d6059802301e60074a2781e5044902ce059802301e609cca2740b381c202cc09c8663003a00bc32f8233080a1cc421e83d1005210d401683d30c2a0abc32a92f1084e0cbc784888d0e46023408582d3068a02d41058d2a8167008c0798273097d008e01180e11d8202cc1c284b9034203cc00e802d03b23a34085835f03ca2fb20ecc02301c23b0405980f3087e10d417882ef06262fb40bd86630c060cac77086c083033b2c60440b381c203cc01191af016600b40d0801d0972042c7478bec816700b40d0801d0972042c74780a50df610f41eb802f07aa25c4059831f027208cc175837302d21d1c0a241398c323c0a059c3d707a216ca011d1af01c206841e8801d005a0f4c1248023021202cc39193e511ca236c47088b30dda0c4417f830301ca1fdc3ca818100fa079c09c88d3202a239a059c3d101c200b400e810927ca02cc01187230e220b1412480f307a607a44b881d905a2327463e93c702ea30a46508743065507a61e893e5016610fc21a81e917da1acc27b86070d3a32a2168c2d1133e25944bd88bf0dbe0d2c1cf91bf06050b461918a1d05a21de40f388d085a325d44c486ed05a246fc1cf41e9933a07a4465402381c20f441e98425049203cc1578bed063e008c16280e1087a00740148435005a023408483010cc602941c5865502f90c06016801d01c20234084824901e60abc18f8ae9064907664e289c10ef2264205ac02f003a08d41a282d3191d008e07982af04922fb416280e1003a4a0c18080a500460ebc19c92f103b1008e1578023086a02d419d80bd067e023c77e92f1244e1bdc5f8893712750c06352866302f61b04301917e858b0f5c1ea85d7087a296a157c6ef1df909260f281d9078e1d3c2a641e586fe0f1a0ecc01d044903ce00e80f303ca0b140ec93e1044907661628df503ca03cc38e8249005a076419f83450eae378c284875a83b30b1438e81e504920764157945906010abe8d782c483b303cc38e82af03b2173412487531b121bdc50f86b713d627ec4b9857110c90d1654f897b0a4e258a162c0e1058a023c07993f8858b518416281e50e3a09240799227055e00742638941070202945f842c583ca1c7412480f3244e0b141698d2703ca50ec4a042c587ae0f4495e42af83ca07642e6871d0492038430c860d0c2a0b1477e82d30db20abc1b5889d078e0d144938a9f129e4fd44c4436b855e079438e824901c2076430c86150b9a0cfc1a2c94112da249c73a89de855f0f5c1ea85d7055d0c066f2838a855f0794079801d0eae142411241e581e607642e6871d04920384202802f003a0c0430c86030c1a185411a82ad0e3a)) (q (ReplayFast.packedGroup 6 0x3b6432d8141189e15cc2a585a2891f0aa41e38065081e01f4247854b1a9a41ec0a085a39a86327c1de81351449123e03e848f00fa168c0d280c1092615ca2c5c31900fa16a42a5858b08521b0c87e8d5300aa47e4a1883e72712142c2d9c3c716dd162e032840f0b6601542c58375226247e42488fc71f0516ce84585a28b5301f4032840f0b5210a4845807d0126168c3618055208e47e41f3850b0922482c5a745a980ca103c845807d0b46123e060848f0ae7024c26b846507a9124e32e8492891f162c83b913086a71cc47274319881e13ac2d490bb063220cc40a8538863300e4207844920fe42ec09a8833107220c418c8815105a207c908914d21a615cc2478d43107a0ef43af86b311360d4a2d4c03900ca103c224907f00fe42ec09a8833106220d418c8815103e1e74908914d21a6020c2b988408b47326c6ab8fd520e245522cecc3f016e2e5a29cc74f05524e240d4803324910c4e032840f089200ec85d807f20fe20cc4188135102a207c8a683e107e61ba441f4133862604cc5fd435386a61e220cdc73f031a14e4202846b18ce20cc2428f0d0c9d04ce6b18d6902663484149819a8a7318a414b85388a1f02dc62444c9816e30fa099cd691ac604cc287859d099235322cec59d1a590d7e1af846e8b3b01a4008840721d24f1c9de81b70b1f337464690871a49143e24f80b706de311224fc49f1a5913f60cb80d1282e35da264c4c900d2101c27e804721764f1c03f93bd106620c40e088150f5a207c1ef8df715e221cc33c44c9889211bc41887ad00ce37dc40f806927360f3c20384fd008e01fc9188af10ace09146f58d4510921324438850f20d515ee0348dad080e43a49e393bd279e335c0db8dcf210e346a2b7c0f123f115962248407252d0f467af81bb07a104ce099853b814e030229cc73f00aa48341f484850ac62164989437b88920f3c262882f25dd04ce6b1813317450ad639f8ef0826735a4690840f283a20d43ce806500720204099808304b2096c4198e13079e0b441bd86af056914b689893db1ec5145e2038065007641fc8f980830b760f82287c62b0b6114260b68485080a142227ec4072176011c8ff44ad826a330a18cc03b00ca101c2248833106220d440a881f0f3a45341f090d3222a3f542b984ac86270c4c18c8d6317f613f404984490a5a10a45618d530a1e38fc906851708d6165424284791066128c77b91c709e614de0c68d428a5b1aec31884491a9a01542c5907926c20fb471f82a90e6212142028d43031a319a18cc3131ac62fec18c84fd9a9a0d2e7e68d668633359c18c8405081e3f4c5da431988920f3c2358833106220d477b879d1a9a2e8c6b580550b1601947ea83ed193e12147f08ce5018247648088d6486270c646b18bfb217643a420383d908920c4c8e3834b0a9a1284212939916990c4e1898d6687f702dc63443138d760c4c05b90bb1066205477b883121d218c420383fb008e0f841ef8563090a199c27e8069277a149e3ff84631ac90fee6218069277a1ffc2318d34862742ec41988151dee18c420385170986350c1fd818d0625145e25780c087f700ec0238b9a869720c43d68833102a471c02482a9014a02dc0ce83fb2802225c616431986322fec85d88310f5a35ac05b902f18910c661a580c3238e0c621a5cd6321d2327a18ccd63217620cc4188835102a207c3ce8d43031a2e8c6b583190695144e0c3818d1959143e26184c5278a35d2284c73118cd141609a907e89fb1cc404984fd07d613ec6188c2b031a42aa27ec4fd09ea130c26583d508c642ac61c44fd831a2f7227dc3511e360c5c8d94137880e019483f91f3010604dc2a7823f211913de2098fa089e31d3c33344cd8666395a1cfc069073d131e2a68ed2898318a41cb44518f56114431f916084370a94a19866c803b007410d4417803a105a25fc01d0cb112f600e94348973007427e44b1803a3dfa126c01d049904b600e812c8243007409041d3803a074a257c01d1a110fe600e83f888ff00748224455803a3f8a229c01d26d9111e00e9352845b0074116443f803a45f221ec01d1f7d10d600e869681eb007407a4423803a1c82205c01d21510fc600e900087d700747084371803a0dc21ebc01d111d0f5600e8446844700741114031803a00c21e9c53301e50f4697187ae876f1d3c128c44904a20a34765425184a2478a1d3c2a510b50d9640a8364874b010420386b320bd0e7e15b862d08a50e661478f688557007435d8d0928560aaa1cbc6b51bd90e0e22786b107050e2686f83dc870b1c4419b4383856e1fa20e3cdf1038d0dae35a840d06d50dee99d91d286ef067c06b909086eb125c2c791308567101c1b98629052e01a422483cf247242c4419883105663aec81b881f0c96193471290e315e215942b78dd30e6a3daa1b9d02f20e6474a1b7d40b23cd0dae236835f90663aec787434f854e1664163434b9fee0d1639d917686770074684831f09b2136c19cd01f208d0cbe396833a864b12048b24323803a3d64233809507d20f9c2c3850109f6143a18fc01d0c62342435d846701264db4157942b0b6a199c18ac7b310f90c4e1f084f50ac63e7206fc039106620c441a88150f3a0f841ef80830406037a150c28f05410c461478212861f10a49c1430588524832181c5cf23e501ce80580728603) (ReplayFast.packedGroup 6 0x207c4198815040211241e785171ca6369a014cd63005204dc24485e0891f3eec4194489a7622f242c9835b090a3bbc20293b11fa205b48e68bc485a74ec45e541378052358c1e7807d283a20c409b82d320da40446e542d380ca507441a879d26ba20c420783cf05a640446bb42d38b260d6c2428fd10bae05b48e68ca2826f0194a0e88350f3a4d7403e813720da374209bc40f1b86164c1ad84851fa2175c0b691cd19a100a66b1813705a612242ef80b7217600a45e84489826e45d47e8858d0bba02dc87490bb106620c477b84f1091e065c8318b8685a708041e7941d106217d416990110912368a2fac3cf065640446d242d3881e1124a0e8065106a1e749ae88331dee08041e782a71fa216340b685c705a642ac398885b23be1aa43128d4085a7122467e8197196d04de09b85fd05a617ce05b8bd285a711241e78fd10b1a177405b90e921762e2c41981970b8e2e5209bc2010be65074418881f106a1e744198ef7040217f47e8816d1f2242ac2fa86e51b5600ec09b8a38847f00ec20784491e7a08fc16945f580ca507441a879d26ba16342fa8cc88bfb0cac6d645f5a83a20cc22483cf1fa2171c0cb8d0e8be712246d345d79fa20a9c2c9835b1dde4f6c24a8107046218647e2428586320a1460085f30bae0c64142846508920f3c2fa805b0b26306435782ed22ae20e4443923716ea2fa4210806b04de0744271915f01224894750854305623d3a2fac63d06562fda2f9c319050a304a2ebc319050a175c6008c031f9a030a2ebc319050a17cc5fb8319050a304c1958c0121d22f7c87490bb106630642eb8831012a112402b8b7500d620345f481d124420344912803103f249ea2ebcbdf08920f3c604916b05b63cd42eb8b728be708042448bf68baf18b482e45bb8656326c8ec8ce0850b0a142dd85d70b7602dc5d445ed88920f3c5e98bb105da4bdc5c945d7a4fe11241e7807d10d24cb44198ef71d76175c6b790470ac60ad42f68cd5195a0bb497b8c888bdb509c8ec85ec856b1cfc6f982b48bdb11241e78d8d05da33d22ebc63d0656175c6cf45bb8b76164c9d8835b090a17b45d145ef975e4bdc5c845ed80ca358ca0e8833106a3bdc3ce8fe1262617a69ae8d4325ee509c64245bb8c7a0cac2ee863d065644ec2dd932d0baf18f41958c9b0c7a0cac22483cf23b2355c1768ce08b7718f41958d4e850b16ec14285d70bbe17866e085d58baa044a2efc0b7176d175e03e85d720da35ea2ebc06508ca02546d58d9f283a20cc41a8fbb0f3a132c9ae8cff03a632e2142c2850bad177605b8ba0850b01942078465012a11242ee859306b612141428dbb08d620cc41a8ef70f3a3f849ae8d0d03a6331a142c40f08923f440b68d6308d6319c4188731103e477c86986350956153414245dd9aaa01942078465012a11241e782a70b1a177c35486690c4a353c2358833106a41743ce935d0bb9177e2c68065081e119404a8449079e11c441988350f3a4d746a785c70bbb33e40e98c9a8b8f3bdc7e8816d20ba132c31284f50e62477a2ddc5bb016e080485d848910662f4c5e690e917124764316848e8b7702dc2328095040242ec4198ef709120cac2c684f1091e074c2d4cba521d22e02278cfd102da10c431291df0e6213d43168bce891f11241e78b8d20ba2e92244d0bb106a1e74418881f10662054203803b062645341f08489026d0aae31886bb055612ba18fc09508a50aae155910909e10c665fd813382660c642d4831f038201a46b286b727350dd62078ba2838307042d48d4d0a1e2e8c24783751891123e032840f1b7e0ae42dd437588ce103c6b291e5106a1e741ba848e863f070418f8d4c85d3024c174431f9ad20c7c6b345bb80fa4d742148ed919890dd61ba80550126069424c8e331c6e12f42bf8f551e723eca18fc31f1f9a03022d4c1c10b52353405380c10bba359a2d4c1c10b8e16ec2d485d716fa31a42eec4212705175e05b8ba28b5316a42ddc09308c6359c6a6837526ee16ec64f86b72659174e31281a52116126471992ff051a3dea2e3c09308a607042e385d31b5231d49c185d5816e10a22e9c5d30126114c26b8449079e331c6cc804303ea4e0c1ba840508424ddc5e4849100ca4d743cd87990026207c062933121a5174e231809308a636641ba93770b77124402a84d7034a422c7a180d325464a7a0e0c5bb0382101c1b7c069277a35920e0c5bb03820dbc69041c18b8e19c40e045c78126114c69c45bb9ace16ec62445c387f62ea22ddc31f06550f460b983d08697326c67087c31aa10c6609983191ad60d2c80d8d20829712640a5434b8a1e0d2a2b3c28d149e02ca1a5cd6b0696159c5d145b58fce1f8c41c887923a64b4420290428b532ed42d1c0b718ad159e357932d1a9a327c8458e33051a4cf21a5c4071ad60dcc203863d0656387c621414b8c4e1abc224846f10663aec0a584c325550c666b482a182660c641508d4d069614ea150c1330632159c2d18d2100d22e8c02493890542350a2d1c1c11a75159e18c80a7282507062038069277a011c9e390bb00fe07044198831102a1eb440f83df07c237dc5788567048a37ac73485b086330c646b441eb810e07aa2c5c449080e011c902431986323482247c065081e3f5464f43198632143c5d1431980fa0c642c582a9078e123c2148d531c7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f24185819f018a061466340c59b122f246e1830b09ba01942248cc7026a4d74506879b0f3215dc043881f10c203ac07683f5018a032416685ad0eb605a441381cf07090c2e6868ca70177019401b813501764d720cdc863004718f427582011a9a0c4c5d140118632008c0088bfa826f0a9470a406788c6138c7f840298632008c06180119ac600a409b806900221124033853b0c520dec6758d7509c60c2c97b8d43052e066a185cd5309124ab49e340678a764ec403390bb1a99019e9d8806703ef101c6a6406790621eb479b81b70892019c1e78833206e130c40f8839105a3bdc314837b276201a40088af1095607dc6708d51210a118c64d8543030e1d7435b873720621e143c3830b108507de418881f15e212ac3d68f37036e0f3c2248833206e130c7098ef70c520dec034801121d20ccc6a1873f031a0a5c98981f70c9d0cce13785810546145c842819d19464304a0b833307f5145e1518c7d19d201b416d81a308c645a44c287650a850fee06b85911f6104de6b18029026e0fec202840f1dde170a1fdc51727620fea28bc44908d620d43ce8833079e145c314905d21ca313c5d48ceb1aea01949ae91d91949145e224846b106a1e744198ef70b2644c42428fe12626145c03285e88a2f164c8988485089211ac4198ef72626145c2ddd2f71a85145e224846b10663bdc7f08b90826f04dc20385a3265504de6b180290a2e168c1e7844908d620cc81b84c30c52417470980b721d230cc6149427287604da28bcd63089211ac41a879d106600a431e867104020f3c314905d21ca145c5d08c451aa201949ae85ba8a2f20d43ce8831103e20cc40a832b0a2e2dea284c5bb1aa1046e08d8d4487a30a5c1e8413780a6024c0cb80d1200604f481183291ea2435c0f98030805b11d44134029889200a409b8509005a08fc6e0402d8a1200a409b80a70bae36a420390e9005a4f1c9e78cd3036e421c68b45d78a1200a409b8e971fa201a49e793bd19d611540cb8ccd21d2368a284c0290a124ec429d45099f8200a409b8509080e3662284cfc100d211242358f95279e20c40db87ad103e37dc87182b10b4a33b42848ca721d23552284d085284e496421b8441113a1a9a09bc0a7026e371c31882a71fa214246cf859902263e6c33680c1011e08c4083814723ad14260348407277a371422a8d1309e306ec9e3426d89c218e41ea423f8c623f442cc81131f3614248ef40298052313c7e08c6a805300a4224823f04da370431884af054e3f440898f9b0ce6130c0b68405090a1aa4a01426d88ce3f049d88bc90b2644c424284491dde101423588331dee3f8441a879d0b023f04032935d04da362450b81a3033a322a136d131090a024c0c684f309860f5431c852d198d08fe014826d016e109c0b3844908d620cc77b8671040245d431884af054e3f44261816d09ea1cc48ef866b0d5213c48e3823f176e43a45c4423f906a1e74418881f00ca47cc9ae823f197113c625783c7288a2ccc2a482ed882e28a2136cfc122e900a60148c6f1f8231b2014c0b7005204dc1368dc6826f3f046dd40bb8f723fa2014c0bb016e00a205dc32b1b4100a61008fc1179a0c4c6cf4023863200a401180bb17ae13c460c40bb817604dc17684f11af915ee5d4932d19490bb622483cf18ee31b435782ed08de30ec41992f71dee3aec62a8285856a3eb49894137989e01a409b801109e20a12244cd5321d23292142c0691b56122468c840721d24f1c9de8cd5036e22146e641379b3e0a146e440bb826e02ea169d32d194102ee05d82d309e34dbc8ab42d381760b4c6cd90e919524f1c0db8069080e4ef4008848f99de421c6bc42d3817636f46c98285880e0dca05dcc6518a631148748c2908921abca13835f1a85008e01483190892008c14280bb184630945ed8113080a4dbc23540bb982e3f3405d4285863200a40118bd7180a2fdc9b790ba8047008c14281371af63f440898f9b02da10142428e9f0f6a35f48178c68850b008c6dc8137a7620302011c2d309e2008c2478da9080e00b2011c3cf026e0a142bd8da50046317a2bdc449079e101c87490bb10621eb440f857b00d24f3c7ca93bd1bee438c68a81b7199e19f480b90848af742ec418906318e113c61698d93080e312c03493bd1ad90b4e6b182d31af6123e6a98fd1080e43a462793cf194a065c67544899b5631dc20390e9279e33540cb8d1885a704dc6cc90e9080e31449e393cf19da4edc65342858af631e209bc053054e03042c6826f14a608cc0fd85cb026e353422483cf21d242ec41988310b8e1eb48178fd11866065c6144137854e16341188fd108920f3c09b8c61212a37dc3d787ad0b8e20c4680846b032e4bdc20286f50c3d04de7e88449079e43a485d88330b8e33bc0cb8ca880530c641e78285005204dc1698c0522ae20c48088bfe85a70c64142802909120b4c6008c031f9a2dda244c13706320a140148c1917fe2fdc262848f21750b4e18c8285005248da09bc319050a304c014c449079e358c014813709120b4c176915710663bdc6b28f3f09e24ec42f744f1816e17b2169cd63005204dc24482d30be51226a0e883308920f3c7298d64826f18f41e7813709e2455c1958489106113c631e832b016e2ee209bc63d079e50744188137065612268088d50826f507441a879d1062) (ReplayFast.packedGroup 6 0x327a09fc069038d036e661807f80fe036c20284071db2353206dc07f029623cc6a6833300fe052c77681b7034a1374811900501b6024c19582b303c60bfca1381d31dfe04fa17fc09907de0c6435a940f0aca16720a5c14b05660ccc03e807f07de0bfc189932f19c10c4e1a2807f02960ccc15982ff284e350c0d2807d01820fbc0b9932f084a35442b9832d06250d160a5833305660bfc8f288330f8a3394a1392b31a850bfe03f83ef21160a3404c83190d6a41d468e8e330ac62fba159c07d0689052e0a580b718920acc03f814b06660fbc04c8069277a0d6c099942705fe350c1e88ce086b701a403f80931f4e503c76e8833037633bc75d8ce119d2174c20542b3829602dc624814b01320ccc05b835b284e350c35b82b286b70fbc18c86b51f4e15944188cd9277230fa0a5c33300fe422c0d2805101260d145d08ed9093238cc060814b175a119c25e835b04564ccc2cd435b87de02648ea8318868b036c9fc433381b635a2189d2b914c90c16312840a85ff3b6404682fe827f14ac28840db80fe06947e8830501b60ba468e40db80fe036c1828333027e0c4c845828d00ca386c12e803908921222199c2e91aa504fe03f81a500a24e246a18fd1027e422c146809301320fbc05b831905d234746228ce107063d7c6ab87af08a61f149598d5086270ba45d0430580fe06947e88093013211241f7831906662af485091e5060a0c4a199c07f034a3f441f780990632024c182859d00d24ef476e83139a4a114c69443058ada1ae42c540db80fe06947e883ef0132173409940cb88a6359203fc09907de01fc057c40d002101fe06580b700fe054c1f7830b015e036c1d9835b284e3d4c2b18d71174a350c14b8bee81b7032c05b807f02a6036c6b88d2320ea2e9206dc30b015e0fbc7a9856300fe054c8e38d23174a350c03293670f361f5414792e6819701fc1898c64815f0ccc03fc31300fe0c2c22483ef02a602bc06d94270766350c182846b10663bdc75d83f3016e11242358831103e20cc77b94271a8606345d590d323e6169c0658ced23b23dbc8038d7681971f1477b818d079e132c82e8fe122564acc27a862f0dca11cc0658e06860b509c6a1844906d6314206dc0db08920f3c62283051aaa1ad47d388331aaa18a46a0905d0a110c1622491c71fa2350c0b6819719c211ac2658344815f054c189807f06161124057830506f602dc61f914f18a10dee22483ef1ea6158c2358833106a3bdc75d879d06f60a348fc81a31a860e1469383f38d6a0a121c2c0b311122eaa1bdc8331d760fcc1c28d26860b168c1bd8d1c815f054c189807f06160fec28791c7012611241f78f5308d620cc3e280af032e350c1828b9719b24284694942925663492182c44908d620d43ce88331dee0fbc4448b8d1fc2121418240af88920fbc23588350f3a20c440f88330f8a3d4c2c191c700a2024c05280c10cb619846a1818d091e01949b390a123e634a42d28467095e1a845188727112202bc80f8481280d123e1f7848f175a45c42d586b1151d123e23384af285228c43938ba7203e4acc2728b8c891307d444143fb8b46112423588350f3a0fd668e888917410ece7e882a70b32044c7cd8f53011e473a189c3131ac50cce03f8d4e862701fc19981530a760fd40348edd06261ad47d3940f27ce428c0178833036e12ac2d28ef71d7601b41d99427050a350a1d9c2b100d24ef49e78ce124b2065c06894171ce604f45268da7086e110417d83b30d4d0c4e03493bd1f2a4f3c18943f582a60ccc03493bd1f2a4f3c2248313036e036c8a7858e862706dc18943f3906620d475d879d11122eac1c2c6b51c050dee5d090751aa90cce03481531dba471c224846b277a3e549e78839106206dc41687ad103e37dc87182b10b4a350c24786311aca118c3ff86a7288a1aa43ae918880ff01fc6b1411b816e312a03fc15308920f3c2358833102a046c03f408983460b6c045810c80ff0ccc03f8088866701a40a9807f01b611242358f95279e4ef441981b7102a3e942c78449284e350c1b5831389fa33b203fc07f013211241f791c7002211ac4198ef7102a3e9418983331fa202dc0b681971a8630cc265873b09e90cce224846b106620547d284c9062711242358831103e1eb441c882d238e01a47ca93cf277a37dc60f90e3036e0ac42d286b906663f440cb8d43091e33a4318846306261a9a199c0691f2a06dc9de93cf01b6163a189c75d2671046e35a856907ba3aec189407f80fe046c1998ba515f20d6e35a8d7086670c2c6b7811b82a601fc08d8449079e2eac35a8fa70ad220cc75d881507ba0c4e31484ed206d054e1858d6680ff01fc04c83ef00222e9408dc6b915f101fe04c83ef002211242358833102a3e9455e831302da065c1998b8d089211ac418881f106620543e28ef7079e132c7f0905d0b8e13d438a856307c20004001807f07e63fec0a985a702350cce40a8fa5172d0c4e7e88b96861702641f785cd002109b631e80ec83372dec1958ba081db0cac62440c988c609b2062c4e107a900b60cd85931c6605048c1805306b61214775840504023f5c0608e3307b203140649181051a2e8c1ec8449079e35ac35791d3266e4cfc84f883310621b8c6a185ad103e15e439a90d310c200b481b40eb88ca4ca2064cba3193e02ec67240c59b12)) (q (ReplayFast.packedGroup 6 0x11242358831103e2bc425587ad00d202a40db92ef107220b46bb84e308c6150c3ae819a80cf010c00783ef0616054c03380c10baa0e145d5406780fe2e04224807f2142329c11f8ca8808702641f780111f4e20cc77b8ebb07e6003c20685bb0235008e262917722c1003e007809907de02ba007c04300ce312c05b800f0086054c03f8d4f1942071c5d2400f80ce010c62580b700aa010c5d280050086031c0a980ef0b9a4f7c44480390f36021c3ea80db026a36ec0988d43059603a4007802281df01fc16940c79a66010e021806702a6031c07780b7089211ac41988151f4a3112077c0c7089211ac4198835102a1e747d283f4818f01fc22480c708d620cc40a80b718823e7c61340c780fe112423580c7070a43a45cc40c796fe2af4648404380ce143c0dc814b02a6173402a8067000a01fc22483ef08d620cc41a80870f3a22245bd8bab0262350c5c0818d0596010c0de8bad018e1ac42d5800901de121489891710b2a0bac3618b1e837b11542578ba709ca139c0de91cc8373019c0a9814b099201fc0dc8b9721420e1464c41b9889201fc002846b10663bdc02a81b9173e2de45bf8455095e061c5ce84e509ce3e440ded01f1ee506e603f83851919066e35c933882df11546a84067829601a400284491f2a11ac9de81b71062207c57883ef013200440348edd1ad612ac03384551ac9055e0988d4280cf019c6bb414b81320fbc0088449229e3482099c3731951032e6948e171aad031e76e8bac81773d642c085931a0e0fb2059c56b283d008e147820c800b339400280230566020c8c18d4302e60f44059817300ca11241e780c7265a4d7405d80370d6a1abc3cd87990026021c40f824b21a647cc1668473048615542d8886f10ba134c21940b3a306350c03e863d00fe11241e783ef18520cac2198c9b099e328c05985cd21420c3c65440b380fe014c049837b1949020e03f809907de04cc35a9075265a3232002c08300460acc04c83ef000a460c0998fa710663aec05992b7016e0a342608c3e8167460c06540058166350c011814b01060acc22483cf03d618a40cd926b09a6134405b832d052e05bc62991d3106620c475d8e1325c6055c96992d1051206f40dc82410e7a154c00286c906ce0b24401419b8c7a01fc5d6819b052e0cb435785b52412002c76e8293805a15ea0f5c0b30046052c8f580830c7a0acc1f7850f01262e9c0cd8f112262164c18740b38046020c04c83ef02663e9c4198ebb019602dc61f80b30981032e5cb862905260e5a041c02305660fbc04c81bb281e0c648c183d11a85008e6b4808300aa008c2e682b301264e246a18173029607ac065850e827f40a488784708197031c1f78f5f027e1ec441190e3019612920f5c14b0106015415993891a863f5c01185cd00fe0fbc823859505d6030419d834500ca4d7480e879b03d634a21a2c5cd07de45c45cb8bad059616ac2148b0e8107008c03f8083194e35541cf804507f5020e041804900460acc04993891a8605cc05b834b018e10941a28c44884b011462483fb9ebe1ebc3d887ad102a208c41883e121c6173c91c434b856601fc0498c2900d24ef476e8488868b3d7c09f87b11aa2208c2298c1f1aad0b162b6921084f7326c646804721f615b4654921107f5020e011807f0106109465340838566008c162918300a601fc0498fd1054e0304041834b1a8617341f7842717420114196834504f62eb42d591fb164e158c95c8fb6868b114c1a292f9174d020e1598023058a460c6a1817300fe024c64d8b8100760cb404190a102aa122665483fb88a6328a162c07f058a0fec212cd55038e2eaa1fdc07f058a0acc04983b30697071c80e834b08a6355a1d9cba1172e011487d856d175a48442298ba6858b326c5c082c51919008e01183ef01320c6402982b300fe3f5c6538d7b2762164c5e483ed090a02ea011c3b3073e143c1f780990632008c15943b385660fbc04c83192306350c03f8f5f0f5e1f140dd8173193e031c1968150873f45d4628437b805a164c78883ec868b18c464384ae85a71ad41698ba485ff16ac1cf42b39ac6046e0a581530b9a046c1598ced0d6a3e9c418881f070a2e3405b8c3300d23e549de8c1f21624f9c87181b719d233bc15884ab0b4a131c9c742b388920f3c265846b070a0ecc41990371755046e67282ff08920f3c08d82b32125046e0a5811b06f60cce1c28ba08567132c77b905d0c4a0aca17fcce502a6052c22483cf09960ccc1a282ff1a4d0d161d98043018e132c1a2435b8d6a1ac46bf434588920f3c1a282ff17550cce0a5815306b60ccc1d9d3cf0a1d0cce1998b97070b00dc282408380ca11243e387c90f3a208c41b808323e6176c2364333812611241e7846b279e20cc41a8ef70f8a41743ce8fe1205218944448485174e0ccc5bd435b8296031c0a9811b1a3a010c1ad837ba79e168a1adcd1d17420d1612e9202866744c4232903f07a90c4e37f913085ff4ac47d342b39fa23e6c2cc816d090a3e5c8ef41d399363f34652411b83a602641f7801101b60acc0e3811b05fd0c0e31880c908c619b41ea83870e96137c9fd8236838f071c57c42ff80fe16a2159c4f119cd074e224809907de00442358abd21d201fc0e98b81016e30a20e9d0e900fe4f3c63e41c780ca4d7409a87991ee2207c181414b80fe) (ReplayFast.packedGroup 6 0x20cc77b92fa82333a4c0c892d881d318c40078113080a3e6c2cc804d054a03143398f890d5243dc41887ad1e6e06dc0748011000a128c23c847b023205b40b281771ff90466008913d193d020e00780831fba16647cd8113080a35ac008800f000a112431880c50c6202ec26e84ff18fe0462041c0831ad503a67cd849d092a3f1c2cc821a8107003c008844901d2350c3188f9b090a044c20285990312426c08c87310106312c0a58ca081d318c40078113080a004422482a50ce61aa487b88330f4603a20a5cf9b093a119c04a813388461d5208cc6670cda1aa4146852281df2a0c53840e98c621664152866d0e623e6c089804d1f12121420280831dae50cc61784a308f212ba033cd4d1ad2019c20380110086112408c8d4280cf3534008840700ce0cac6b892e918a1019e008806701d203bc08dcd43080e00442248119852a3b2a077c00f04de163435d82a51e6a0e9c09b908f070e4544203801108923b14759909b194103a66a6807f01d235a40088043233e4bf2074c07f073e101c008804304a203a46278d7d1a86025423384af0c620f1c25c8503288a062453840e98022010c6a186b9052a4ed203fcd4d00fe0042071c0111d8a0104007844904ca484c868816d030606242b1848519424df46a140db8e9e50da065c005017d031e2b48300818b0a9497940bb895e02fa059c4e7211100be04a802e815f006482a40a98c6a0312007c00f002102764198ebb283d003e690800f0d72112420693208107062c63340679ae63b146ab400f8022003c6904043880e0eda007c043001e019c03fcec51ac5019e203844904a21d3c6a1829b1d95010e00784070f220f64002839f17e24bf2007c005001e2fea016d0e52455003e007802d1ad500de23588330f4642046b1402d9a4200b41ba8449007e1acc98f402d9a9a348401f8291013a1ea46b388811f9a452c6ef8d688053062c86c400f801e00440168d4d1a4200146b38037055635a402180291745010e85387a50f3a1e8440f87a90fce0a7c01f86710892103c0328f3121a6020412d825902320b4201bc03f08920f3c6b1803717463f346b4818b21021ea43d087a30fce20cc2288d6503ea18a46fc8f790ffa0ca415884cb249a339201bc03f0892103c01b8d6920f20a3476440378892103c01f829f0d6e4912014c04f084200a2016c00f189100a6233809507ce0fa424b857f1a0d003e6b38011001e35347e68d690892348485387a310664e1a008c00517f5003e00280a70179001600284071a9a0014206840f01320fbc6b38ba327620c62002c0110052003c002819f00fe024c04c83ef005a00dc7e8831904f60ecc0e3901d1aad00de431802d8052003c002819f09ba01fc04c83ef00aa00b431e8fd1272a4e2415084971a8617340a0842905d6411c01b8185068a04d4504403799522e0498d8c8c805b0fbc0078005033e00a402180372306350c0c2802d0b9a0d6c35f842914e900b6014800f00fe00b4253857a806f010c014809907de0c640338bab1afe349c01b841080cf0fbc007802901320c642e690470ac600140cf91f9051a020c7d38bad01c620ca021c029001e01fc6538ca917021abc04190a10525004605b8011189100a6008850f0022003c00284dd0086218c008800f000a13740148043895e3122014c00f018200a4049805507de00be233802f064500960cf84dd0e9a144432e80251fbd00be05d84288053003c00284dd0126067c060846707aa18dc8fc801107de070415685cd208e3dd40144011801e00140cf807f012602641f78069002218f47e8802f008614ec0248eb127120a841468d4304f63b7406540458d66355a021c02f001e00140cf80111fa218f405384dd00fe02641f7805523f24e540608fcd27120a3424b8d4305d60a8402181850d861ae402282cb14c1011617f8d28808732341c18ca8805f00440078005033e3f441f7809906321ae4008800508aa01a46b293751fcd00466b4800f000a067c29d8049014a0a34034814909d611241e793bd00223e9c35a883327ce00bc2d38ebb0c5240dc326864b0e2e11d426a4011801e14ec03480050022012403f8449008604cc314806727621adc05390b108da4254419804521a23aec66f406786e635f2021c00f0022460c6a18005033e14ec02480a5051a024c1b7840b0c4a1adc224846d10663aec93a4011802235a2014d01323e10046007853b07de026418c8005033e0124052828d00d201fc04984491f4e1ad476e93bd10663aec0148011251a02cc68e4029801e14ec1f78099063201a435a8fa710663aec9de8edd000a012404980b31a5234942058f110c4a3b6a008cc8d1952328c1828396801f358c04c83ef015e003c014807f013211241f7811b008602dc008846b04c220c43d6881f185201fc9778f47194e328c22a8ca88087046c00780290086112423588310f5a168c22480a725de01a46aa80ab02de4252007c00f01320fbc008840d023611241b585ba8053010c03f809908920fbc014840d08d6019c1308abd1701019e199807f1935004e06e8012808702641f7804300ce0044206800f0236143c206844908d620c43d688331dee4bdc03f8069015206dc06385991f360a9c089834f011e110431a8fb1046205ac380833705de0b9a063c40d089211ac418881f1e8e4bdc6c48d7f081a))) (q (q (ReplayFast.packedGroup 6 0x96c12c820320dd063e9b384190571026e04d8d2082e330d40d0409b83d602dc0f5809b03822fec0c78895012a00fc8cd81710ada359a0b8cfc924223acc0b8845319d1063e0f581c1012a08fc0c78d4c847f09046a6418f809e09b204dc1eb000a063c04d80471ab222545fd823f14ae444c3d2881709ee36e211fc04721021e9440b84f71acd026e31883eb03d6119c31881c1112a08fc6a9818f1aa2353c04d8bf684f7357c7e68d8e84eb112c90241eb83d63122139c7cf0f9a1f143d690ec83d707040f588951acd07ae0f5841315da20cc40a928b1a4107ae0e080bf1a9a024c02481eb04db107441241eb8c62024c7ab889500e2472c20e847903d622aa132c04703ed026e0c5803f0896026c86c909d0f521f5c132404b80960332132c2910bc90946013855e84870bcc7e14241912a01c48e5841d115601ec23b81d2847f016c8fa4177891605dc74e423d809204c210dcd5b279e338a106c3c7288a028c5384101820213a423e8c3483ef15b420991ff146907ce190840283d701ec0e9ce4b26f609d417984ba838f131478a9160838300146ac41bd8c623ee4a1484df07da450433341b9854a488a0cdc4231cd906463a284e8831f13742574177a2de13e20b7c0c91d2a3e4a0b2c2a9231d05367b081338846422208dc6311f1204cc3364117839a073c5298f3b250e488a089c6930a664892071d21b01c50406274855f090200c2071d3d709d21b3c2d040dd81a6034427440dba7ae0f52066c09701a200c203fd3af0d4101a63338067884609cc3aa405b812e40841ea4043948e29142f18a48806b44c433386f9026500be2af803109020362009c467012a1a4c07983b90215004617684ae801f4ea48984005800a1adc03480050022103c01a844902dd00162248069081e001403f806708d500160218005001e0fbc009932f00b600ba041c4bd06c1016e00980830086003c7ee8d62805f020c6dd4013801e010c02d8593005e327c00980658d6635aa02dc02f00ca016c065c35b1af5016e1f780690022003c021805b000a383c84f82570b4a10a435e94310bb23702032c043000a4c94007402f819603340174013802201a401a8065081e003c021805b08920f3c707888b08da491412b8833106a0a34119879d03e6004a066c00f0b02020c35d8d63055e3122065c00f008600149928d68805f003c021808300b600141f78d63005e31aa041c069081e112484180108027004c040407f80220194207800f040211243d087a50f46207c3ce8833228e3b9c23685db060d019e0088ee91c7600d4032840f08920f3c4198831106a1eb440f879d1bee3cdc8698ee7010208f408b83a3061a0a0413e88010f1611d40a680dd0199010e6a6801100d2103c00782010892010c95d806704da010e065811b002201fc021839e80d300145d14067a5fa0c1c3228364807b1ae46b7401b9c8a006a002c03d000a3ca4007403d807a019c008829925fa353201ec00f000a3ca406d4005807a350c0658004807b019c0088113015900160028eab007a00440078069031605c4041929d19c9020e0268eb30106312a034c06724fa019c008844902ca11ba002c067002200146a180ad03121e8c54c88331f4e354a002c17700d2019c0718d53081a503c0028101277a06dc0dd816d003e3544a0b8ce082ef019c31e8011089203a47d392bb106631143d1806b020202b46a1410180ce112400892bb1d5600f4007804d000a062c0b88d4f09363382002c0670892004495d86b5081a0014080852281d3354c1958c4e810701ac06892c501d100f600780831e52019c0088c9f007a1adc14c8011089249142068d6682df0a6492240cb814e032a0b2d34f1065044e3d188331f4e359a041cd4d0106038e033801105324bf2041c0e3010600440c18cb281c7004454c8d4c81b73534041c26d00cf35a400780e304de036c2c681371a86020c7ee806702263532071c00f01b6020c7ee83ef01c6103474b40e381c6350c00780db01063f7403380110892044c6a986b11dba000414a92448227004414a83a481c7003c06d80831fba00440218d4c8107036c0338011001e112404181131f9a1014071816f0d623b7400092450b32044c14a8d43011e04da071c1770107036c04181f701c6003c2c6826f026e00440c48d4281c7003c2c6826f026e00442248d43052a3b1c04f408381c6101c04140e380220594071818b1a9d038e00880e302df062c6b740e380ce1ac4071416580ce05bc6a98a990021036e0b280670ce2004400781910b323f340cd81b9031e350c36180da8373003c089840500221acc89e419b801e064408984051f9a3e6c2cc83d902ca019c33880110892074c3588edd20ee0004a118fb6832305940c8819b1a9a00440c780431a85066e0b2806719660044021919f074906460338d4d00221acc132416582ca004464f81911ac505960b281779f9a019c6b3816f8022103476e90a500023d220b2cd4d0022101c9cc8de68297006c86a4083881a365a033c067010635a2074d285211248d2041c0831ad6003c08984051f9a0044074814b1fba350c0b2818f193d05960088c9f227a054e35c8d66829703a40088d43029606546b1414b81d2350c6b18631001e3e6c2428113080a00448e6814b0d5219cc146809f0a4e1e820a5c00f1f361214089840521ee) (ReplayFast.packedGroup 6 0x5b401c81bd04ba44dc41988351dee1f543ce82c709e64d349b38563001608440728c9e837b35d465291eb19d505260e580931f9e04040a48d4f007210546b682c51add05260e5803501263f3c08091c702920a240d0cd531936106489b8135224905260498fcf098600e415491c70c6210540a486a90d72215c0c38ca4829348bc918856d0916329201ac005006a356208dc09b17422ea4023856d0d7248ba01ac09b006a2e8a080c45f0c621aec2dc93aa81c7011c2b68413245d037e44e8fef066d02d65d08ba904ca2e9a017c45f00f622ac2af802e806b026c01a80c0805f04b4017407f885622aa034c09b018100d604d81cb01263f3c01a807700fe09dc22f863100d2015405a81d72852137c89880df037a128c0a087010de60f1c1938073080609fc2978127049a1a9a039c1d708be1704347807281bf01a40e5809308be015405a9429023600d420b809b1f9e01dc03f82770c6214b42df91030a5e148434e8663078e4e9c080820c816b072c034805500ee00d40498fcf01be02d4071940d0cc206bc8fc40e38396024c7e7803500ee015406f845f08461c9c365807f0c6219d4351802f057a0bcc1e085470e1a2dba05ac1cb01263f3c01a807700d2015406f845f08461c9c04d807f04ee151c07186a9078e4e9c08080b515aa2b4c3bf8abe82032b14073c25d17e9038e049805508be3f3c03b80df08461c9c36593d700fe18c40a686750d3a19ac2af83f922460f942d98e2f2329037e22f810080d301a404d81cb01263f3c01a807700fe037c72a868f114e14c49ce40df80d2072c354809b01263f3c01a807700fe09dc22f863101c615240fe80670cda0a3405182590ada2b1452180b5a7be02d40d08d4280d3072c0498fcf006a01dc034807f88be16e443e84030e4e5042034c1cb006a024c7e7809b0c6201a40eb8417066a0374146807f27ee2b1420a8ac681bb19a4741924a80ff0f1c13b807f04ba33ac6a183bd01464a9203fc28d078e01fc2b1881301460f1c69f8a3e80ff199c3aa86ef0146291c51f8783149101a60498fcf08be18c40718068806b026c06081cb00fe015404d80350d7609dc0498fcf09c6117c318807700b6152408d80a3041a037406f825d031d037e1e39445157d037602a84e509ce138c29680dd220637541218a3680ff00d435d81cb01263f3c04d807f0d52037c6a991c91889037e35484e3029200e420a80df27ba3e1462540df882a00e4917856d01bd02ae0288197014901fe04d80350d7609dc35481cb01263f3c271803903fa105403f816d01ce02ac20a854904ee1aa401c823f27ba084c107423fa45e15b4289420f9b16061466540e780ee117c073820e83fb15241e382891a7e2afa03fc0350d5200e420a807f0157158c917407f882a072c0498fcf09c600d42a4809b0d7609dc35484e70072130c22f80ab00fe48b43988f8709f607f49ee8d6f042715b456741fd804648bc86d856d199901fe03b827709c6130c14680a304b215b403f80e789ca139c27180dd00a23f2ca03855d269502ae0e580931f9e00d404d86bb041d01fe10993dd148500d60e580350c62024c7e784e509ce138c0a4809b0156039c2b18e9504ee07f403f86f70dfe1bf43358f1b051a09f414482410832353c2158ac909de2b0203fc1fd0396024c7e780e72466155c0498fcf09c6117c31884e500fe0be425d8c3483fb072c0498fcf09ce18c427280e71d2a158c01a80ab09c608fc37b86ff0dfa19ac78d828d04b214dc0fe423f8396026c0498fcf09ce13940738e95006a083e8ac923283fb36040c28cb481cf072c01a80ab08be18c40498fcf09c6052404d8667211e0a3410781fd24661be437d84fb275a09dc11f828904821ae45668ab701ce326a120cd831b3e064c65c423f84fa15b40c7420f8c62072c33380931f9e138c22f809b041e1be427d826d0a9209dc0c7825d0d722b420c7c5131add00d622f86310126016c01a40ab88be18c40e580931f9e139427384e30292130c04d818f0cd2492c2b18e950dee1cc491985570d420ac48ac80ab048209f47c58c4a831f18c40e580931f9e1394271814901360a340c7825b0ac608fc79782810b7e48cc37f86fd1e3609f405182891476350c1658c9a851309746a9427d9026097413e428188be01fc17c8a37186909f640980df27bd096e0c781cb08be18c40498fcf09c6026c33381fd24661bec9d6814904ee028c54586b9007a354c35c80df989e037c6ba41fd88be16fc2b081fd00fd063e0e580931f9e138c261845f0136028c0c78665041e1be437d84fb04b609b645885b9057a3cac43e425b84ee2a2c35c803d1aa6084e20a90db1949083e2738754831f072c0498fcf051a18c404d8667047e138c2b182592682138c2b182590072456491986ff0dfa3c6c6a891e510661f54109825d041e063a109cd83042632e212cc039082a204c90880b4815718c402d84e524663a542ab86a105620964227805f01561ebc3d88ef70f3a4d9c6d190ab1b3d096662c8c5d18b6106489390aa848300e420a83e11032388439883892156121424584fb199a08a4618423f8b1215f4101d2331f9d05360a6866683d7112c2278b9d063e2de20e5c09b01850726255851883431cec01140df882a0f3401c805f23ca3df4419883501be07240e588150f3a45341f090f5090e)) (q (ReplayFast.packedGroup 6 0x27c0c08c0683d71a4c02b4195a0b206545b18783167906563c0877d167505be038845f0d1a389c201413d88be12cc26f84030d1a150a09dc4131a9e0654606410189c24a82025c45f0d1a2ca42014033818601c4019804b036202fc036c1cf1bc1012e019802f00961614036888d05c20ec409d8f230772033e2a683c701dd00ce017804b05c2161431880330362025c9198f5680af2cfc9a88b630eea2cea019c0c30066012c446802f05b23e8c02b845f017e042c04a900d019e040202bc02f1f4604f479182d9017e015c13381ea80af02c416c807100ae00ac06792af05f601cc12a40578a9a025416c8071078e015c22f8f33242e100c34680ee827b0b6402b809701a23ccc17d8a4b2511012e025806d009605bc09e81b082df012c061816f005e04f479183b91f460f1c05f808f0116075c891810d0a924e8c077416f80e200bc02b845f046a00ac0138fcf02120c84452413d839e02fa025c631005e015c06180711f4600cc1e3813d0362025c068804b1e6602d407f820d07d615241078223250e05bc71c86f9066e48b4927420f9f4608c471c8663066e05346a1420d805e030c318813d0362025c8738f5683d7023c01c413b81a248cc0b440338186117c318803300e2072c0f54033805e00cc318858502760b8416c80f7020e03f43338eff00ae06c474580bf25ca4b3209dc02f00ae030c03880330362025c068804b1e6602d409d815b1f9d05360a693d9166105360a68359069a2c820a6cb03068e2c1a09dc1b101a23e8c22f86310b0a38e406f92cd0df2199a08dc675057e1a8a037d19b1aa500ce22f86310066072c036d277017d00ce05f802f00da030c16c80330056033c17d900d250e17040374033812a00bc03682d90782117c09d8feb0b0a0074080866f00663c94791854d0236350a09dc45f0c6216147cd814d0cce125409d81fd9d7a1a8a09ecfa3027a4a1c097c07100ae04ba09ec057046a00ac0fc8109027a3fb20d0cf67075a4132036c63108be01b40e582ef05ea0bdc01781a100e207ae6f080be83970ee41da86a28343015c13c823500564d5a09dc6f91cb901b603691f5018501b6017805700da030c0389287025f033c6ec813b247a04ba036c45f005e015c11a802b03f2015c0e581a100d9072e91e82fb034304f4061416fa48e04ba0b3ca7514de1e0c53b4149a6fe2dac5ae87791671010e02181490be24b0a0a4ca910bce2a3208dca6714a20d0c538410180ae3ccc036c2fb1fd637641fe806d0855026e04d8ae706da2c341a48b2481cf2d1c5a58b4104c61df45a440e581ca039c58c83551679039e1b1835d160d03965728af706b22bba05ad12f22ce3be204dc3bb160a2b9a01cd2171fd622aa019c0d1012e0b8416c923320463f7c7f5822d0cdd00be0e081cb012600bc2298fcf0202072c01786310126114c04d80391a6e02d41548a4f25e61ae401980550ac6039420c8d2504ea3472072c1eb240e2e6205ac03901362e5c01c8d370832072c0498631005e48042298d431a4a02d466c4069974e2e345c09255027d00e604d8ba3039600bc034863105524bcc2b181650d52293c02a91c700724804049845301ca097420c922f0341039607284150379039665c8da30f8633fa034c0690396024c7e7802f09b2136c0728405082a10649c98d5281cb072c0498fcf0c6200bc9008077013609dc26c84db08a6039402a901f07da152c280849709fe3c241e38f390cce440c1eb80e7078e350c0948cea81cb072c0498fcf0c6200bc900832f013609dc22980e504ba1ae408d8d4319c20cb41e38d3f1571046e12e80390ada204c902844b051e3612072c1cb012618c4017920108a6350c6758d75016b112c23588330f8a4aca01ec74b0cd900d63968336805f34840e58093013600143188035238e0aa4017846308aa03241ea84df016a00f40728bbd17062e3c19c8167254e2eca072c03d039600d4154802f016a118c049809b000a18c407280550292046c6ad4149880a209208dc09307aa137c6af86b908e220cc77b8b4f058d03960b38d5b238e039435c8471106620d440a879d1f1a4d3409a8cb081cb32fc8ed8d9080ff1d2c36b403d8136072c01a802f00fe00f415480b52502046a01ec035005e01fc0e582a9007a02d6318809308c60f5426f816e80ff072c318809308c60f5426f80c90552471c02a8f89203e4daa01ec07f1b7200f46a780390452319201ec1cb006a0aa4017807f01364f746dc8419007a18c4049846307aa137c0648e550b4a16fc36b874b245a158c2fb8793107211c203fc039039600bc22a8035238e026c03f9281016a097435c8f85188a00e42b6922e816b354c65292a719d501fe04d81cb006a00bc318809308c60f5426f80c9055201dc72a85bf0dae1d2c335868f114e14c403f402f839600d415491c701360014072802f177a2efc5c184c5016a2f0483c8f9316ca2ecc2b18731145502d68e38b8304ca1ae45d9916100aa20cc09887c520522e3a017c09b039600d407291c7016a015409880c1005e10145e291e510661f145c09029171902d60498fcf020202d2072c1c1039600d48e3809301363f3c0808277029203042a4802f226a03949ee84ad142500be03b80550262024c7e791c7005d039603b80550262024c7e7810109860aa48e3863101ca101401740e5a3f2) (ReplayFast.packedGroup 6 0xb5418e80271f9e03cc039865f0702019c06e814502a62a02039c1dd00fa0a9403c9165067a11f423c807280f3077403e86d31c721cb425d8073816a0e4c0d680b7186e2a945088aa70f7e2a6a037c02f00260a9400a806f044e086403980791d56033a03cc74506620e32039c02f0432117c31880730e8a197c85681fd019d01ce01782a50432089c1c68eab013d01be01780130a92161400a804d08be01c43188e2900f201bc3a2865f22ca072c4eb899503d20ff4046815300e501be0178013054a0054714806e80f300bc2c2859700f601e4152845f00e218c404587450cbe42b48b286750d460bec06a833d01ba046c75e84af045a11e41c591670359037631880b70235022e01782a500df1524857808b00de015a03cc071009a0a9422f82ef230a0b54013832700f23f3c3a284e908fa229204fcfcf0e5a033a03cc2a5045e0e34013833d0e5a3f3a01ecb5d013e2d7a00ac013002a01e4318802f054a19b43a2874b0b0a1b5c26f803c81a719bc05ec74b272d01e600a802f00220302034c4df1445014e18d81b8802f223471e8230802b005c00a802f00260a9431880c301263f448e380c11f9e0e0454991df215e158c2cc86a900d210140294069a612448a029c0692796326c670813f1aa100562a28017002900f63188f57095e024c05e4017805e004c15285850c62025c7e784e509ce48cc8b2803c802b00bc00982a50c62034c336874b0e8a014c00b8fcf09d211f423c8f9b085622ac00a90bd00f23c6416a941b048d005e00b802713ca08cca0d90ac81a700bc009859901ba1d1432f80d322ca3f3c23e939d018103760178013054a42bc0458fcf0b2e030406f8057111a1c241c682ef0e5a0cf2069c2831329022e00b8027147a077a039cb39155a079c5164053911a38d4118404b876249da021cb6116be1dd459c4013805e161422f86310026024c7e882a71f9e012c029845509be03240d780dd22ca1b5c8ef82e10df2010c0458e7080a7004c017804b1f463f440498fcf054e161422f863100a606bc1e3854900f6139c0ae859701ba477c02186fb0df2023c8b9868f1a8601cc9cc810480a700bc0498fcf054e117c055805300ce42bc0378a63078e152402b406788be01c47e78423019e459410f80d308fa02344554053812618c403391de809700bc025801301263f3c060801100a6197c1e380df0a92298c02b40df8d264d0c7954053805e16640498fcf054e117c318866b0846459423e939c8097004c0498fcf005e014c1538fd108be18c48ef86690846010c7c387551cda506c71e86d9217a08dc77f804b03f221dc73886310cd20f1c0178201000a18f433880c1035e056c1f588a70a921a3c6a1807301be08941aa8b3681bf01cc06f81130a9e17442ba90090b5d044e59583491625037e5978349162d033e038804d00620c947e74013878e037c061802f0026165c2c280cf00f606cc5318112819f02fc06f81b50a3a004c7148631030200bc25780111e56033a08cc071009a02444558219025a4a1a06fc3c701be030c0178013111a01c4026821f019a04640978f23017e025403780ce825f03dc0974119802600bc06f845f02323a0c7548422825f3aac0184119845642ba069c071009a165c2cc80d3021e11e492384bf07fa009c047822e81bf00bc06f80130b2e161403d81b081bf030c01780130b2e037c33089850e12044e01785850b2e01ec05f8f23012a0044037854901dd037e00980c3005e166406f9169130a00bc097863105f6060405f40df88be00bc02685970b32087452c808d017e45cc891809500220fe2057c01924f1027e3b88b6080f7025c101406f80e2117c34683d70805010e331819b046100e65918b0b069a2d0a019c07b0071004e019802f0026010c061808b00de198c11883171d1901be00980330086030c046854d08be45cc34681b50a3a0f1c5aa40438026030c0458033005e42640da804d013e05f40468eb900863e8c1e3806f02cd004e01981b5002501ce5758ae506822bba009c6310026037c331802f015e030c026803304d63a3411b80271eae023c22f91730226019c03980be8227037c22f802f015e030c135808f22e61a3c13392c7017d037e057801308be00bc061826b011e037c0d083c281bf00bc019826b1d1a3e8c0898d4301be04ec08c8be70326307206fc0df031d044e017804d08be45cc03886310cd200bc4558e5f0066044c09388df0445044e01782151156025c22a83f881bf1ae45888357166902be009845f005e02bc33182311cda108c00b8027046502be00991ad006600bc00980c3009a027c0be8fa300e2024420280431a1633146dc8d8702f2365a04fc45f012e066c04b845f0c6202bc7ef8f330846037c0b181cb07a61a2c3514013806606d4061802f0066004c37a809f022601c40268221042e023c68888ab02df049c0184113806605f40178fa309424e646b38a7914f617ac520409f878e00cc84c80c308be027c089851d02161a4c5aa411382de14745aa409f8c620fac2a24013805e030c84c803308be0f1c28e80bf0026027c135808f22e61a34039854916a9027e019851d078e00bc02680711f4608c4048828d080a12bc2a6832f16aa044c04f4013817e14741e384550a9a004c5aa418188be072c93b409f950a297c533834d1b0a112c23588330f46)))) (q (q (q (ReplayFast.packedGroup 6 0x48349b885571ee9023e725915e811b106c71f920d224615fc0a381e480e7118420d807707fe16dc9a480550d0d019644a8d7880bf108402793b303b100e612e8d28804f00e401380650d66017a013c039004e00442a48d790d6601bc8e38073033a2a046b68187194501ce6bc86b300de0aa48e3844d19d235446b681751946132c4284065804e00446bc4039804e00446bc80391b0a35445ff818900fd00e600880271af201943a7808d1fee20cc3d1881500722ffa032c5490022009c0328d790d66113403780731fee20cc3d18bff21c235b2032c011004e35e46a88065182902360138d9480fb00ec03e407f808204e203ec415240901e60c590e10f4e05da039cc0f1b3a458c0c58cb703322a02032c0410272062c60d405f8a963d940374047952e0ea478f4045a7c61d9c39383d48073010488990cd051a05b4337924b07c5009e0088027008a01e4032808f00e600e4225801100be350ca22807d054e34a402381f700fe35f202fc54b1ec900e6008805f011a1d7c6a183c7288a2d143b6876f27c623bc87e82ef0cce40e401c408f8022301405f844b000a11bc0458bf880e71d7c2a5807280730ef401c406580f2009c0088064811b06a41548eb1018101962a5806480f30114013844b00221acc6ab8057180a017c03c8d43288a01f403fc01100f20f1c0028d6108c2152ca228d43014604a45388cef030a10fc654407da11602dc6548bad026a06147854079812605943a781a9055210e416784470cdd017e2258c53038a3df45d680492712350c1e3944500be0a9c69480791952078c0d281db19de05cc5194079808e07140c282cb24a61f3c3e687d1010e1f543d6883706223f9c8f283db25c1017e02493891a860714758918102da33bc92984cf04e5011601380110a92011402f806500de01e46b9807d180901be1e39445167101965fb8d570ebe2d8403790fd0552511202fc06500be01e63af807280bf112c6b98c0518a64e6c0e2805f08de2eb441d80790fa604546a140659aae1d7c5b091a9212a2bfa022c549004e00443598065012a01146b98c0500fa350c1e394450e762cf447781490dde1d542118461000a358203ed1c7016e32a48ed8bac80cb1acc6ab8d73180a314c0e28f7d175a01e40328d4280f3471c11e8ca90f9633ba032c18d00fa0452013c44b002201fc03d806500f201040468139000a11bc0c481831066022c6a187a3004e3272046c04108de4364419818903061e8c6a18ca9004f009c889408b88c201dc3af844b011501e6032807b089600446ab875f000a11bc6a5883100ee118403c408b906201e603c868110560ac42d288a70a3e100a032c01100c9009e146802680ff00442a480690ebe1acc5b0806f0eda1dbc3b388ef23520bd41ca83b9165a1b445af8aff155a0d1c03d88a70b960efc0e181bf16b646ac122878c80fb214c980407b813202fa03cc46100ee1acc22b875f107220c43408887105616946fe840308620722039c06f16c20eec47790c7032901be5b087e5167101a60088d6a80cf15140a440578d721acc6be4035806a0cd404b83d480a7098465d404ba4fe032a019c4d906ed00be04b8248804f069c56540178c7a2fc2008c0050022356200ad1cd1b09004e209846c802300bc008801308be16e443e871d0d7618c44eb858d0b0a005413f82390c3a3b043778ff5150e1b5a00ac6bb08be18c42dc83148027004435d8631005e163433340118022004c75584528027004c01780110b0a18c400a83c680273aac00b845f005e004453485850c623cb47ab84db09b23ce48b291df065e152c0098d430a96053200bc02f002216143188015818a460c2cb8f390175004e170870103550046017858508be18c400982a5002a01c400880170a9a009c02983c9075a0eac97580690a7e04f403f4027805e009c13582a514a601c4025808f05f612dc4554027805e01341528a5303723ec411980270066117c03880bf03ae402c17d8f8f096e2292019c2a506063f4200bc631005e004c008801700ce014c2a4801508be2a5c02b80330756042a033cfd10702477a02bc053054a18c411881371f622234747836906f2477c91681691cd6051467940178026004400a806f002e012e038845f011e45cc455804b08fa3f3c2578eae809700bc152858501a61a3c05e802f054a117c31891df017e042c08b804b071a46841c8401788be00bc00982a500de00447d881370462005c2a4801500e201347d180730806128402b8745070e0b747e88483017e139484780df00cd01ce01782a5009a08cc01382f70c6212ec23e8f5680df004c008801500de00ce01782a508be01c4943826b0b0a18c40479173115600cc25a80d30d1e042c04992f723be06447e7406f805e00547d18011002604dc02682a50942294c22f807103720bec7d88231002e1524037840300ae1d141c390ad05ba3f44833806680df00440178013054a005c2a48015009a117c2c28631025612d406982dd0e8a477c0f5810a802f00bc00982a50022005a034c6310e8a0cc408040578cde1a3402b4067828a03ba008c067005e18c400880691d5e3d5a033c02f0b2e01bc9ea858500f6117c3188067075a0eac97592770cbe152461b8ab315621dc45574067805e004c15280150b2e01bc2a4858500f6117c7d1800515260f2417882fd230a) (ReplayFast.packedGroup 6 0x540069123186a440c2018035114e00640d1942704a200c425892af02be4fb488f801d071e04cc086401da84e0b7c07d859f2261006602a84eb1a863b0c0c68039003200f4051804303ba4fb4a0d911f029a02bc00e4043878a047c0928f6d046100f691e93ed2265006600c80f7023a03ec06540399d86015412882ad006212c48fc80f727da054c0a6403580221a3c34c93a7006a00be35b86b91af5003600a805500ee02547678031001a0c840958f5703ba12ec31c863705ea447c24a852d03fe087c087400d812a01dc02a8ecf00621184453927705760944a138d43066a003480683c10246006405d814d003b043c21182e28033007411691f9020e44c2006d42705e6036c16c800d09763bec07286cf0eb10056230807700da00bc059817100aa065c052806d012a059471b80bb05e604ac24e837124b1003602a8ecf097600c423b811a801330140458bfe800f001c20d93710b7a16dc891846100ee02542758009018601547778e3f241a02342fd85f903ca108c03984e107aa15743958725006203e407d80a5055a0e3c0068f05114d00364108a6b007900269b480c2800f005408880c3000e012c35f8019028235ac077844d119211a4418800d067e002494c805a801335ec0048ca6801b00346a14019800e012c0618055002a04440068d43284e068c13b80a5051a11c44198ebb0072006431480431afa0e5c69440438222113408240398d7e012c5238039089a04440828d68807300e46be401982ea33b2006c04b022211c44198ef71d760a146b440078186005400c8111008635ac077844d00b20cfc2358833106a1e740308007001a0202030c44d0c5a417402dcc7d001233aa02cc44d00aa118404a84eb1a8606bc0c680a51fa24f342359131106620d441d84851dee021c709879d0fa640ac27c80611919010e230809509d6471c03a93ff02de350c5a78485098606342798e21106e01642a6804280b3118404a8075014611c4354816680873f4453e827708e211ac521844d0bce35f200cc4eb08c202542a380c30032012c35f8045006a39048d68042806b151c033803d078e456c1c091f8803313ac00a80c3022200640de8d6b214a20cc3e281151ac9006602a846100ee025400c8059013640b47dc82f5006a4f5c862401988c201dc04a88a70032077417a80d7006b3b3c25d8031092a3e6c128401588c201dc275801503a2044445380c323b24e2c0a080ef0d2a100c259803500961afc2a68a2c806b0154098805b1a8644c40c684851d3e1e7c3de902b193d0056230809509d6030c00a804b0d7e01142a48035028203bc516403580aa065c9d380a5007a456c033401588c2030c02a81311a8613ac03b80950222151c0b1818d002a00d404d83af02b6073c0ac919702d1056e2308055026201dc04a84eb0d5202c48cb847110663bdc0ac844120420b1a0accfb902d61a54948409ba05a118403b809505820bc4129817e806b05040778a0a802b13ac2a380550262118403b8095114e073c0e68035030200548cb815902b600c41e58403097611dc8988f9b097e057490e83c10135005604a807708c2229c0e78173002a0584018418180aa06040ac815b00623ee41e5865308063924898418180aa04c405281730cae00c40b08fb882c70154098819702c5016602c86350c661a5484484031f363b3c81d803082ff100c767824c82fb00446b44023831a008a0bcc62d112505de7de883081af035c2014169a042423a06dc0591d9e12ec01886d5092a07fc16c912e81af17149a293d71f71016e2ca805a80330be409584030b8a4d1406d401588c20254275803502d23ee400c80d70c6a3f1c939901f080a0fb4242870122822d4c00a4035866e1cac01a417380560f2c0f983f082df02a49ff82072111059e9ff8b4f27a1059602c8e37092a12ea0b1d04b01a201dc017805908c20f2c2018e37092a12ec17b81cd08fe058a0aec2f305e23ed209ac87b0c9101d624a8ffe801304d403a800880b73f1c02d40238e6e1adc011415388460b8c723913081731ad405c88331dee3aec142414b889a1abc1af4075a0a641c49a64009830e0022031c4c508b101861478fd900ea0d1c0f74009826a414c20c8833106a20ec043879d0fa640ac7ea80851bf607c4246800900c6018412f839b1c02092a0a3c2db034602240a5414589c64e32081c41d00e2100408191ca827f183c8fa413d899605fc87590ce8253112c094413b8d8a0044361413987fa00840b7413785ea38aa097c04f1f9a10748e591f500e216542518477017a10ec1fe412d85f2074a094c44f18e5031604980c4823708748984115993e40a46724113993e1f0c67240b3a84e0154049819701a23dbc96280b307e1044620c8d668217453c68e41059a42453c6b3410186123532016c18b089647b486c80230c8200b2079cd67112a35aa077cba3026a327a06fd1f5083a013c9c082090876155c77140cf88961ad406740dd9ade22546b9409f813e20ca06ac9d921e1034e1379414819f454c9cd4033a40218dc22f84dd0126460c7ac90351a0e00ca041c4990105032e8fc904f226100b6003802c818b065c919856e817b01c423d847706fa00c205dcecf1dbe0442041cf592262161c79c80550126069471b8fb301050246880820b012102d678392a8813f002c3c740979c7e)) (q (ReplayFast.packedGroup 6 0x482004c009005a04a431e86b708de20cc77b8ebb017e016c0258d731ada312c2a4875f038a2ab45708b608097001c20e920d090a012c40e8d788097001c20e8e3f0ac64b6a01ec299230e1e8c419846f085a10bc025402d800e011c05f80098c7a001c20e80b726e2169402e8a6b007a0144237800900c235e40168d7280c3001c23788330f46429c2a48839110e3aec313808b1b621a0c06a8d6d1a4a350c15884cb230e4b6c4538ce9051a158c08b405d9052001c05b8d6b00ba2ff48ab88330f4602b476b8d43194245ac0a78ce680bb1abc3138007083a4dc42d280b700e2455c41988390f46221c34182b1244a03ac0db805d1d664d1a02ecf4517d1016e003841d241a38fc03886bf027e17e47728e4b08010146003841d26e2038403886bf0c0a014202cce4b1dc901462fc808f1dc9012e003804f230e062c8774047883a01c422e83fd09663b8c0498e3f241a1bf42ff84a31dca03fc07a824f23f1006e151826903460b6c0fd801b046101169b881391c5a03aa01dd08b2302049a017c82b005d00e6147845a806b104c8308e2480570cb40dd802a805f131495f91c4805718b415b8a6d0f5e1f14709931702a1009e14e8bc6801f117401a40079746001c9fc80c101860044017803d005600142758007007610541ec83cd004e1aa423690d100fa20e441884850ac620b41ce800f1aba35843af944500721e1c1a98ce2801f001c20a803b002200bc01e83d9004e1aa486884850056030c03e8563073a0f1c6a1809308c201140078fd1229212f41ea84dd008e1d2433182eb0475011e2a58514801f0114015802f0022030c003803d07b2009c20a86a908da20ec3e980ef001d0116008800707b200bc01386c31bde00ac0618415007600f435490d1090a0144949402f818200446b580070056030c226802f0ae600ec20a804301de05041e394451fee1acc41d90d1144e1f4c242800f2291010e0d28493211500ae003802b27f100e6374882b089a49041028551007100ae6b18045000e012c0608415002200f488d8833102a3e7c418802b1946418c02c402b882a00ec008803d223620cc40a83df090a20d43ce8831000a01448e38d43008e02ac1a8819701a23c6c01582a72596017482482e5019a1b3c2ae8dd50806010a023c011007a446c4198831031a016c0238ce880b71f14008803d079a4174316832d02aa35e2025c0070096105402a4053800a014a02cc261195101561308c9e8097011400380c100223d0441480111ad6471c6a1841520d1011e8318cee808b001c5fd8d63082a011419592e91891011600884151052420a021cd6120c6357201ec44d089635e201cd1eb1ff2146a019c3cd02ee45b2017c415247e14e2015c05123c1007e08384a0803b0a440fa8f992225001e0038ba2801f05b40d4944503e1001e6a680c10186003c00381c1002235a400f803308ce007404181131ac900768c18d431eb201dc2338011012a15cc20b9377003a12cc077814108061a2435b87530e7228ba00fc0111ad2203c6b387d91a41003e06180c1000e07040078fd72306015404a84612692007c35f9431008a152c1e38148803f003c7eb934900961afc8c1801d01de05048c183c7288a289a007c1c100aa007c01581e11ad20ba40778d6b1ace04440078d208057007c02a84d70ae600e46b4938905d241dc6a1802b01de05049ca86c300ae0f1c0cf92b9005d007e02a8461012a18f400f81e10d7e50c4022854b02922a4c1e38a4f008e0dfc453926727d9007e6b580390c7a012c35f8277003e03bc0a08a151ace097469040398ae6015403b80950836387471f920d26e2448c2bf84910aba079425b80310e3e1cac00c80d8800f001c6b140359c9a0ff2017ca1b144e0d04510402b85d6125c189401f9db238cc84584050ac60a34986401d88ba3d0a00cd20d033e498c294907d1042007c88e400f8d62003a00ac44d2535003e8bc934c800f2e8c00381c0801b3fdc359808a800f35340608007101e004408880c3002a03bc00681b7001e35a46b386b508e220d441d879d0fa64d346908a1702da07b2007c0191a85003600a80ef0186001c006841700aa203c088801108c2025427588a70032350c6b48d670d6a11c441a879d001e02141518257003a137c25984350a8500762cd82dc801f229c15d807700aa118404a800f006200740158402803b229c04a812709c610d42a6891e8033359c05c8d68802b030c003800d082e075c407801100ee01d48ec8019012e0054881852d21121b5c2b190130dfe00bc0ea801d03460cf41c78e9102190076008801c805f01dc230840309d6229c015c6990a9a14f200ecd431ad218a400e4015800e203c061800d082e01d400c8011012e0fdc00a8535016204ec34f4015801a001c20b8075003213ac2a68014803b04446b4873f24fa04d4238401986c2166c24e80b52111005600684b7000e229c80680c3082e01dc8ec91a5057601d402a880f0022118404a84eb012e0fdc00a81a305ae006474891a7003a4b7c898401d802213ac24e875080330424086802b07ca12748448f070ac1005600884eb1a860ab48fc8153002a0f1c0a6401580aa041c07b91310ab200c2006c007101e00442758547001a0504077813b005e28b2007c1ff0ab2003a006c4eb0a8e030c02a8007101e00442308077012a) (ReplayFast.packedGroup 6 0x12a48c883c701cd004e87d8d66801335a4016832b18920024053807a801f000c69640098042002407680268013113c00980090d6e001c010800f0b9a001400d801908de20cc77b8017006a005444a80dd004649946a194271951005622780090d6e00642378831000a00546ad4017889e11bc41887ad002e35b4a1e8ce902964bdc6c24019800a004c00486b7000e008400791831a86006401a916110663aec35b8540806b01946ae401b800a001c00780090d6e000c6a88d4b038a458444a883114fe355a009c0350026002435b80070042003c001817b0036009c1e6832b0aca312c62384c5112a43c46294035801e008435b8013000e006c01a80270656159470c8408806b001c01080490ace0024001817b0d6e189c013857124ad009e00185a3000d006e001849e8027004c05386b7000e003c00281c522c220cc4188ebb0f5a43fc00b801b004e15c4a0f4027a59e347a00dc003000e425444a8d4a80331adc227801308de20c43d68017838a29b2009c0091ac9003e004802d001e004c1958d67019e3122009cd75002e1adc001817b0ad2104c003844f251a004c419881507ba121400c8d850546051c6514019889e004c4198ebb018d005e35b92d7002e006469b809d22c1006600b844b0d6e0cac20980cf252e30fa00bcd750d6e000c0bd8413089e4a5c692400f805a0cac0048bff1802033c5ea40098012003c19581c118921174003841f00e20ffc2d285cd01e6455c41c8887056e44fa007c00f000e000c05b8bf6801f001c00180051a9601c422e8895083e0ffc6ab85a522ae20e444380a0801300b4004800f17f6466c6b3800700061ad42b4847110663bdc75d8815056a0f746a18055090a022400d400f801e358a004c0092336000c00c8d3701d2113c00b40198d6a038c69040098012000c8ce80031aa6001c05b800318ae113c001810a802f3b34235400f801e2fec002802d0032460c00b832b0006001c6238c3f112a0e8407440178126102c00392b7051a0014312844f002e19c400380f31ab1006601680ed089e00b4049840b0c4a001c6a181c1112a359c14b80178d6a00d2009c6b50025003e0108d6b003200b4001803d004e003c8cd8017261a15a4074400f8126135c22e83d5000e01c48c180490006034c20f8a8922e6156c31d86cb08460114294850d034a003a022c5250d820f1c8f780e6802f466c00b403d803200b41958005188e009c1848016804f460ca1d4019800e009c95b828d016e00f46248d210ae24b4400c8878807b000c68e8c451ed2384c9374027805a0cac6a18c490d5e189c690802710f21f8c1cc402d80063532010ca550011006615b87ad0fc640cc8884017856e1abc31391d3013e42c2004cc0d0007000c0be80090382001c00c80030ce203cc35a803c8013001c0e080030012004400b8d628033001c92e8008802f107444a804f0646037a004c0070382002400180bf08be3b8c2df8071083a22ac44a804f012638fc90681e5017a0324725918d023100560028d5d0c52018a004c003000e117c77185bf112a1074008804f0411000e6b58005002a35640038fcd0006013c20e80712032110c8e591f51f46005c248858326f202fc00c800926f617fc200812d0205002620e804f0012008434d812305e21714081402180e210041fe8e2b087600b200acd59000e000c027841d00e2406422191cb23ea125c24880151e52166c35f8017017e460c00c83c70e0e152c0a485c90eda04dc200401981261174211813907aa1cac00c4017812a11840229272802b001c00191cb23ea037c00b80bf002a124420e80711eaa40640278091008e362415680a50a16141c01086b300b62bd458a836316bd011e0038003239647d406f8017017e12447aa857f03521d1c5b3854b0043024c221901900e21074027845d1dc60ff41ea855d0e56111400c8126802f47d4221901900e21074027809508c203849b8805f07aa12dc2ae85ff0b7a11149bd812702863c9c07540158006001c20e807123ea158c8e58015002e02dc80c804f01220b0c15680a50a1631243138d43056e0a5c56e85b515be0d341434017800e4adc14693c0802b001c8fa8563002e4f02004c02120ae0df2001c1c11ac6011c003841d009e012c02c8099008e002400a8a6b0052458c2378003007e02fc41980511dee1f142a4806f1aee490c960800d090a346c69e923519ad01660238007083a013c02e804b9f9a49cc003841d1eba16542c191cb090a3f3402380bf0096016435c8d7c80b304a4003804f08de20cc77b8fe100b2071c6bc405982da061c0c6935519ee0314657404b8d66001c8e58485008e04a423788331dee3f8420e8f5d0b2a160c0278fcd017e024c05e86d700b201842b18fa300ce4e9433091f902da071c2798431009602ac674404b9072221c41987d51a4a3134651804b19d1019e033816d031a4d546a1406789f22a0439880a324150186023854480bb00246bf80470012001c02e80b7001a308202ec6b3008e002400a8007083a11bc05f88330126483402d8ef7090a3f842a4806f00b210dc02e816d030e47e465380f103b630f4556405d838e2a040ce8d1480b310749068e3f00e23b8c1fe85ff00b1011e0048d69000e1074038845d07fa12cc023812f26b202fc04a80a880970adc18886851b0a1d74266402d85e2))) (q (q (ReplayFast.packedGroup 4 0x135c20f9371224616dc259843d00fe05b40c18fe5193d0006009844d000646740168001001e010401b400f800e49740054001805a000c8ce844d001200440008bfb0082359c02b916d248a20cc1469327233d0006000850f000d002e62480018026029c03d800b17f6003c00480010b1a001c13782a704623f44026801501a60c5c07e89dd0286487c0918a88802b00240078fd1054e005400280030202356c02980ab04350056001800f001200042c6800704de08c400f8011014e0b0c2e68005009a005413d80d301fa4e642a68afc8017003c0048007009a00645fd4001805a006c9b28d6722da20c43d688331c261ac4209844f000618b415b803314da444426181bb0016000414590d106524e648018ce48037001c007804d00124d9400ccfd1054e4adc8c0816d1a8600ac6724015814e002400880032129003e00986b3001e004e0348008801f113c0098015001e010400bc0291ac5003e00a8013089e000c007803f0052353a00ac0131a42113c004800717f611bc02488331c26358ca1e839902ae3392009c44f002605e46904013800e34840098bfb001201249c48d4300723592009cd21005a0024001800709ae004c5fd809300924e240e0807108ba107c54483d507fe12dc25980431f8e15743a480310076036432b80251c9e) (ReplayFast.packedGroup 2 0x4dc42de806b001200446b2800304e2402c453927b24423acc03f40039aca0014003800b001e00b402080010382107c9b885bd00d6026422680090022000c9cc8d63193e00a409e862d0d52339403c80eb03a249ec1588145003a4662002c00b038200340078005005a001c0058095000200246b28d5908ca)) (q (ReplayFast.packedGroup 1 0x2c00380010382107c89184ab000a1134001800d1ac60f34870802f0f4100360078005005a0104226801680070014003800b001e00b400081c1083e) (ReplayFast.packedGroup 0 0x24034800f005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28470 : (runProg 6 (evenMask 217) (s28470,get4 s28470 0) p28470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h80 h85 h88 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u89 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u59 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u123 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u16 := (R (R (R (R (R Z7427 u24 24) u44 44) u80 80) u88 88) u108 108)
  have u40 := (R (R (R (R (R Z7660 u24 24) u44 44) u88 88) u104 104) u108 108)
  have u64 := (R (R (R (R (R Z7672 u24 24) u44 44) u88 88) u108 108) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u48 := (R u64 (R u40 (R u16 Z2455 16) 40) 64)
  have good : Claims4 f s28470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z4724,Z883,Z883⟩,⟨Z1815,(R (R Z6978 u24 24) u88 88),Z1815,Z1815⟩,Z2678⟩,⟨⟨(R Z163 u8 8),Z3816,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1046 21),(R Z5174 u48 48),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2109 121),Z7178,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2827⟩,⟨⟨Z499,Z4204,Z499,Z499⟩,⟨(R u27 Z1396 27),Z5587,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2362,Z7360,Z2362,Z2362⟩,(R u121 Z2982 121)⟩,⟨⟨Z681,(R Z4488 u48 48),Z681,Z681⟩,⟨Z1542,(R (R Z6752 u24 24) u88 88),Z1542,Z1542⟩,⟨Z2571,Z7691,Z2571,Z2571⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4998,Z920,Z920⟩,⟨Z1860,Z7028,Z1860,Z1860⟩,Z2698⟩,⟨⟨(R u72 Z285 72),Z3863,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1115,Z5253,Z1115,Z1115⟩,⟨(R Z2165 u108 108),(R (R Z7232 u24 24) u88 88),(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z2855⟩,⟨⟨(R u91 Z546 91),Z4272,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),(R Z5656 u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2409,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z2409,Z2409⟩,(R u121 Z3137 121)⟩,⟨⟨Z707,Z4548,Z707,Z707⟩,⟨(R u27 Z1566 27),(R (R Z6819 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2591,Z7756,Z2591,Z2591⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z947 27),Z5079,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1901 101),Z7085,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2762⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4084,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5373,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2222 u123 123),Z7262,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R (R Z2909 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4344 u48 48),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1501,Z5747,Z1501,Z1501⟩,⟨Z2433,(R (R Z7634 u24 24) u88 88),Z2433,Z2433⟩,Z3183⟩,⟨⟨(R u16 Z729 16),Z4612,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6852,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2639,(R (R Z7827 u44 44) u108 108),Z2639,Z2639⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1011 u24 24),Z5123,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1997 101),Z7135,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2792⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,⟨Z1353,Z5431,Z1353,Z1353⟩,⟨(R u101 Z2316 101),(R (R Z7333 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z657,Z4420,Z657,Z657⟩,⟨Z1517,(R Z5849 u48 48),Z1517,Z1517⟩,⟨Z2537,(R (R Z7658 u24 24) u88 88),Z2537,Z2537⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z775 u80 80),(R Z4666 u48 48),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1735 u38 38),Z6906,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2657,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3593,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z4911,Z898,Z898⟩,⟨Z1821,(R (R Z6985 u44 44) u108 108),Z1821,Z1821⟩,Z2682⟩,⟨⟨(R u72 Z172 72),Z3825,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5178,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2134,Z7184,Z2134,Z2134⟩,Z2833⟩,⟨⟨Z506,Z4220,Z506,Z506⟩,⟨(R u27 Z1400 27),Z5602,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R (R Z7378 u44 44) u108 108),Z2371,Z2371⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u16 Z685 16),Z4504,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1546,Z6760,Z1546,Z1546⟩,⟨Z2578,(R (R Z7715 u44 44) u108 108),Z2578,Z2578⟩,(R u64 (R Z3289 u48 48) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R Z5036 u48 48),Z926,Z926⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7041 u24 24) u88 88),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3873,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1141,(R Z5292 u48 48),Z1141,Z1141⟩,⟨(R Z2169 u108 108),(R (R Z7236 u24 24) u88 88),(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z2859⟩,⟨⟨(R u91 Z555 91),Z4292,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,(R Z5673 u48 48),Z1447,Z1447⟩,⟨Z2416,(R (R Z7510 u24 24) u88 88),Z2416,Z2416⟩,(R u121 Z3144 121)⟩,⟨⟨Z717,(R Z4564 u48 48),Z717,Z717⟩,⟨(R u91 Z1584 91),(R (R Z6825 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2598,Z7763,Z2598,Z2598⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z967 91),Z5085,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R Z2774 u38 38)⟩,⟨⟨(R u1 Z415 1),Z4107,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1319,Z5380,Z1319,Z1319⟩,⟨(R u37 Z2284 37),(R (R Z7276 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨Z1505,Z5751,Z1505,Z1505⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z7641 u24 24) u88 88),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3201⟩,⟨⟨Z742,Z4628,Z742,Z742⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6866 u44 44) u108 108),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R Z2645 u123 123),Z7838,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3776,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,Z5132,Z1019,Z1019⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u48 48),(R (R Z7154 u44 44) u108 108),(R (R u40 (R Z2032 u38 38) 40) u48 48),(R (R u40 (R Z2032 u38 38) 40) u48 48)⟩,(R Z2802 u102 102)⟩,⟨⟨Z480,(R Z4164 u48 48),Z480,Z480⟩,⟨(R Z1357 u89 89),Z5443,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2325,(R (R Z7338 u24 24) u88 88),Z2325,Z2325⟩,(R u57 Z2954 57)⟩,⟨⟨Z669,Z4436,Z669,Z669⟩,⟨Z1527,Z5863,Z1527,Z1527⟩,⟨Z2553,(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),Z2553,Z2553⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u16 Z789 16),Z4676,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1761 u102 102),(R (R Z6920 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2661,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z4930 u48 48),Z907,Z907⟩,⟨Z1828,Z7005,Z1828,Z1828⟩,Z2687⟩,⟨⟨Z191,Z3839,Z191,Z191⟩,⟨(R u21 Z1101 21),Z5187,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2148,Z7205,Z2148,Z2148⟩,Z2840⟩,⟨⟨Z510,Z4240,Z510,Z510⟩,⟨(R u27 Z1404 27),Z5613,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2379 u102 102),Z7383,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3105⟩,⟨⟨Z689,Z4520,Z689,Z689⟩,⟨Z1550,(R (R Z6772 u44 44) u108 108),Z1550,Z1550⟩,⟨Z2582,Z7737,Z2582,Z2582⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,Z5061,Z931,Z931⟩,⟨(R u37 Z1885 37),Z7048,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u72 Z334 72),Z3891,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1148,(R Z5296 u48 48),Z1148,Z1148⟩,⟨(R (R Z2195 u44 44) u59 59),Z7248,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u40 Z2865 40)⟩,⟨⟨Z565,Z4308,Z565,Z565⟩,⟨Z1477,(R Z5691 u48 48),Z1477,Z1477⟩,⟨Z2421,Z7537,Z2421,Z2421⟩,Z3158⟩,⟨⟨(R Z721 u80 80),Z4580,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1591 91),Z6835,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2616 u59 59),(R (R Z7778 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z979 91),(R Z5095 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),(R (R Z7115 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2779 u38 38)⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u25 25),(R Z5399 u48 48),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2294 37),Z7285,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z639 u5 5),Z4380,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1509,Z5779,Z1509,Z1509⟩,⟨(R u57 Z2493 57),(R (R Z7647 u24 24) u88 88),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R Z3205 u128 128)⟩,⟨⟨Z765,Z4648,Z765,Z765⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6874,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2649,Z7849,Z2649,Z2649⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,(R Z5141 u48 48),Z1035,Z1035⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48),Z7164,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48)⟩,Z2806⟩,⟨⟨Z485,Z4176,Z485,Z485⟩,⟨(R u91 Z1380 91),Z5462,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z7344,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u16 Z673 16),Z4452,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1531,Z5872,Z1531,Z1531⟩,⟨Z2560,(R (R Z7675 u24 24) u88 88),Z2560,Z2560⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z4692,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1773,(R (R Z6947 u24 24) u88 88),Z1773,Z1773⟩,Z2665,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z4983,Z913,Z913⟩,⟨(R u40 Z1837 40),(R (R Z7020 u44 44) u108 108),(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2692⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u21 Z1105 21),Z5235,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2161,Z7213,Z2161,Z2161⟩,Z2850⟩,⟨⟨(R u27 Z522 27),Z4256,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R Z5636 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2403 u48 48),Z7393,(R Z2403 u48 48),(R Z2403 u48 48)⟩,(R u57 Z3112 57)⟩,⟨⟨Z703,Z4532,Z703,Z703⟩,⟨(R u27 Z1558 27),Z6796,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,(R (R Z7751 u44 44) u108 108),Z2586,Z2586⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,Z5074,Z935,Z935⟩,⟨(R u101 Z1896 101),Z7063,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2740 101)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4072,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1173 u24 24),Z5352,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7253,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u64 (R u40 Z2876 40) 64)⟩,⟨⟨(R Z589 u44 44),Z4324,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1496 u89 89),(R Z5734 u48 48),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2429,(R (R Z7549 u44 44) u108 108),Z2429,Z2429⟩,(R u64 Z3173 64)⟩,⟨⟨(R u16 Z725 16),(R Z4596 u48 48),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1598 91),Z6846,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,(R (R Z7819 u44 44) u108 108),Z2626,Z2626⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,Z5103,Z992,Z992⟩,⟨(R u37 Z1973 37),Z7131,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2784⟩,⟨⟨(R Z455 u89 89),Z4136,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1347,Z5409,Z1347,Z1347⟩,⟨(R u101 Z2307 101),(R (R Z7308 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z2946⟩,⟨⟨Z645,Z4400,Z645,Z645⟩,⟨Z1513,(R Z5841 u48 48),Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3209⟩,⟨⟨(R Z771 u80 80),(R Z4659 u48 48),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z6895,Z1712,Z1712⟩,Z2653,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),Z5159,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2096 121),Z7170,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2813⟩,⟨⟨Z492,Z4188,Z492,Z492⟩,⟨(R u91 Z1390 91),Z5527,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z7355 u44 44) u108 108),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,(R u121 Z2978 121)⟩,⟨⟨Z677,Z4468,Z677,Z677⟩,⟨Z1538,Z6734,Z1538,Z1538⟩,⟨Z2565,(R (R Z7680 u24 24) u88 88),Z2565,Z2565⟩,(R u64 Z3271 64)⟩,⟨⟨(R u65 Z859 65),Z4708,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1811,(R (R Z6973 u24 24) u88 88),Z1811,Z1811⟩,Z2674,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,Z4728,Z887,Z887⟩,⟨Z1817,(R (R Z6979 u24 24) u88 88),Z1817,Z1817⟩,Z2679⟩,⟨⟨(R Z164 u8 8),Z3817,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5175 u48 48),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2112,Z7179,Z2112,Z2112⟩,Z2829⟩,⟨⟨Z500,Z4208,Z500,Z500⟩,⟨(R u27 Z1397 27),(R Z5591 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2365,(R (R Z7363 u44 44) u108 108),Z2365,Z2365⟩,Z3052⟩,⟨⟨(R u16 Z682 16),Z4492,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1543,Z6755,Z1543,Z1543⟩,⟨Z2573,Z7693,Z2573,Z2573⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4999,Z921,Z921⟩,⟨(R (R Z1865 u104 104) u108 108),Z7031,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2699⟩,⟨⟨(R u72 Z287 72),Z3864,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1138,Z5255,Z1138,Z1138⟩,⟨(R Z2166 u108 108),(R (R Z7233 u24 24) u88 88),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2856⟩,⟨⟨(R u91 Z548 91),Z4276,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z5659,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2411,(R (R Z7506 u24 24) u88 88),Z2411,Z2411⟩,(R u121 Z3138 121)⟩,⟨⟨Z714,Z4552,Z714,Z714⟩,⟨(R u27 Z1570 27),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2592,Z7759,Z2592,Z2592⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z951 27),(R Z5081 u48 48),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1902 101),(R (R Z7088 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2764⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4088,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5377,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2276,(R (R Z7272 u44 44) u108 108),Z2276,Z2276⟩,(R (R (R Z2910 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4348,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1502,Z5748,Z1502,Z1502⟩,⟨Z2434,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),Z2434,Z2434⟩,Z3192⟩,⟨⟨(R u16 Z731 16),Z4616,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6863 u44 44) u108 108),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2641 u123 123),(R (R Z7830 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3757,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1013,Z5127,Z1013,Z1013⟩,⟨(R u101 Z1998 101),(R (R Z7138 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2794⟩,⟨⟨Z472,Z4152,Z472,Z472⟩,⟨(R Z1354 u89 89),Z5432,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u101 Z2317 101),(R (R Z7334 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z665,Z4424,Z665,Z665⟩,⟨Z1518,(R Z5850 u48 48),Z1518,Z1518⟩,⟨Z2541,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),Z2541,Z2541⟩,Z3251⟩,⟨⟨(R u16 Z778 16),(R Z4668 u48 48),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1737 u38 38),(R (R Z6910 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2658,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3594,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z901,(R Z4914 u48 48),Z901,Z901⟩,⟨Z1822,Z6986,Z1822,Z1822⟩,Z2684⟩,⟨⟨(R u72 Z184 72),Z3830,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5179,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2135,Z7185,Z2135,Z2135⟩,Z2834⟩,⟨⟨Z507,(R Z4228 u48 48),Z507,Z507⟩,⟨(R u27 Z1401 27),Z5604,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R (R Z7379 u44 44) u108 108),Z2374,Z2374⟩,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R u16 Z686 16),Z4508,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1547,Z6762,Z1547,Z1547⟩,⟨Z2579,Z7719,Z2579,Z2579⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R Z5037 u48 48),Z927,Z927⟩,⟨(R (R Z1870 u104 104) u108 108),Z7042,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u37 Z2714 37)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3875,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5293 u48 48),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2170,Z7242,Z2170,Z2170⟩,Z2860⟩,⟨⟨(R u91 Z557 91),Z4296,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1449 21),(R Z5688 u48 48),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2417,Z7516,Z2417,Z2417⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z718 u80 80),Z4568,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1585 91),(R (R Z6826 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,Z7764,Z2600,Z2600⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z971 91),Z5089,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7112 u24 24) u88 88),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R Z2776 u38 38)⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1324,(R Z5383 u48 48),Z1324,Z1324⟩,⟨(R u37 Z2285 37),Z7279,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z621,Z4368,Z621,Z621⟩,⟨Z1506,Z5752,Z1506,Z1506⟩,⟨(R (R (R (R Z2486 u80 80) u104 104) u108 108) u128 128),(R (R Z7643 u24 24) u88 88),(R (R (R (R Z2486 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2486 u80 80) u104 104) u108 108) u128 128)⟩,Z3202⟩,⟨⟨Z744,Z4636,Z744,Z744⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6867 u44 44) u108 108),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2646 u123 123),Z7843,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3780,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z5133,Z1029,Z1029⟩,⟨(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48),(R (R Z7155 u44 44) u108 108),(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48)⟩,(R Z2803 u102 102)⟩,⟨⟨Z481,Z4168,Z481,Z481⟩,⟨(R Z1358 u89 89),(R Z5447 u48 48),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2329,(R (R Z7339 u24 24) u88 88),Z2329,Z2329⟩,(R u57 Z2955 57)⟩,⟨⟨Z670,Z4440,Z670,Z670⟩,⟨Z1528,Z5869,Z1528,Z1528⟩,⟨Z2554,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),Z2554,Z2554⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4680,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1762,Z6921,Z1762,Z1762⟩,Z2662,Z3539⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z908,(R Z4945 u48 48),Z908,Z908⟩,⟨(R u40 Z1830 40),(R (R Z7016 u44 44) u108 108),(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2688⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3840,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1102 21),Z5196,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2150,Z7206,Z2150,Z2150⟩,Z2841⟩,⟨⟨Z511,Z4244,Z511,Z511⟩,⟨(R u91 Z1421 91),(R Z5633 u48 48),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2380 u102 102),Z7384,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u57 Z3106 57)⟩,⟨⟨Z690,Z4524,Z690,Z690⟩,⟨Z1551,Z6775,Z1551,Z1551⟩,⟨Z2583,(R (R Z7748 u44 44) u108 108),Z2583,Z2583⟩,Z3326⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z932,Z5062,Z932,Z932⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7056 u24 24) u88 88),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u72 Z335 72),Z4052,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u21 Z1160 21),(R Z5297 u48 48),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2207,(R (R Z7250 u44 44) u108 108),Z2207,Z2207⟩,(R u64 (R u40 Z2867 40) 64)⟩,⟨⟨(R u16 Z570 16),Z4312,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1483,(R Z5710 u48 48),Z1483,Z1483⟩,⟨Z2424,(R (R Z7546 u44 44) u108 108),Z2424,Z2424⟩,(R u64 Z3160 64)⟩,⟨⟨Z722,Z4584,Z722,Z722⟩,⟨(R u91 Z1592 91),Z6839,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2618 u59 59),(R (R Z7780 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3743,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),Z5099,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R (R Z7116 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2780⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1331 u25 25),(R Z5400 u48 48),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u37 Z2296 37),Z7287,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z640 u5 5),Z4384,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1510,Z5780,Z1510,Z1510⟩,⟨(R u57 Z2497 57),(R (R Z7648 u24 24) u88 88),(R u57 Z2497 57),(R u57 Z2497 57)⟩,(R Z3206 u128 128)⟩,⟨⟨Z766,(R Z4652 u48 48),Z766,Z766⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6879,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2650,Z3475⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3791,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),(R Z5150 u48 48),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u57 Z2067 57),Z7165,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2808⟩,⟨⟨Z488,Z4178,Z488,Z488⟩,⟨(R u91 Z1381 91),(R Z5474 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2351 u38 38) u48 48),Z7347,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u16 Z674 16),Z4456,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1533,Z6715,Z1533,Z1533⟩,⟨Z2561,(R (R Z7676 u24 24) u88 88),Z2561,Z2561⟩,(R u64 Z3266 64)⟩,⟨⟨Z830,Z4696,Z830,Z830⟩,⟨Z1787,Z6949,Z1787,Z1787⟩,Z2666,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,Z4987,Z914,Z914⟩,⟨Z1847,Z7022,Z1847,Z1847⟩,Z2693⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3859,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1112,(R Z5240 u48 48),Z1112,Z1112⟩,⟨Z2162,(R (R Z7228 u24 24) u88 88),Z2162,Z2162⟩,Z2852⟩,⟨⟨(R u27 Z531 27),Z4260,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1425 91),Z5640,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2404 u48 48),Z7395,(R Z2404 u48 48),(R Z2404 u48 48)⟩,(R u57 Z3124 57)⟩,⟨⟨Z704,Z4536,Z704,Z704⟩,⟨(R u27 Z1559 27),(R (R Z6799 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,(R (R Z7752 u44 44) u108 108),Z2587,Z2587⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z5075,Z936,Z936⟩,⟨(R u101 Z1897 101),Z7064,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2748 u85 85)⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4074,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1193,(R Z5356 u48 48),Z1193,Z1193⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7258 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2886⟩,⟨⟨Z593,Z4328,Z593,Z593⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5735 u48 48),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2430,(R (R Z7550 u44 44) u108 108),Z2430,Z2430⟩,(R u64 Z3174 64)⟩,⟨⟨(R u16 Z726 16),Z4600,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1606,(R (R Z6849 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2627,(R (R Z7820 u44 44) u108 108),Z2627,Z2627⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3749,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,Z5115,Z1003,Z1003⟩,⟨(R u37 Z1974 37),Z7132,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2786⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨Z1350,Z5412,Z1350,Z1350⟩,⟨(R u101 Z2310 101),Z7311,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z648,Z4408,Z648,Z648⟩,⟨Z1514,(R Z5843 u48 48),Z1514,Z1514⟩,⟨(R u121 Z2525 121),(R (R Z7654 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z772 u80 80),(R Z4660 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1726,Z6897,Z1726,Z1726⟩,Z2654,Z3508⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z5162,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2100 121),Z7174,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2815⟩,⟨⟨Z495,Z4192,Z495,Z495⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5529,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2356,Z7356,Z2356,Z2356⟩,(R u121 Z2979 121)⟩,⟨⟨Z678,Z4472,Z678,Z678⟩,⟨Z1539,(R (R Z6736 u24 24) u88 88),Z1539,Z1539⟩,⟨Z2567,(R (R Z7682 u24 24) u88 88),Z2567,Z2567⟩,(R u64 Z3273 64)⟩,⟨⟨(R u65 Z866 65),Z4712,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1812,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z1812,Z1812⟩,Z2675,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3589,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z4732,Z894,Z894⟩,⟨Z1818,(R (R Z6980 u24 24) u88 88),Z1818,Z1818⟩,Z2680⟩,⟨⟨(R Z166 u8 8),Z3823,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5176 u48 48),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2117,(R (R Z7181 u44 44) u108 108),Z2117,Z2117⟩,Z2830⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨(R u27 Z1398 27),Z5596,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z7367,Z2367,Z2367⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨(R u16 Z683 16),Z4496,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1544,(R (R Z6757 u44 44) u108 108),Z1544,Z1544⟩,⟨Z2574,(R (R Z7713 u44 44) u108 108),Z2574,Z2574⟩,(R u64 (R Z3285 u48 48) 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z5005 u48 48),Z922,Z922⟩,⟨(R (R Z1866 u104 104) u108 108),Z7032,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2700⟩,⟨⟨(R Z298 u102 102),Z3866,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1139,(R Z5278 u48 48),Z1139,Z1139⟩,⟨(R Z2167 u108 108),(R (R Z7234 u24 24) u88 88),(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z2857⟩,⟨⟨(R u91 Z550 91),Z4280,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z5661,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R (R Z7507 u24 24) u88 88),Z2414,Z2414⟩,(R u121 Z3142 121)⟩,⟨⟨Z715,Z4556,Z715,Z715⟩,⟨(R u27 Z1572 27),(R (R Z6823 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z7760,Z2594,Z2594⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z954 27),Z5082,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1903 101),(R (R Z7108 u24 24) u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2766⟩,⟨⟨Z406,(R Z4096 u48 48),Z406,Z406⟩,⟨(R (R Z1198 u85 85) u88 88),Z5378,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),(R (R Z7274 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R (R Z2911 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4356,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1503,Z5749,Z1503,Z1503⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R Z7639 u24 24) u88 88),(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,Z3193⟩,⟨⟨(R u16 Z733 16),Z4620,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6864 u44 44) u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2642 u123 123),Z7833,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1014 u24 24),Z5128,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1999 101),(R (R Z7152 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2797⟩,⟨⟨Z475,Z4156,Z475,Z475⟩,⟨(R Z1355 u89 89),(R Z5436 u48 48),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2320 101),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z666,Z4428,Z666,Z666⟩,⟨Z1519,(R Z5851 u48 48),Z1519,Z1519⟩,⟨Z2547,(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),Z2547,Z2547⟩,Z3257⟩,⟨⟨(R u16 Z780 16),(R Z4670 u48 48),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1752,Z6911,Z1752,Z1752⟩,Z2659,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3599,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z904,Z4915,Z904,Z904⟩,⟨(R u40 Z1824 40),(R (R Z6994 u44 44) u108 108),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2685⟩,⟨⟨(R u72 Z185 72),Z3833,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1095,Z5180,Z1095,Z1095⟩,⟨Z2136,(R (R Z7203 u24 24) u88 88),Z2136,Z2136⟩,Z2837⟩,⟨⟨Z508,Z4232,Z508,Z508⟩,⟨(R u27 Z1402 27),Z5606,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2376 u102 102),(R (R Z7380 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u16 Z687 16),Z4512,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1548,(R (R Z6767 u24 24) u88 88),Z1548,Z1548⟩,⟨Z2580,Z7728,Z2580,Z2580⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,(R Z5038 u48 48),Z929,Z929⟩,⟨(R u37 Z1879 37),(R (R Z7046 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3880,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5294 u48 48),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7244,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u64 Z2861 64)⟩,⟨⟨(R u91 Z558 91),Z4300,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1455 21),(R Z5689 u48 48),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2418,(R (R Z7524 u44 44) u108 108),Z2418,Z2418⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z719 u80 80),Z4572,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1586 91),(R (R Z6827 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2606,Z7766,Z2606,Z2606⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z973 91),Z5090,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7113 u24 24) u88 88),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R Z2777 u38 38)⟩,⟨⟨(R Z429 u25 25),Z4112,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1326,Z5386,Z1326,Z1326⟩,⟨(R u37 Z2290 37),Z7283,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z622,Z4372,Z622,Z622⟩,⟨Z1507,(R Z5754 u48 48),Z1507,Z1507⟩,⟨(R (R (R (R Z2487 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R (R (R (R Z2487 u80 80) u104 104) u108 108) u128 128),(R (R (R (R Z2487 u80 80) u104 104) u108 108) u128 128)⟩,Z3203⟩,⟨⟨Z761,Z4640,Z761,Z761⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6870,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,Z7844,Z2647,Z2647⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3784,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,Z5135,Z1030,Z1030⟩,⟨(R u40 (R (R Z2034 u8 8) u38 38) 40),Z7159,(R u40 (R (R Z2034 u8 8) u38 38) 40),(R u40 (R (R Z2034 u8 8) u38 38) 40)⟩,(R Z2804 u102 102)⟩,⟨⟨Z482,Z4172,Z482,Z482⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5452,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2335,(R (R Z7340 u24 24) u88 88),Z2335,Z2335⟩,(R u57 Z2956 57)⟩,⟨⟨Z671,(R Z4444 u48 48),Z671,Z671⟩,⟨Z1529,Z5870,Z1529,Z1529⟩,⟨Z2557,(R (R Z7673 u24 24) u88 88),Z2557,Z2557⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4684,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R Z1763 u102 102),(R (R Z6925 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2663,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,Z4948,Z910,Z910⟩,⟨(R u40 Z1831 40),(R (R Z7017 u44 44) u108 108),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2690⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3841,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1103 21),(R Z5201 u48 48),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2152,(R (R Z7208 u44 44) u108 108),Z2152,Z2152⟩,Z2845⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨(R u91 Z1422 91),(R Z5634 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2381 u102 102),Z7389,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u57 Z3110 57)⟩,⟨⟨Z691,(R Z4526 u48 48),Z691,Z691⟩,⟨Z1553,Z6777,Z1553,Z1553⟩,⟨Z2584,(R (R Z7749 u44 44) u108 108),Z2584,Z2584⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z5066 u48 48),Z933,Z933⟩,⟨(R u101 Z1894 101),Z7057,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u101 Z2734 101)⟩,⟨⟨Z352,Z4060,Z352,Z352⟩,⟨(R u21 Z1163 21),Z5328,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2211,Z7251,Z2211,Z2211⟩,(R u40 Z2871 40)⟩,⟨⟨(R u16 Z576 16),Z4316,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5713,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2427,(R (R Z7547 u44 44) u108 108),Z2427,Z2427⟩,Z3167⟩,⟨⟨(R Z723 u80 80),Z4588,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z6841 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2621,Z7788,Z2621,Z2621⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3745,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z985,Z5100,Z985,Z985⟩,⟨(R u37 Z1971 37),Z7124,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2781⟩,⟨⟨(R u65 Z447 65),Z4128,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R Z5401 u48 48),Z1344,Z1344⟩,⟨Z2299,Z7288,Z2299,Z2299⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z642 u5 5),Z4388,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1511,Z5783,Z1511,Z1511⟩,⟨(R u57 Z2503 57),(R (R Z7649 u24 24) u88 88),(R u57 Z2503 57),(R u57 Z2503 57)⟩,(R Z3207 u128 128)⟩,⟨⟨Z768,(R Z4656 u48 48),Z768,Z768⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6889 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2651,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),Z5153,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u57 Z2076 57),Z7167,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2810⟩,⟨⟨Z489,Z4180,Z489,Z489⟩,⟨(R u91 Z1387 91),(R Z5490 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7349,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u16 Z675 16),Z4460,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1535,(R (R Z6719 u24 24) u88 88),Z1535,Z1535⟩,⟨Z2563,(R (R Z7678 u24 24) u88 88),Z2563,Z2563⟩,(R u64 Z3268 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4700,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1788,Z6953,Z1788,Z1788⟩,Z2667,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z4988,Z916,Z916⟩,⟨Z1848,Z7023,Z1848,Z1848⟩,Z2695⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3861,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1113,Z5244,Z1113,Z1113⟩,⟨Z2163,(R (R Z7229 u24 24) u88 88),Z2163,Z2163⟩,Z2853⟩,⟨⟨(R u91 Z541 91),Z4264,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),Z5642,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2406 u48 48),(R (R Z7502 u24 24) u88 88),(R Z2406 u48 48),(R Z2406 u48 48)⟩,(R u121 Z3132 121)⟩,⟨⟨Z705,Z4540,Z705,Z705⟩,⟨(R u27 Z1564 27),Z6801,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2588,Z7754,Z2588,Z2588⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z941 27),Z5076,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),Z7065,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2753⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4076,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1194,Z5358,Z1194,Z1194⟩,⟨(R (R Z2220 u108 108) u123 123),Z7259,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R (R Z2906 u104 104) u128 128)⟩,⟨⟨Z605,Z4332,Z605,Z605⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5736 u48 48),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2431,Z7564,Z2431,Z2431⟩,Z3176⟩,⟨⟨(R u16 Z727 16),Z4604,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u64 (R u16 Z1622 16) 64),Z6850,(R u64 (R u16 Z1622 16) 64),(R u64 (R u16 Z1622 16) 64)⟩,⟨Z2630,(R (R Z7821 u44 44) u108 108),Z2630,Z2630⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3750,Z88,Z88⟩,⟨Z1005,Z5116,Z1005,Z1005⟩,⟨(R u101 Z1995 101),Z7133,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2788⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,⟨Z1351,Z5418,Z1351,Z1351⟩,⟨(R u101 Z2311 101),(R (R Z7313 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z654,Z4412,Z654,Z654⟩,⟨Z1515,(R Z5847 u48 48),Z1515,Z1515⟩,⟨(R u121 Z2529 121),(R (R Z7655 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3211⟩,⟨⟨(R Z773 u80 80),(R Z4662 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1733 u38 38),Z6901,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2655,Z3509⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨(R u21 Z1043 21),(R Z5172 u48 48),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u121 Z2102 121),(R (R Z7176 u24 24) u88 88),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2819⟩,⟨⟨Z497,Z4196,Z497,Z497⟩,⟨Z1394,(R Z5552 u48 48),Z1394,Z1394⟩,⟨Z2358,Z7357,Z2358,Z2358⟩,(R u121 Z2980 121)⟩,⟨⟨Z679,Z4476,Z679,Z679⟩,⟨Z1540,(R (R Z6741 u44 44) u108 108),Z1540,Z1540⟩,⟨Z2568,(R (R Z7683 u24 24) u88 88),Z2568,Z2568⟩,(R u64 Z3275 64)⟩,⟨⟨(R u65 Z872 65),Z4716,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1813,(R (R Z6976 u24 24) u88 88),Z1813,Z1813⟩,Z2676,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z4909,Z896,Z896⟩,⟨(R u40 Z1819 40),Z6982,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2681⟩,⟨⟨(R Z167 u8 8),Z3824,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5177 u48 48),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2122,Z7182,Z2122,Z2122⟩,Z2831⟩,⟨⟨Z504,Z4216,Z504,Z504⟩,⟨(R u27 Z1399 27),(R Z5601 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,(R (R Z7377 u44 44) u108 108),Z2368,Z2368⟩,(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨(R u16 Z684 16),Z4500,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1545,Z6759,Z1545,Z1545⟩,⟨Z2577,(R (R Z7714 u44 44) u108 108),Z2577,Z2577⟩,(R u64 (R Z3288 u48 48) 64)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,Z5008,Z924,Z924⟩,⟨(R Z1867 u104 104),Z7039,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u37 Z2703 37)⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1140,(R Z5285 u48 48),Z1140,Z1140⟩,⟨Z2168,(R (R Z7235 u24 24) u88 88),Z2168,Z2168⟩,Z2858⟩,⟨⟨(R u91 Z554 91),(R Z4288 u48 48),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z5667,Z1446,Z1446⟩,⟨Z2415,(R (R Z7509 u24 24) u88 88),Z2415,Z2415⟩,(R u121 Z3143 121)⟩,⟨⟨Z716,Z4560,Z716,Z716⟩,⟨(R u91 Z1580 91),(R (R Z6824 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2597,Z7761,Z2597,Z2597⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z964 91),Z5084,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7109 u24 24) u88 88),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2771⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1307,Z5379,Z1307,Z1307⟩,⟨(R u37 Z2281 37),(R (R Z7275 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4360,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z7640 u24 24) u88 88),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3194⟩,⟨⟨Z739,(R Z4624 u48 48),Z739,Z739⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6865 u44 44) u108 108),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R Z2644 u123 123),Z7837,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3775,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,(R Z5131 u48 48),Z1018,Z1018⟩,⟨(R u101 Z2000 101),(R (R Z7153 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2800 u102 102)⟩,⟨⟨Z478,Z4160,Z478,Z478⟩,⟨(R Z1356 u89 89),Z5441,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7337 u24 24) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z668,Z4432,Z668,Z668⟩,⟨Z1521,(R Z5852 u48 48),Z1521,Z1521⟩,⟨Z2551,(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),Z2551,Z2551⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u16 Z783 16),(R Z4672 u48 48),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1760 u102 102),Z6913,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2660,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z906,Z4918,Z906,Z906⟩,⟨(R u40 Z1825 40),Z6996,(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2686⟩,⟨⟨(R u72 Z186 72),Z3835,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1100 21),Z5183,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2140 u44 44),Z7204,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2839⟩,⟨⟨Z509,Z4236,Z509,Z509⟩,⟨(R u27 Z1403 27),Z5612,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2377 u102 102),(R (R Z7381 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z688,Z4516,Z688,Z688⟩,⟨Z1549,Z6770,Z1549,Z1549⟩,⟨Z2581,(R (R Z7734 u44 44) u108 108),Z2581,Z2581⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z930,Z5052,Z930,Z930⟩,⟨(R u37 Z1880 37),Z7047,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u72 Z332 72),Z3881,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5295 u48 48),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7246,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u40 Z2862 40)⟩,⟨⟨Z560,Z4304,Z560,Z560⟩,⟨(R Z1470 u25 25),(R Z5690 u48 48),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2420,Z7535,Z2420,Z2420⟩,Z3155⟩,⟨⟨(R Z720 u80 80),Z4576,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u91 Z1590 91),(R (R Z6832 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2615 u59 59),(R (R Z7776 u44 44) u108 108),(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),Z5091,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7114 u24 24) u88 88),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u25 25),(R Z5397 u48 48),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u37 Z2291 37),Z7284,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z628,Z4376,Z628,Z628⟩,⟨Z1508,(R Z5772 u48 48),Z1508,Z1508⟩,⟨(R u57 Z2490 57),(R (R Z7646 u24 24) u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3204⟩,⟨⟨Z764,Z4644,Z764,Z764⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6872,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2648,Z7846,Z2648,Z2648⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z5138,Z1031,Z1031⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48),Z7160,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48)⟩,(R Z2805 u102 102)⟩,⟨⟨Z484,Z4174,Z484,Z484⟩,⟨(R u91 Z1379 91),(R Z5457 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2348,(R (R Z7341 u24 24) u88 88),Z2348,Z2348⟩,(R u121 Z2973 121)⟩,⟨⟨(R u16 Z672 16),Z4448,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1530,Z5871,Z1530,Z1530⟩,⟨Z2558,(R (R Z7674 u24 24) u88 88),Z2558,Z2558⟩,(R Z3263 u123 123)⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z4688,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1765,Z6926,Z1765,Z1765⟩,Z2664,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,Z4979,Z911,Z911⟩,⟨Z1834,(R (R Z7019 u44 44) u108 108),Z1834,Z1834⟩,Z2691⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3854,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1104 21),Z5216,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2160,Z7209,Z2160,Z2160⟩,Z2847⟩,⟨⟨(R u27 Z518 27),Z4252,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R Z5635 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,Z7392,Z2382,Z2382⟩,(R u57 Z3111 57)⟩,⟨⟨Z702,(R Z4528 u48 48),Z702,Z702⟩,⟨(R u27 Z1554 27),(R (R Z6794 u24 24) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,(R (R Z7750 u44 44) u108 108),Z2585,Z2585⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z5070,Z934,Z934⟩,⟨(R u101 Z1895 101),(R (R Z7061 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u72 Z380 72),Z4068,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u21 Z1164 21),Z5348,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2214,Z7252,Z2214,Z2214⟩,(R u64 (R u40 Z2873 40) 64)⟩,⟨⟨(R u16 Z582 16),Z4320,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5732 u48 48),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2428,(R (R Z7548 u44 44) u108 108),Z2428,Z2428⟩,(R u64 Z3172 64)⟩,⟨⟨Z724,Z4592,Z724,Z724⟩,⟨(R u91 Z1597 91),Z6844,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,Z7791,Z2623,Z2623⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3746,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5101,Z989,Z989⟩,⟨(R u37 Z1972 37),(R (R Z7130 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2783⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z5408,Z1345,Z1345⟩,⟨(R u101 Z2304 101),Z7290,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z643 u5 5),(R Z4396 u48 48),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,(R Z5796 u48 48),Z1512,Z1512⟩,⟨(R u121 Z2516 121),(R (R Z7650 u24 24) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3208 u128 128)⟩,⟨⟨Z770,(R Z4658 u48 48),Z770,Z770⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6894 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2652,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),Z5154,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2093 121),Z7168,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2811⟩,⟨⟨Z491,Z4184,Z491,Z491⟩,⟨(R u91 Z1388 91),(R Z5492 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2354 u38 38),Z7351,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨Z676,Z4464,Z676,Z676⟩,⟨Z1537,(R (R Z6724 u44 44) u108 108),Z1537,Z1537⟩,⟨Z2564,(R (R Z7679 u24 24) u88 88),Z2564,Z2564⟩,(R u64 Z3269 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4704,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1799,(R (R Z6972 u24 24) u88 88),Z1799,Z1799⟩,Z2670,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z918,(R Z4995 u48 48),Z918,Z918⟩,⟨Z1854,Z7024,Z1854,Z1854⟩,Z2697⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3862,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1114,(R Z5251 u48 48),Z1114,Z1114⟩,⟨(R Z2164 u108 108),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z2854⟩,⟨⟨(R u91 Z544 91),Z4268,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z5643,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2407 u48 48),(R (R Z7503 u24 24) u88 88),(R Z2407 u48 48),(R Z2407 u48 48)⟩,(R u121 Z3136 121)⟩,⟨⟨Z706,Z4544,Z706,Z706⟩,⟨(R u27 Z1565 27),Z6803,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2589,Z7755,Z2589,Z2589⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z945 27),Z5077,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1899 101),(R (R Z7083 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2755⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4080,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5366 u48 48),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7261,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z2908 u88 88) u104 104)⟩,⟨⟨(R Z612 u80 80),Z4336,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R Z5737 u48 48),Z1500,Z1500⟩,⟨Z2432,(R (R Z7633 u24 24) u88 88),Z2432,Z2432⟩,Z3178⟩,⟨⟨(R u16 Z728 16),Z4608,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u64 (R u16 Z1625 16) 64),Z6851,(R u64 (R u16 Z1625 16) 64),(R u64 (R u16 Z1625 16) 64)⟩,⟨Z2632,(R (R Z7823 u44 44) u108 108),Z2632,Z2632⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3752,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,(R Z5120 u48 48),Z1009,Z1009⟩,⟨(R u101 Z1996 101),Z7134,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2790⟩,⟨⟨Z463,Z4146,Z463,Z463⟩,⟨Z1352,Z5429,Z1352,Z1352⟩,⟨(R u101 Z2313 101),(R (R Z7332 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z656,Z4416,Z656,Z656⟩,⟨Z1516,(R Z5848 u48 48),Z1516,Z1516⟩,⟨(R u121 Z2532 121),(R (R Z7656 u24 24) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u64 Z3219 64)⟩,⟨⟨(R Z774 u80 80),(R Z4664 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1734 u38 38),(R (R Z6905 u24 24) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2656,Z3512⟩⟩,⟨⟨⟨Z161,Z3814,Z161,Z161⟩,⟨(R u21 Z1044 21),(R Z5173 u48 48),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u121 Z2106 121),Z7177,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2824⟩,⟨⟨Z498,Z4200,Z498,Z498⟩,⟨(R u27 Z1395 27),(R Z5568 u48 48),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,Z7358,Z2361,Z2361⟩,(R u121 Z2981 121)⟩,⟨⟨Z680,Z4480,Z680,Z680⟩,⟨Z1541,Z6750,Z1541,Z1541⟩,⟨Z2570,(R (R Z7685 u24 24) u88 88),Z2570,Z2570⟩,(R u64 Z3277 64)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4720,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1814,(R (R Z6977 u24 24) u88 88),Z1814,Z1814⟩,Z2677,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28470 ok28470)
