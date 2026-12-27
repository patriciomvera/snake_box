import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s20508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (node (lf 97318121808009) (lf 140746616209416) (lf 97318121808009) (lf 97318121808009)) (lf 6375989263) (lf 14093889002893577404478)) (node (node (lf 94568470126724) (lf 139650460008506) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040583343) (lf 7231862351899992031258) (lf 16040583343) (lf 16040583343)) (lf 123710025195679) (lf 3195149)) (node (node (lf 50029859659795) (lf 9297915703657241051164) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526425) (lf 103365904662576) (lf 12953526425) (lf 12953526425)) (lf 1958123) (lf 3424615)) (node (node (lf 10625756967207516209176) (lf 8265105209906579554348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 17114341567) (lf 2007267) (lf 1026927928699289640))) (node (node (node (lf 2483101701) (lf 92369580261406) (lf 2483101701) (lf 2483101701)) (node (lf 128655344107682) (lf 90169349013516) (lf 128655344107682) (lf 128655344107682)) (lf 16107962568) (lf 70927023841345)) (node (node (lf 1237139) (lf 123159530176596) (lf 1237139) (lf 1237139)) (node (lf 11216124835161333678124) (lf 129752707727386) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6510338081) (lf 3309861)) (node (node (lf 33537051025421) (lf 8412553052910864777244) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004373065261210) (lf 107764756545596) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1080994218402152620) (lf 3408249)) (node (node (lf 1351843) (lf 1144030867007455316) (lf 1351843) (lf 1351843)) (lf 106115691421857) (lf 16712114405) (lf 109964250529850))) (node (node (node (lf 1006706695) (lf 105564391079976) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 9445615748240659480588) (lf 15906250925) (lf 15906250925)) (lf 778327) (lf 70926084087873)) (node (node (lf 810733705035399300) (lf 136355548954736) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1482805) (lf 107762877497376) (lf 1482805) (lf 1482805)) (lf 13134604257418382426148) (lf 3522871)) (node (node (lf 18144022421519) (lf 9372026939125384740892) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 130855037943876) (lf 106115557187741) (lf 106115557187741)) (lf 140203907735727) (lf 13087506460)) (node (node (lf 125906229436549) (lf 9298240000213807661152) (lf 125906229436549) (lf 125906229436549)) (lf 9445602264933595480224) (lf 8523849851) (lf 136352865214584))) (node (node (node (lf 110511187370119) (lf 123156845821996) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 90169483231246) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 141303419248833)) (node (node (lf 14429708439) (lf 9150359763266782461976) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 103365099356196) (lf 1564823) (lf 1564823)) (lf 15973802210) (lf 3227975)) (node (node (lf 122608365592731) (lf 1135017068535447592) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697948) (lf 140753327095916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13577380161132323242032) (lf 16913031292)) (node (node (lf 11745419399) (lf 87970057289736) (lf 11745419399) (lf 11745419399)) (lf 179227241070598) (lf 70926889492541) (lf 1080989267981631588)))) (node (node (node (node (lf 1106053) (lf 94568469331996) (lf 1106053) (lf 1106053)) (node (lf 828759099802173604) (lf 140746616209416) (lf 828759099802173604) (lf 828759099802173604)) (lf 1695887) (lf 141304358887615)) (node (node (lf 94568470126724) (lf 123158187999296) (lf 94568470126724) (lf 94568470126724)) (node (lf 8781505959783715618958) (lf 8707601877799440515098) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 140202833862815) (lf 3326221)) (node (node (lf 120407194837147) (lf 7822194192156302082076) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 107763951239216) (lf 16711622809) (lf 16711622809)) (lf 68727060930661) (lf 3309933)) (node (node (lf 123708011454623) (lf 963880283097710638) (lf 123708011454623) (lf 123708011454623)) (lf 12819226783) (lf 1859795) (lf 1026927928967725100))) (node (node (node (lf 4630814725) (lf 13423067166) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 6936768482219049484300) (lf 26941055082509) (lf 26941055082509)) (lf 14295916691) (lf 70927023743073)) (node (node (lf 10537345171) (lf 139652204838996) (lf 10537345171) (lf 10537345171)) (node (lf 132503030849709) (lf 130852219371546) (lf 132503030849709) (lf 132503030849709)) (lf 141302345490593) (lf 3440943)) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723839311931) (lf 122058407919676) (lf 68723839311931) (lf 68723839311931)) (lf 1957999) (lf 3187075)) (node (node (lf 1351717) (lf 1117010368754810966) (lf 1351717) (lf 1351717)) (lf 141300197744801) (lf 16980549845) (lf 954870336271843392))) (node (node (node (lf 9597689991) (lf 123156577386536) (lf 9597689991) (lf 9597689991)) (node (lf 12684992653) (lf 130851279847436) (lf 12684992653) (lf 12684992653)) (lf 14899929238) (lf 141304358969569)) (node (node (lf 954862087519223940) (lf 139654620758136) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12685090997) (lf 129753110380576) (lf 12685090997) (lf 12685090997)) (lf 134706081079493) (lf 3244349)) (node (node (lf 52228882915343) (lf 7895981169550786134046) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 130856782774366) (lf 103916399599773) (lf 103916399599773)) (lf 9372026984762366017742) (lf 13087653934)) (node (node (lf 8412526037914533249156) (lf 9372081019704308629600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1728707) (lf 17114833147) (lf 1008922877850550356))) (node (node (node (lf 900803497552822404) (lf 138550008840236) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 103363622961166) (lf 11879702695) (lf 11879702695)) (lf 14967070875) (lf 9482770506746634698944)) (node (node (lf 2214797321) (lf 1144024266716463128) (lf 2214797321) (lf 2214797321)) (node (lf 4362543157) (lf 8781532974780047196196) (lf 4362543157) (lf 4362543157)) (lf 130857387704486) (lf 3195211)) (node (node (lf 8191075032088930599054) (lf 8855392010868080934952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1564735) (lf 17248952559) (lf 963877532842246168)) (node (node (lf 1384489) (lf 96766150443016) (lf 1384489) (lf 1384489)) (lf 1486246157188972554) (lf 141304224768237) (lf 1080990367493259366)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (node (lf 828759099802157192) (lf 9445372553860781031436) (lf 828759099802157192) (lf 828759099802157192)) (lf 15101190345) (lf 1153061709118554302)) (node (node (lf 9961593105864873598986) (lf 139650862661696) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622121) (lf 96767358402586) (lf 35737416622121) (lf 35737416622121)) (lf 9371954918371161194702) (lf 3260687)) (node (node (lf 837756402579759250) (lf 9150359765465805717532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414197357364863002) (lf 129754184122416) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 13429734148749317144620) (lf 3441009)) (node (node (lf 123708011454617) (lf 9150593972437638709312) (lf 123708011454617) (lf 123708011454617)) (lf 35738221944865) (lf 8121131109) (lf 878307492533633076))) (node (node (node (lf 13221568645) (lf 131951999451166) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 96766418878476) (lf 59926672416781) (lf 59926672416781)) (lf 8043744303020015894674) (lf 70926889590881)) (node (node (lf 14295670931) (lf 136353804124246) (lf 14295670931) (lf 14295670931)) (node (lf 106114751766697) (lf 90170691190816) (lf 106114751766697) (lf 106114751766697)) (lf 15504023779) (lf 3309873)) (node (node (lf 10805813389) (lf 8855446047466539712540) (lf 10805813389) (lf 10805813389)) (node (lf 35738221977645) (lf 122058944790596) (lf 35738221977645) (lf 35738221977645)) (lf 69826438291503) (lf 3416479)) (node (node (lf 88255274378863047984037892) (lf 1144037464077221984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 141300197728417) (lf 16443416757) (lf 1116999922857476160))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 129751768203276) (lf 130304007577765) (lf 130304007577765)) (lf 8120967255) (lf 141304224751857)) (node (node (lf 5838725143) (lf 7822176175558769311768) (lf 5838725143) (lf 5838725143)) (node (lf 16443154597) (lf 140748226822176) (lf 16443154597) (lf 16443154597)) (lf 1099008066820260036) (lf 3440961)) (node (node (lf 105014166282395) (lf 7895981175048344272936) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 2097280) (lf 106115557138589) (lf 106115557138589)) (lf 9372026984762097385646) (lf 1638595)) (node (node (lf 6912548903) (lf 76974940848136) (lf 6912548903) (lf 6912548903)) (lf 178127595151364) (lf 17114816747) (lf 1080981571400237142))) (node (node (node (lf 106507) (lf 131953073193006) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 129751902421006) (lf 97318524477583) (lf 97318524477583)) (lf 1826911) (lf 3252619)) (node (node (lf 88520954929289) (lf 8265105198911463276568) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120705081) (lf 130852890460196) (lf 8120705081) (lf 8120705081)) (lf 7449960547) (lf 3244383)) (node (node (lf 8191210140077751713934) (lf 9150548923247225389096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8523358271) (lf 141303419347121) (lf 954870333855924252)) (node (node (lf 31338833158153) (lf 107761266884616) (lf 31338833158153) (lf 31338833158153)) (lf 1794243) (lf 139104664527037) (lf 1144046259834699888)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (node (lf 15772115119) (lf 9445453618654073847820) (lf 15772115119) (lf 15772115119)) (lf 131956429406408) (lf 2105473)) (node (node (lf 113260302033030) (lf 16644636792) (lf 113260302033030) (lf 113260302033030)) (node (lf 62125695672361) (lf 107762474844186) (lf 62125695672361) (lf 62125695672361)) (lf 9371954918370892693662) (lf 3195163)) (node (node (lf 981886983952621714) (lf 9297942725255005323292) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16845873339) (lf 129754184122416) (lf 16845873339) (lf 16845873339)) (lf 139104396091621) (lf 3391859)) (node (node (lf 1008911880453079192) (lf 9298239982621621616704) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 96716463925156082222497824) (lf 8389566549) (lf 1026927929504596020))) (node (node (node (lf 1351813) (lf 94569274638376) (lf 1351813) (lf 1351813)) (node (lf 59927477723149) (lf 103363488743436) (lf 59927477723149) (lf 59927477723149)) (lf 14295916741) (lf 70926889394241)) (node (node (lf 12147957893) (lf 136354475212896) (lf 12147957893) (lf 12147957893)) (node (lf 1080961229026328744) (lf 8707655924293503942688) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 8634112179769926238370) (lf 3473717)) (node (node (lf 846764701413228684) (lf 9150611967044938924060) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570745373) (lf 140750642741316) (lf 68723570745373) (lf 68723570745373)) (lf 132507192090799) (lf 3441023)) (node (node (lf 99517413531813) (lf 9150593983432754987092) (lf 99517413531813) (lf 99517413531813)) (lf 141300197630113) (lf 140754200461496) (lf 117661167542358))) (node (node (node (lf 1188963496369373188) (lf 105564659515436) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812884133) (lf 84671925010446) (lf 130304812884133) (lf 130304812884133)) (lf 6510256153) (lf 141304224555201)) (node (node (lf 14429659287) (lf 9297915701458217795608) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 8191147092427720228900) (lf 1564857) (lf 1564857)) (lf 9003074083391570215076) (lf 3227973)) (node (node (lf 122606352326799) (lf 7896071247040891846696) (lf 122606352326799) (lf 122606352326799)) (node (lf 103915996946589) (lf 130856782774366) (lf 103915996946589) (lf 103915996946589)) (lf 62129856946225) (lf 15302418532)) (node (node (lf 11342766215) (lf 78074452492296) (lf 11342766215) (lf 11342766215)) (lf 954873085387358340) (lf 16846119099) (lf 1117015865977405536))) (node (node (node (lf 1206980094170578948) (lf 123157785346106) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403519221903) (lf 140747018862606) (lf 131403519221903) (lf 131403519221903)) (lf 69825364418591) (lf 3227913)) (node (node (lf 101715631349897) (lf 8264852999531353325596) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 130852890460196) (lf 12416622761) (lf 12416622761)) (lf 16846266603) (lf 3391845)) (node (node (lf 10625612834976808796184) (lf 9150666016837537234984) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 8523341871) (lf 1007733) (lf 1116999920441557020)) (node (node (lf 97318121824421) (lf 122054918258696) (lf 97318121824421) (lf 97318121824421)) (lf 778319) (lf 1139548161054703804) (lf 92369177608216))))) (node (node (node (node (node (lf 155655) (lf 131951596797976) (lf 155655) (lf 155655)) (node (lf 101716168319113) (lf 122054918258696) (lf 101716168319113) (lf 101716168319113)) (lf 7449731087) (lf 14093889002893577273406)) (node (node (lf 10470137988) (lf 13423345728) (lf 10470137988) (lf 10470137988)) (node (lf 16040452239) (lf 90170288537626) (lf 16040452239) (lf 16040452239)) (lf 140202833862871) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 6420241642551826022428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 8707709976285125509168) (lf 16711688377) (lf 16711688377)) (lf 1925347) (lf 3178861)) (node (node (lf 106113677910173) (lf 9150548925446248644652) (lf 106113677910173) (lf 106113677910173)) (lf 12819325103) (lf 2007251) (lf 1080971124227833896))) (node (node (node (lf 4630585349) (lf 94568603549726) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124066) (lf 90169349013516) (lf 128655344124066) (lf 128655344124066)) (lf 5839167571) (lf 70927023808625)) (node (node (lf 1269907) (lf 125358553464916) (lf 1269907) (lf 1269907)) (node (lf 11216124835161333678120) (lf 130852219371546) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 8657838113) (lf 3375401)) (node (node (lf 33537319477261) (lf 9297996768450533867548) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 122058407919676) (lf 1548349) (lf 1548349)) (lf 1135039063399415980) (lf 3424633)) (node (node (lf 15235063971) (lf 1008923977697722454) (lf 15235063971) (lf 15235063971)) (lf 141300197744829) (lf 16712114389) (lf 954870335869190202))) (node (node (node (lf 73735) (lf 13423149096) (lf 73735) (lf 73735)) (node (lf 12684992677) (lf 122055186694156) (lf 12684992677) (lf 12684992677)) (lf 14899929298) (lf 141304359002337)) (node (node (lf 954848893111255172) (lf 138554572243056) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11363716799950966136868) (lf 9445615759235775758368) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 130307497681093) (lf 3359035)) (node (node (lf 52229017165839) (lf 9298275991627431346204) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472891) (lf 140750642741316) (lf 139101174472891) (lf 139101174472891)) (lf 140203773485231) (lf 13087522846)) (node (node (lf 6641602578041397330052) (lf 9372026976508780085344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933327044768) (lf 8389615675) (lf 138551888470140))) (node (node (node (lf 110511187370117) (lf 125355869110316) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 9445471634152094990350) (lf 61026184060943) (lf 61026184060943)) (lf 6376087579) (lf 9482770506747171700960)) (node (node (lf 14429642887) (lf 963880281621315608) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 8707709969688055742500) (lf 1368215) (lf 1368215)) (lf 130857387704486) (lf 3260743)) (node (node (lf 122606218043535) (lf 1144024267790204968) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 140753461313646) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 141303419363565) (lf 17047249022)) (node (node (lf 15503581351) (lf 9445453616455050592264) (lf 15503581351) (lf 15503581351)) (lf 1468229559387799558) (lf 14020102025499227619436) (lf 1117018065000661092)))) (node (node (node (node (lf 1204357) (lf 95667980976156) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 9445804897225986129928) (lf 792726454291169416) (lf 792726454291169416)) (lf 16040845519) (lf 141304358756543)) (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9445471640749164757018) (lf 1450033) (lf 1450033)) (lf 140202699612375) (lf 3162383)) (node (node (lf 120409073885339) (lf 8264916049926136627228) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 8781532981377116962864) (lf 1531963) (lf 1531963)) (lf 62129722662957) (lf 3342701)) (node (node (lf 106113677893785) (lf 9150539925943575281722) (lf 106113677893785) (lf 106113677893785)) (lf 17114325167) (lf 137455329886418) (lf 1080971124496269356))) (node (node (node (lf 9463472261) (lf 116558836432926) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 7231916387398939181068) (lf 59926672416805) (lf 59926672416805)) (lf 14698602707) (lf 70927023743041)) (node (node (lf 12147957907) (lf 123159664394326) (lf 12147957907) (lf 12147957907)) (node (lf 106114751783081) (lf 140747824168986) (lf 106114751783081) (lf 106114751783081)) (lf 17248821409) (lf 3178801)) (node (node (lf 103914654638235) (lf 9298113862040845713436) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860085) (lf 129754989428796) (lf 68723570860085) (lf 68723570860085)) (lf 69826572574823) (lf 3219847)) (node (node (lf 55528088969251) (lf 1144031966519083094) (lf 55528088969251) (lf 55528088969251)) (lf 106115557171377) (lf 16980549813) (lf 1008913531800387648))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 140746884644876) (lf 15906349229) (lf 15906349229)) (lf 6510272597) (lf 141304358969537)) (node (node (lf 954862087519273092) (lf 139654889193596) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622757) (lf 122056528871456) (lf 12416622757) (lf 12416622757)) (lf 134706081079461) (lf 3350935)) (node (node (lf 52228882882575) (lf 8264916051025648255006) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 140752387571806) (lf 139100906021037) (lf 139100906021037)) (lf 9372026984762366017710) (lf 13087703092)) (node (node (lf 8412526040113556504708) (lf 9298276037806919712880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1859779) (lf 16980599019) (lf 1080980471888609364))) (node (node (node (lf 900812293645844612) (lf 139649520484396) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819243183) (lf 107761669537806) (lf 12819243183) (lf 12819243183)) (lf 14698569883) (lf 9482770504547611443392)) (node (node (lf 3825410057) (lf 7896161310237346398232) (lf 3825410057) (lf 3825410057)) (node (lf 3825639465) (lf 122056797306916) (lf 3825639465) (lf 3825639465)) (lf 1925227) (lf 3342667)) (node (node (lf 8191210140627843104918) (lf 9150539916047970631720) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592315) (lf 141303419363505) (lf 1008913529116033048)) (node (node (lf 22542605918217) (lf 8191147077034557440008) (lf 22542605918217) (lf 22542605918217)) (lf 1695939) (lf 139105067180221) (lf 1144040762276560998)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (node (lf 12550791341) (lf 84671790792716) (lf 12550791341) (lf 12550791341)) (lf 16174932169) (lf 1153061709118423230)) (node (node (lf 81605370723245044522893318) (lf 14362935382) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688745) (lf 8707655920994969059354) (lf 62125695688745) (lf 62125695688745)) (lf 8265145767599913156766) (lf 3293455)) (node (node (lf 981871590655615122) (lf 9297933718055750565916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819341499) (lf 130853695766576) (lf 12819341499) (lf 12819341499)) (lf 13429788193594314407980) (lf 3457393)) (node (node (lf 864779649745649816) (lf 9298167925027583557696) (lf 864779649745649816) (lf 864779649745649816)) (lf 70922862567473) (lf 8121131093) (lf 109964250480692))) (node (node (node (lf 1155205) (lf 136350046027806) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 8707655913298387664908) (lf 33538124849165) (lf 33538124849165)) (lf 1744981) (lf 70926889590849)) (node (node (lf 10537345157) (lf 139652339056726) (lf 10537345157) (lf 10537345157)) (node (lf 132503030833321) (lf 90170691190816) (lf 132503030833321) (lf 132503030833321)) (lf 15772459235) (lf 3375413)) (node (node (lf 12684894365) (lf 9150593952646429409308) (lf 12684894365) (lf 12684894365)) (node (lf 68723839311925) (lf 1605700) (lf 68723839311925) (lf 68723839311925)) (lf 110620845065368920025317422) (lf 3539325)) (node (node (lf 88255274414894044026257412) (lf 1144050658216755320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115288670369) (lf 1693423836756607032) (lf 1135014321366990912))) (node (node (node (lf 747680011046158471) (lf 139649252048936) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304812916909) (lf 130851279847436) (lf 130304812916909) (lf 130304812916909)) (lf 6510272537) (lf 141304224751841)) (node (node (lf 10268893331) (lf 7895963151853741735960) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675520925860) (lf 6936768495413189017636) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1099008066820260004) (lf 3547567)) (node (node (lf 122606352326811) (lf 7822257249148155150376) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 130857722298476) (lf 139101174472885) (lf 139101174472885)) (lf 9372022478413690945710) (lf 14228676692)) (node (node (lf 6912598055) (lf 76974940848136) (lf 6912598055) (lf 6912598055)) (lf 1459221260487139332) (lf 17114816731) (lf 1117010368419266646))) (node (node (node (lf 122891) (lf 138550143057966) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 122055320911886) (lf 131403519221927) (lf 131403519221927)) (lf 69825498701911) (lf 3383707)) (node (node (lf 10805780617) (lf 9150548914451132366872) (lf 10805780617) (lf 10805780617)) (node (lf 3825541145) (lf 140748495257636) (lf 3825541145) (lf 3825541145)) (lf 8255299691) (lf 3277151)) (node (node (lf 1318945) (lf 9298122875837170237480) (lf 1318945) (lf 1318945)) (lf 4228341791) (lf 16175177905) (lf 963877533110681628)) (node (node (lf 10920724719606218145828) (lf 107761266884616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1925315) (lf 1153060609606975724) (lf 1135043458626453624)))) (node (node (node (node (lf 1597603) (lf 136349911810076) (lf 1597603) (lf 1597603)) (node (lf 102266259734690) (lf 6493992581253686394892) (lf 102266259734690) (lf 102266259734690)) (lf 15034073288) (lf 70927023841401)) (node (node (lf 113261375774854) (lf 16913072252) (lf 113261375774854) (lf 113261375774854)) (node (lf 62126769446957) (lf 8781532969282489057306) (lf 62126769446957) (lf 62126769446957)) (lf 9371950412022486253726) (lf 3522845)) (node (node (lf 1286173) (lf 900822190524940316) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 130853695766576) (lf 138001394393243) (lf 138001394393243)) (lf 132507057823917) (lf 3473779)) (node (node (lf 1008911880453062808) (lf 9372026958916594040896) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 96718788228421268288241712) (lf 8389566517) (lf 1080971125033140276))) (node (node (node (lf 1613957) (lf 95668786282536) (lf 1613957) (lf 1613957)) (node (lf 11879686309) (lf 107761535320076) (lf 11879686309) (lf 11879686309)) (lf 16443416773) (lf 70926621089889)) (node (node (lf 14295441541) (lf 138553498501216) (lf 14295441541) (lf 14295441541)) (node (lf 1080969475564880044) (lf 103364830920736) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1876069) (lf 3359031)) (node (node (lf 1302559) (lf 9298185919634883772444) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 122058944790596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 140203907735783) (lf 3473791)) (node (node (lf 125905692598437) (lf 9150593984532266614870) (lf 125905692598437) (lf 125905692598437)) (lf 7121298999747529801888) (lf 16712106168) (lf 125357748936804))) (node (node (node (lf 1188972292462395396) (lf 13423181868) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739076749) (lf 87970459942926) (lf 130303739076749) (lf 130303739076749)) (lf 8120868889) (lf 141303956250849)) (node (node (lf 10671546515) (lf 9371702677753190219800) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 8707655926492527198244) (lf 1515687) (lf 1515687)) (lf 1099008066820014244) (lf 3342661)) (node (node (lf 87421577519247) (lf 9298023796645367906344) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 140752387571806) (lf 139100905971885) (lf 139100905971885)) (lf 70926084202545) (lf 15436636262)) (node (node (lf 15503532199) (lf 84671522357256) (lf 15503532199) (lf 15503532199)) (lf 1026930679425286276) (lf 9372081034554964132026) (lf 1135030264486920288))) (node (node (node (lf 1206988890263601156) (lf 131953878499386) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11745419407) (lf 9445795893325266255886) (lf 11745419407) (lf 11745419407)) (lf 105785658228184424664186958) (lf 3260681)) (node (node (lf 828750302635278472) (lf 8412426952121298173980) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 140748495257636) (lf 12416622745) (lf 12416622745)) (lf 1941739) (lf 3457381)) (node (node (lf 10625756950164884652056) (lf 9372080988917983051816) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12953575611) (lf 1007715) (lf 1080971123556745246)) (node (node (lf 92919941079177) (lf 1114120) (lf 92919941079177) (lf 92919941079177)) (lf 909391) (lf 1153060609204256956) (lf 13423018008))))) (node (node (node (node (node (lf 286727) (lf 136349643374616) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 8707863076682223829000) (lf 101716705222793) (lf 101716705222793)) (lf 1827023) (lf 141304358985967)) (node (node (lf 11543879812) (lf 116561118134336) (lf 11543879812) (lf 11543879812)) (node (lf 131403384938639) (lf 8191093043734633545754) (lf 131403384938639) (lf 131403384938639)) (lf 123710025162911) (lf 3260685)) (node (node (lf 85232590957989897477251082) (lf 6862963500321660567580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 107763951239216) (lf 12416524441) (lf 12416524441)) (lf 2056427) (lf 3195245)) (node (node (lf 106113677910169) (lf 9371909854331165917228) (lf 106113677910169) (lf 106113677910169)) (lf 12819325087) (lf 2056419) (lf 1144021519011135528))) (node (node (node (lf 2483134469) (lf 95668115193886) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 8707601870102859120652) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 70927023808609)) (node (node (lf 1728659) (lf 136353669906516) (lf 1728659) (lf 1728659)) (node (lf 11216124835161333661736) (lf 140747824168986) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 17248821471) (lf 3424553)) (node (node (lf 1279055281669775386) (lf 1026930676673052700) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 35738222026805) (lf 1540156) (lf 35738222026805) (lf 35738222026805)) (lf 1135037413930598572) (lf 3449251)) (node (node (lf 1368227) (lf 1035945575461994582) (lf 1368227) (lf 1368227)) (lf 106115691323553) (lf 16712114357) (lf 1080971125435793466))) (node (node (node (lf 1543626759) (lf 116559507521576) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 1146892) (lf 11611185293) (lf 11611185293)) (lf 122060220809366) (lf 141304359002305)) (node (node (lf 954862087519273106) (lf 139654083887216) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1387172460931514421) (lf 122056528871456) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 130307497681061) (lf 3391803)) (node (node (lf 17044242358287) (lf 9372080982320913285148) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 1818718) (lf 103916399665325) (lf 103916399665325)) (lf 140203773452463) (lf 13087604776)) (node (node (lf 8412526040113757855906) (lf 9298276029010826690656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 9445602263833815416992) (lf 8523833435) (lf 139651400097918))) (node (node (node (lf 110512261243017) (lf 131952938975276) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049777679) (lf 96766553096206) (lf 61026049777679) (lf 61026049777679)) (lf 14967070931) (lf 9482770506747171700928)) (node (node (lf 7895918115861830975622) (lf 1008916277895102488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104465954029718) (lf 107763145932836) (lf 104465954029718) (lf 104465954029718)) (lf 15503999142) (lf 3342663)) (node (node (lf 122608365592719) (lf 7896161319033439420456) (lf 122608365592719) (lf 122608365592719)) (lf 9298010295745849426076) (lf 16175194349) (lf 109964250251288)) (node (node (lf 15503515783) (lf 90169080578056) (lf 15503515783) (lf 15503515783)) (lf 13490495625) (lf 114852675792889672658419772) (lf 1135032463510175844)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 78074720927756) (lf 828755251310133384) (lf 828755251310133384)) (lf 14966972559) (lf 140203773386943)) (node (node (lf 9961593097067773902854) (lf 136352327729216) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941189365801) (lf 7231916395095520575514) (lf 26941189365801) (lf 26941189365801)) (lf 122610245099679) (lf 3211535)) (node (node (lf 120407194820755) (lf 8412490002516081475612) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414197357364871227) (lf 122057602613296) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 68727060930605) (lf 3285391)) (node (node (lf 123705863938201) (lf 1117002671636545600) (lf 123705863938201) (lf 123705863938201)) (lf 17114325151) (lf 2007157) (lf 1135014320024813612))) (node (node (node (lf 1122437) (lf 117658348077086) (lf 1122437) (lf 1122437)) (node (lf 33538393350157) (lf 96766418878476) (lf 33538393350157) (lf 33538393350157)) (lf 14430134419) (lf 70927023611969)) (node (node (lf 14295441555) (lf 126458199326806) (lf 14295441555) (lf 14295441555)) (node (lf 132503030849705) (lf 9445795899922336022554) (lf 132503030849705) (lf 132503030849705)) (lf 140752589668512) (lf 3211569)) (node (node (lf 10537361549) (lf 8265105201110486532124) (lf 10537361549) (lf 10537361549)) (node (lf 68723570860077) (lf 130854501072956) (lf 68723570860077) (lf 68723570860077)) (lf 62129856897071) (lf 3375485)) (node (node (lf 55528357437477) (lf 1117015866312949856) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171361) (lf 16443547861) (lf 1026927930309902400))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 122055186694156) (lf 15906218125) (lf 15906218125)) (lf 8120885333) (lf 141304358904001)) (node (node (lf 2080579607) (lf 6641584554839210524696) (lf 2080579607) (lf 2080579607)) (node (lf 12685058213) (lf 129753110380576) (lf 12685058213) (lf 12685058213)) (lf 130307497435301) (lf 3375425)) (node (node (lf 88521357615255) (lf 9371720695450234617886) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 1933420) (lf 139100906021021) (lf 139100906021021)) (lf 8855513644349823500462) (lf 13087752250)) (node (node (lf 8412526040113757855876) (lf 9372063014101892137072) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1613893) (lf 16980599003) (lf 1135023667417153620))) (node (node (node (lf 900812294652502150) (lf 102266258800686) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702671) (lf 9445615749340171108366) (lf 11879702671) (lf 11879702671)) (lf 16846119067) (lf 9482761497348356702400)) (node (node (lf 10805780631) (lf 8265096191712208519192) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 1343524) (lf 8120639541) (lf 8120639541)) (lf 7449976939) (lf 3277145)) (node (node (lf 8191210140627843104910) (lf 8265105207707556298792) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362592303) (lf 16175194289) (lf 1080971123154092056)) (node (node (lf 26940786663433) (lf 96766150443016) (lf 26940786663433) (lf 26940786663433)) (lf 1794255) (lf 141304224719085) (lf 1117024662070427760)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (node (lf 15772016813) (lf 87970325725196) (lf 15772016813) (lf 15772016813)) (lf 16175079631) (lf 1153061708313116862)) (node (node (lf 96217938911367) (lf 15302459492) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446959) (lf 103364428267546) (lf 62126769446959) (lf 62126769446959)) (lf 9371954918371161194654) (lf 3326223)) (node (node (lf 981886983952629915) (lf 9371720694350722990108) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105016045559963) (lf 122057602613296) (lf 105016045559963) (lf 105016045559963)) (lf 132507057873125) (lf 3482023)) (node (node (lf 1008894837821505688) (lf 9371954901322555981888) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 70922862567457) (lf 8121131061) (lf 954870335466537012))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 7231970430594467725324) (lf 59927477723173) (lf 59927477723173)) (lf 5704933445) (lf 70926889525345)) (node (node (lf 12147990681) (lf 125359358771296) (lf 12147990681) (lf 12147990681)) (node (lf 132504104607917) (lf 96767761055776) (lf 132504104607917) (lf 132504104607917)) (lf 15369789603) (lf 3391797)) (node (node (lf 103914654638221) (lf 9298167905236374257692) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 129755526299716) (lf 68723839311901) (lf 68723839311901)) (lf 110621361578709332567638062) (lf 3359103)) (node (node (lf 99517413499043) (lf 8265105231896812109908) (lf 99517413499043) (lf 99517413499043)) (lf 141300197695665) (lf 17181909236) (lf 1144021520621748288))) (node (node (node (lf 1122313) (lf 95669054717996) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 140746884644876) (lf 130304007577741) (lf 130304007577741)) (lf 8120885273) (lf 141304224751809)) (node (node (lf 10671562903) (lf 8264898033328603856920) (lf 10671562903) (lf 10671562903)) (node (lf 516135) (lf 7231916400593078714404) (lf 516135) (lf 516135)) (lf 1062975421309026468) (lf 3178821)) (node (node (lf 88521357582479) (lf 7896044225443127574568) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 140753327095916) (lf 106115557073053) (lf 106115557073053)) (lf 1974385) (lf 14362894422)) (node (node (lf 11342766243) (lf 9445363544462503018504) (lf 11342766243) (lf 11342766243)) (lf 125908377215173) (lf 17114816699) (lf 1026943873429831776))) (node (node (node (lf 221195) (lf 105565196386356) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 129751902421006) (lf 105015240155279) (lf 105015240155279)) (lf 53332690001951) (lf 3178761)) (node (node (lf 12416458905) (lf 9150593950447406153752) (lf 12416458905) (lf 12416458905)) (node (lf 8120639529) (lf 122056797306916) (lf 8120639529) (lf 8120639529)) (lf 16040960235) (lf 3318163)) (node (node (lf 18144022470681) (lf 9150593959243499175976) (lf 18144022470681) (lf 18144022470681)) (lf 8523341883) (lf 17248952497) (lf 1008913529384468508)) (node (node (lf 10920724715757726105608) (lf 8781532959386884407304) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1925339) (lf 1153060609606975676) (lf 1144050657881211000)))) (node (node (node (node (lf 873787397950718084) (lf 138548935098396) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128654538801314) (lf 6936714439023520940044) (lf 128654538801314) (lf 128654538801314)) (lf 16107815112) (lf 70927023841393)) (node (node (lf 113261375897743) (lf 17047289982) (lf 113261375897743) (lf 113261375897743)) (node (lf 62126769446953) (lf 122056126218266) (lf 62126769446953) (lf 62126769446953)) (lf 1843297) (lf 3211553)) (node (node (lf 18143888236557) (lf 7822257242551085383708) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325083) (lf 140749300564016) (lf 12819325083) (lf 12819325083)) (lf 139104396091565) (lf 3252619)) (node (node (lf 1335331) (lf 9298276011418640646208) (lf 1335331) (lf 1335331)) (lf 96718788228421268288241696) (lf 7852564565) (lf 1116999922052169780))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (node (lf 12685025453) (lf 8191237151226128269324) (lf 12685025453) (lf 12685025453)) (lf 134154714497220) (lf 70926621089857)) (node (node (lf 14295670937) (lf 139653010145376) (lf 14295670937) (lf 14295670937)) (node (lf 1080969475564880040) (lf 103364830920736) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 64328745918533) (lf 3408183)) (node (node (lf 18144022454287) (lf 9371972895929856196636) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 9445732872617296904260) (lf 106115557187765) (lf 106115557187765)) (lf 132507192058031) (lf 3539327)) (node (node (lf 125906229469349) (lf 9371954913417183887446) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545776) (lf 17181909176) (lf 126457260564582))) (node (node (node (lf 1188972293469052934) (lf 116559775957036) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304812884109) (lf 9445453619753585475598) (lf 130304812884109) (lf 130304812884109)) (lf 8120967193) (lf 141303956250817)) (node (node (lf 14429642899) (lf 7822194189957278826520) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 7231970443788607258660) (lf 1515671) (lf 1515671)) (lf 1892455) (lf 3162439)) (node (node (lf 105014032031887) (lf 9371810772940340330536) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905906333) (lf 9445804944504986124382) (lf 139100905906333) (lf 139100905906333)) (lf 70926084186161) (lf 16107724912)) (node (node (lf 11745419427) (lf 84671522357256) (lf 11745419427) (lf 11745419427)) (lf 1026937276495052932) (lf 2072701) (lf 1144037463741677664))) (node (node (node (lf 1206988891270258698) (lf 136351925076026) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16040452263) (lf 87971265249306) (lf 16040452263) (lf 16040452263)) (lf 105784551419033653416149022) (lf 3326217)) (node (node (lf 1269787) (lf 9371657643955939688476) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9445795905419894161444) (lf 16711622837) (lf 16711622837)) (lf 16040943843) (lf 3359079)) (node (node (lf 10625756967207516225564) (lf 7896161321232462676012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953575599) (lf 1666398940121808978) (lf 109964250382376)) (node (node (lf 97318121824393) (lf 129751499767816) (lf 97318121824393) (lf 97318121824393)) (lf 647183) (lf 2089087) (lf 116558433779736))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 92369446043676) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 6789194545579406164104) (lf 130851011411976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1958095) (lf 141304358887647)) (node (node (lf 11544002701) (lf 117660629778496) (lf 11544002701) (lf 11544002701)) (node (lf 131404458745999) (lf 90170288537626) (lf 131404458745999) (lf 131404458745999)) (lf 140202833862863) (lf 3293453)) (node (node (lf 102815008792731) (lf 900814493943431196) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 8191237171017337569328) (lf 16711622825) (lf 16711622825)) (lf 1941613) (lf 3244397)) (node (node (lf 123705863954585) (lf 9371954890327439704108) (lf 123705863954585) (lf 123705863954585)) (lf 17114325179) (lf 2056403) (lf 878307491996762156))) (node (node (node (lf 4630618117) (lf 105563719991326) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350181) (lf 9445471633052583362572) (lf 33538393350181) (lf 33538393350181)) (lf 14698586323) (lf 70927023808577)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 129752707727386) (lf 97318524526761) (lf 97318524526761)) (lf 15101321377) (lf 3457321)) (node (node (lf 10805813403) (lf 1135017067730141212) (lf 10805813403) (lf 10805813403)) (node (lf 35738222026797) (lf 130854501072956) (lf 35738222026797) (lf 35738222026797)) (lf 1135039063399366828) (lf 3473785)) (node (node (lf 1859747) (lf 1080981571735781462) (lf 1859747) (lf 1859747)) (lf 141300197744817) (lf 16980549861) (lf 109964250579008))) (node (node (node (lf 122887) (lf 117659019165736) (lf 122887) (lf 122887)) (node (lf 15906218149) (lf 129751768203276) (lf 15906218149) (lf 15906218149)) (lf 14430126230) (lf 141304358969585)) (node (node (lf 954862087250788484) (lf 138555109113976) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 103916265447589) (lf 1310752) (lf 103916265447589) (lf 103916265447589)) (lf 125909316706469) (lf 3522875)) (node (node (lf 52228882915351) (lf 7822176178857304195102) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021045) (lf 129757271130206) (lf 139100906021045) (lf 139100906021045)) (lf 140203773255855) (lf 13087637548)) (node (node (lf 8412490009117514285188) (lf 9372063005305799114848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1614019) (lf 8523833403) (lf 963886881576763476))) (node (node (node (lf 756688309476966532) (lf 136350985551916) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11142328850567662002214) (lf 103363622961166) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 16846151899) (lf 9482770506747171569856)) (node (node (lf 1253401) (lf 1117002668952191000) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8707745998485074772004) (lf 1515577) (lf 1515577)) (lf 15973802150) (lf 3162443)) (node (node (lf 7010483411371519295630) (lf 8265096200508301541416) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9298023808193998979228) (lf 132507192107185) (lf 954870333587488792)) (node (node (lf 8486285992611741450374) (lf 90169080578056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13490487432) (lf 14020102025499227619388) (lf 1144039662764933220)))) (node (node (node (node (lf 1597573) (lf 13423050780) (lf 1597573) (lf 1597573)) (node (lf 828759099802173576) (lf 78074720927756) (lf 828759099802173576) (lf 828759099802173576)) (lf 16040714383) (lf 1153061709118554334)) (node (node (lf 9961593105863866925062) (lf 138551351017536) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695688749) (lf 96767358402586) (lf 62125695688749) (lf 62125695688749)) (lf 140202699612319) (lf 3244303)) (node (node (lf 120409073901723) (lf 8855211860285916020764) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751533025091610) (lf 1441840) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 68726792429613) (lf 3309935)) (node (node (lf 123708011454621) (lf 8855446067257749012544) (lf 123708011454621) (lf 123708011454621)) (lf 1581121) (lf 8389599349) (lf 1080971124630487086))) (node (node (node (lf 11074084997) (lf 123155906297886) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 8191147079233580695564) (lf 59927477755949) (lf 59927477755949)) (lf 14698569875) (lf 70926889590897)) (node (node (lf 14295474323) (lf 131955757547606) (lf 14295474323) (lf 14295474323)) (node (lf 132504104607919) (lf 6936714450018637217824) (lf 132504104607919) (lf 132504104607919)) (lf 6913040483) (lf 3244337)) (node (node (lf 12684861595) (lf 9371909845535072895004) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860061) (lf 140750105870396) (lf 68723570860061) (lf 68723570860061)) (lf 69826572574767) (lf 3391869)) (node (node (lf 55528894308389) (lf 1135030264822464608) (lf 55528894308389) (lf 55528894308389)) (lf 106115557105825) (lf 16443547829) (lf 1080971125838446656))) (node (node (node (lf 10134610055) (lf 136350717116456) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 9445732841830971326476) (lf 103915728511141) (lf 103915728511141)) (lf 5839167513) (lf 141304358772929)) (node (node (lf 5838675991) (lf 6862945483724127797272) (lf 5838675991) (lf 5838675991)) (node (lf 134702859460773) (lf 130852622024736) (lf 134702859460773) (lf 134702859460773)) (lf 134705543946405) (lf 3408193)) (node (node (lf 88521357615247) (lf 9150539910550412492830) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138605) (lf 1949806) (lf 106115557138605) (lf 106115557138605)) (lf 9372026984762365821102) (lf 13087801408)) (node (node (lf 3154452519) (lf 9372081028500401651824) (lf 3154452519) (lf 3154452519)) (lf 178126521409540) (lf 16980598971) (lf 1008923977362178134))) (node (node (node (lf 900812294652502148) (lf 105564793733166) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040468655) (lf 1163278) (lf 16040468655) (lf 16040468655)) (lf 1126021967331868826) (lf 3227907)) (node (node (lf 10268893321) (lf 9150539907251877609496) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 129753378816036) (lf 4362543145) (lf 4362543145)) (lf 8255283307) (lf 3211615)) (node (node (lf 8191210140627843072142) (lf 8855401018067335692328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362592287) (lf 17248952557) (lf 1116999920173121560)) (node (node (lf 26940786647049) (lf 103363220307976) (lf 26940786647049) (lf 26940786647049)) (lf 1925327) (lf 141304224653501) (lf 1135039060579942512)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (node (lf 15772115117) (lf 87970325725196) (lf 15772115117) (lf 15772115117)) (lf 16175079625) (lf 1148555359906676926)) (node (node (lf 95668115988614) (lf 15436677222) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737416605737) (lf 107762474844186) (lf 35737416605737) (lf 35737416605737)) (lf 9371954918371161129118) (lf 3162395)) (node (node (lf 981886983818403986) (lf 6862972507520915324956) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107355) (lf 8707863098672456384560) (lf 12685107355) (lf 12685107355)) (lf 132507057873069) (lf 3359091)) (node (node (lf 1008911880453079196) (lf 9150666030031676768320) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 70922862469153) (lf 8389566565) (lf 1008913530995081268))) (node (node (node (lf 13221601413) (lf 139648580960286) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 103363488743436) (lf 59926403915789) (lf 59926403915789)) (lf 7852433477) (lf 70926889525313)) (node (node (lf 14295474329) (lf 131956428636256) (lf 14295474329) (lf 14295474329)) (node (lf 864788446912544936) (lf 96767761055776) (lf 864788446912544936) (lf 864788446912544936)) (lf 15504007331) (lf 3424565)) (node (node (lf 12684861581) (lf 9371954881531346681884) (lf 12684861581) (lf 12684861581)) (node (lf 68723570810909) (lf 130855037943876) (lf 68723570810909) (lf 68723570810909)) (lf 140203907735787) (lf 3383707)) (node (node (lf 125906229436579) (lf 9150548947436481200212) (lf 125906229436579) (lf 125906229436579)) (lf 141300197695649) (lf 140754200461496) (lf 116561655914580))) (node (node (node (lf 9740061028098481635332) (lf 102266124582956) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915460010125) (lf 84671925010446) (lf 103915460010125) (lf 103915460010125)) (lf 8120967253) (lf 141304224686305)) (node (node (lf 10268893319) (lf 8855193843688383250456) (lf 10268893319) (lf 10268893319)) (node (lf 1396149973103722518) (lf 96768029491236) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1099004218327990436) (lf 3195205)) (node (node (lf 105014166282383) (lf 900825489865179176) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472877) (lf 129757271130206) (lf 139101174472877) (lf 139101174472877)) (lf 70926084202605) (lf 15033983072)) (node (node (lf 11745435815) (lf 78074452492296) (lf 11745435815) (lf 11745435815)) (lf 117111478853765) (lf 16846250171) (lf 1080987068958376032))) (node (node (node (lf 1155085) (lf 116560715481146) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 130851414065166) (lf 131404458762415) (lf 131404458762415)) (lf 69825498701855) (lf 3211529)) (node (node (lf 12416393353) (lf 7895918118056491204636) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8707863092075386617892) (lf 12953526453) (lf 12953526453)) (lf 15906726115) (lf 3342687)) (node (node (lf 35736342749209) (lf 9298167911833444024360) (lf 35736342749209) (lf 35736342749209)) (lf 4228243487) (lf 1153054011731837104) (lf 1026927927893983260)) (node (node (lf 10920724719606218145800) (lf 9445615746041636225032) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 128657491869890) (lf 1153060609606910140) (lf 1144052856904466556)))) (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (node (lf 128655344124076) (lf 7231862344203410636812) (lf 128655344124076) (lf 128655344124076)) (lf 16107962574) (lf 70927023841377)) (node (node (lf 927837191354310790) (lf 117661971955796) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11216124826914795126824) (lf 1261594) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8657838175) (lf 3277089)) (node (node (lf 33537319477275) (lf 8264979100320919928860) (lf 33537319477275) (lf 33537319477275)) (node (lf 16845856923) (lf 107764756545596) (lf 16845856923) (lf 16845856923)) (lf 1135039063399416036) (lf 3375481)) (node (node (lf 11208532131) (lf 9372062987713613070400) (lf 11208532131) (lf 11208532131)) (lf 106115691421873) (lf 16980582645) (lf 1144021519816441908))) (node (node (node (lf 1105927) (lf 102265856147496) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 107761535320076) (lf 11879686285) (lf 11879686285)) (lf 1761367) (lf 70926620958785)) (node (node (lf 14295670941) (lf 136354743648356) (lf 14295670941) (lf 14295670941)) (node (lf 1080969475564863656) (lf 107762877497376) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 59930162274341) (lf 3424567)) (node (node (lf 52229017165851) (lf 9298239962830412316700) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 129755526299716) (lf 106115557187757) (lf 106115557187757)) (lf 140203907735759) (lf 13087473688)) (node (node (lf 125906229502117) (lf 9150666047623862812768) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 2056315) (lf 131954818703472))) (node (node (node (lf 1188972293469052932) (lf 117659287601196) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8707709976289488437388) (lf 90169483231246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1549291054145634328) (lf 141303956119745)) (node (node (lf 10671546503) (lf 7895981166252251250712) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 103365099356196) (lf 1564839) (lf 1564839)) (lf 1612349146651181094) (lf 3211591)) (node (node (lf 122606218076303) (lf 1117002670025932840) (lf 122606218076303) (lf 122606218076303)) (node (lf 7084401006900703232156) (lf 130857722298476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1657395039200723052) (lf 16644595832)) (node (node (lf 15503515811) (lf 87970057289736) (lf 15503515811) (lf 15503515811)) (lf 179226167328774) (lf 70926889607277) (lf 1035953271707844708))) (node (node (node (lf 9887652997285959254020) (lf 138550948364346) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819226767) (lf 6493992588950267789338) (lf 12819226767) (lf 12819226767)) (lf 140202833862875) (lf 3178765)) (node (node (lf 32437673631771) (lf 8412471988117571960860) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 7231970450385677025328) (lf 12953526441) (lf 12953526441)) (lf 16846282987) (lf 3408231)) (node (node (lf 10625756967207516225560) (lf 9150539918246993887276) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 12953575583) (lf 2056437) (lf 1008913530189774888)) (node (node (lf 101716705222821) (lf 130851011411976) (lf 101716705222821) (lf 101716705222821)) (lf 7449862223) (lf 70927023726687) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p20508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ec2fd4ccd85ca03d416580c0992f08ec0e3468180f61a043958c96999709ac18e8c62999308ec0e14cc7896a0072387c27105c91bd637a870e998b08ec13681a1043617ec1f785051926027261ac40f1869330e08d80f3033532ee0798cba99830ecc65e4ba5804e08dc25f8ba4997f173c1104cbd809632f213bc3a504ee0af265ec04d05c932ee65d80c283e730cc02c82f303e532ee0088066976f0f445db8510997300ac041467d80b201be365867c80db01b4004806e996f1404137821c9713010c61946bd8086320a0e6c2d70afa2e2435e41c5839a00340e2428580a20a1404d4cb5884e11ba659c15b05c932c60138ba48d830bdc063469f85ae1b4c36046998e561a6233dc67b0d3d318e2818c62995f014413d809e87b30f1c1ec4cad946e32ae55d811d152932a633b8ca78e561a02652c1bb041519e633c888899470f1c01e83da9943290c0908a9c993f174c3094c9d84fe0b9264dc049193300b40334c978cee016264ac04f0891324e1c2832099230dfc1dd82dd02d529f653e8123023e284a53eca15024229f2647c4a5182d13fe2c284ff09ca154a646c891111218944464c8b85063226280821c990f0e441504c858d021cac33b8c8381d20162640c5050b1531fe0d082208e031c943804c7d8596070a63dc20301ee019a63cc501185d1c6638c857c98ef00cc09680a3019131d604f801102311abe00981c68cf71c3433d43dd878e0f7233cc88b082e220a02ec0e900b9017e0af8c3c80bb017c000805c854b0a9433c871d0d5d31ce1e38c72977703545dd4c7380760f72638c1a1039131be1e5850307ed31b628285030b1531ae1418c4698d313fc27e858a82fb0e440be4c6788ce13fc1fb4c6588d20452631c1a70445312e01a8c4a98c30f2c2c54c5f8342086a62ec1a10385316e094808298b30c041dd4c578956305a62ac0f300d1314e1228bb898a3129420f4c4f80922dca344c6cb0d113136009809a989709140444c498e1a1a7a618c501044630c410f4c478a02153a622c50107ed310e14185010bf531060248098987f14041114c3d814630ee23481129873007c03d4c378342007261ac279013530ce00f805a9863068412f456b8ad6153a617c1a1044530b618c85da985700f4614c2430342071a613c24f056d0ede1d483b705c930965ba851298470a0c04d46b18dea1ac2610c15502ae0b9260fc1d116c91c2637a870889330c1407d449589320fb424a453f87de0fd424945378a7e14dc1fb4c1d81ba11125f1c38717c5306e183820e9833170430e852f0c01305e2b4841e982b0164345c68b0e5219d2375c6eb07d1304e1c083bc9823010403d868300b62fc638e86788e6b2fc439a4c0f8d1a1c163958704981b0c242dc4c0b85ba0b640b347378e6e1cd2604c3070b6d301e23181490205301617083c297fb2ff403d4c038d1a1b5e39586d697ff009c5ff8078980310942234bff879e2ff634486cb0db52fee171816697f31b8438e868e8d6f1c9435b46c38e6e1b0a0edc1db09c92fde0b682c497eb169c28c85f29707161c2fa46a3871615320f9c1f305ae2e0c3514bf38b92183a5f8c7370e3d1ad635a81f68d4f1c543534bef8a3a17da5f6c6d10e471c9439147278b4e17d235ac6a70e2a1c9a0b6c6b50e4105a60b482e102d91a760bd86810e561a725f5c5ab0be92fa654f8a45023a2b1a5f3c5a117ca0b6c2db47178b4a0bf42db46738ce61c5c2be4be58962139235ac7310d692f8e2ea86128d7719cc35d82d68d4b1c9435246fd8e6e1bf25f0c1e30a7a139a389c7150e250e66366839897bf17542c54bdd8b860c325edc5c90c212f6627d85fb834208722fbc5fb0afe17da5ebc0d9084a11125eac5a111dd138e2c284d289b716a42fc44d583be12dc27143c589aa160426d43c1878a0b641e04bd3860e168c2dd49c3932a270c31e89c697a30b6416f820c979f265c4e5862113992f360a98bcb8146044a5e4c03701052f1e2d684d0978b193c5e1c3810c252f06182820e826304c45de4bbf816e2ef6019808297770c040c280fa874f0ed41d382e484b7096c5dcc03501092ede38386d98e3a1b625dac3030b792ece01b808497630c1c2de48f585fe0c140cc48f38afe161c21e421183b6139a105c20b05b60842477c3070b7523b647688ef11e6112c47a4975861216f24b5c3090b7523c6478897112ea112c4b548f191e225b4226896691e3114422b896491db23ac478844d11d923ae228845711d52ebe2d085b4975b0094114807b17570a7c5d4c6810e561ab25d3c26f0a992e9603d86718d0619c436c83d0974712fc01483d0974313ec1fb4b9f8ae6107a350c6f50d410c5618a815102212e762b284f50a412e6e131808e9733102420e4b9788d20fda03dc07100f52e5601481ef0086016a2dcc59f0b71023e039808e972710245c74b91847e02125c7c26d01352e360358069060a08225c5c30107852e2639887188dbb1ca436e4b878ab214425c2c2d70d662e0e39b86ba9703011c0474b7f8aca2df6203841c81670e342e480b296f719fc5bcc7290d152dde07882e48d2f1ca434b4b758e121bd43434b738812026a5b8c3ef08352dbe2cc85e6816712243218612815302a4059801c96db0e1c2ea83208a8b1514274c1e309d12dae0ed84e296d312bc2604b6781b211125b2c4af09bd) (ReplayFast.packedGroup 6 0x219a473ca23097e2942472c389070a30fa471c8e31352239422888e69353115422989ac91c7268c471845d13512876118822b045e28726cac3f50ac6147a6c3c5951b0d1c46391871094371b0c39649bb804e2ff41e749b9846a286a4dbc039018126d605080c091db2de45c046d391da1b4c4da8453089e26e24dac9b708b226ea369c45b0da611544da4a2f807236540614607888228ba2b5c6070ad5376e11885590a25376609d84929baf011c1f04dd59b9230e26e9c3f5021e088a6e8c0df01aa01a26e7c40908353096612807e9b9b11a40a984929b97053c04c4dc9803e0104603808d186601641bb80cd051a073c0f94dc781ee0b240604dc5802e08821efc04307bd370e01380789b83028c18b81169b7f1c5c0e14bc58b92120c5e245cd803a077417245cb8b9617341fb4dbd8012004c0e54287850e36ee0ab809c8cd319ac334859f11dd36e62808cce9b6f0dec1904db58b8218026d9c5ab0b9e0c8416c838317b20b4a6d8c5370c2136be0838c929b5b13d42914dab8b92184a662c025046e01ea38cc719198936a61c686169b4f0fbc29f8491071a1842353c6a70d71360e6c18bca8e7b10ec39e4da588d204b45e54cff99fe19d25e6c127179913de29385210b9613da6d1c40d02b202626d0c3b9057d367e09e808c9b3b10342494d9b803e14445ba807a8d572de43554d9996f236326cbc46902dd300e60183d098ef00dc63b4d8b8b5e362a69ec5011a79365605082e48def008c37b4d93804233d26c8c16301312e56009821c8def1bdc5ca4d8f8962162a6bdc4671af535f623384651af9363602383fd01191bde33b84bf0dae0f4223ec4a102861004023844108fa1bdc67bc6951acd31de0518c7719ee02226c5c1bf05a5362613180909737100c5cd4d8785da16ca6c2c433079d0e1e2ea83870c21360e1c281169b031ba42f2425584aa0212370c6e10dc535fe236846b1afb130c264858a9af714141fb4d79897e1bba5c3c2e501ee326a378c0e108911bbe2768b868d3301245c7413f823a118c09f847d0dde1bc434c86bf0206000c1ef470f81321c3c04d4d778ce201fa697c1a11a5d327613d8c9c82f7113c0bd470f87121c3a216c42d088d35d666e86bc99eb1af402183f919e9337633b8ca719b906de0db801c9ae7013c02882e4996705746594d439a860fda642c041190935c607b8cbc9adf004c0e44b9798d22e5a6b6cca90d7935ae62486909ad319d45bc8d678802050c0464d65808e0ff409e811d011a2dec03c4c978342325a6b1c4f5172d358617d80fa9abf03a462b4d5d8ce201e26adc501172d356610e822103ae0e0c1444d57849a02226aac22900f512e60d384b89aa735145c04d5185fe08226a7c2690439353606085b10185352e0ac840d188135260248c23881e308a6a3c2ab032535163468ca700f5350e27c84f789ee162a66fc0f319bd344636b8d109a83069c26b4d3f87c2098426e854c9a7b0a0c1114d3b878e0fda69cc46d063e045a69bc401180d34d612085209a6700ec1ed4d3184ee1a2c02b4d1d880234725fccd211711032e1f08bf917010316065800b018934be12381c69a5b08a40f78c39195230ca695c4fb04820872694c46b0b15349e654807a8dcf1bfc37384c09a4b053c673467d8cfa1b92691c229172a34866548c389a3f2fc402c4d1d8292023268dcb7b170109ce12882729a331a34653807c9a2f09545d94d158082016a689c66d0cd633b62e4861699a30e1c2ea86168afb130437c857c96ef026402782e484ef100c6764273805e159c10082b904ee0afc1398cd101f303e45bb4d1189760f42687c0b707b134361308bd89a170e0c1904d098b5217d2683c6dd0ce934162ec8c929a070b94680c0db01be007267fcb7901192e5e2058b9699fb0f6467dc5ad09a533e601081ef00b533de06185af037e0bec1694cf5888219d436e83de99e732f40334cf1847e0202677c033010133b60208b9a99d70ee40cc4ce98dda1bfa673c12717951b162c38446873b0e7436286ce87c7154c24a84dd087e0f8a672c26d0139338e0938ccc8e7b10e42c546c78d8e1cf2475c12711d5338626384cf0b1503c60788728999b00e46664cdf805e08040334cc1874a330266ec01f00f132660798c9899b7009c1e74cd984da0af266bc041011933466608066991f08c461c4c6b81da03d41724c5780820162603c041011d2ffe1f7821c91d7028c0614731808e1cbe22083de8e57098c5c046fb82921bec001808c8e5307f410282e48e4b011c1ef471d808219fc5bc808e83e7007c0f9471b80e22ffa38cc23b19a11c562038c568e1b102c64746fb80ea301a369c45d11d5041603a8104820701d4081409180e60242049c07301250236039808c80f301c403c407d80e201f203fc07100fd1b2e2078c6a8d8f1b4c363469b8da61a6a16bc72505ad1a56365869487d31cac1f446f98e2a1bea376c7310e311ba6398872e8dcf1cc437c46c58e621b12370c70d0dd9001e38e80068d7f1c74370466f8e5219ba2bec71b0af90fa637483e88cdf1b9c1f442d78d7e0b5a003c66f000d2e061fe80731701335601883da983319745da437986f2306260ec42d183910c61e4843089730f2c25c43db878e0f6a142c40f0509334e2048c4097b3091c5ec4cd184da053c04e83ef0bf51bce38686f2999f)) (q (ReplayFast.packedGroup 6 0x3b7a376c6ed0dfe307a163c1a104860b1c0e54e4d9c9a384a2a9c2830aa500a6276855900513b9e07b8ee69ddf1db43f684550fa13bb61bf835507753bae199816c814f029c00e4029805212fc1158bb6996702844db41fb840607ec1724c7b825e045a0b1c16318f632ca774c0d505c93b9e16589b6990f08bc6434ee183423b82772c38506c13b8e00e80a119393b861218e229dbb090c6214cb39d6e05aa0b1c02f0092058c76e4c7b805e012463d8cb298fb00bc1018c7c9dbf090c7014edd98f60b920bec11f02f93b6e6828222800b1a845f880049d9b068418b8243043501d603a8ecc9cf311a473c4ed986fe0eea76bc8e502d5070602483e6836f07040db4d91809e364276ac2cd02663b4e1d783669da30b8c387c0510e1d32ae0a781149647046c0918cab00be2c8a64dc0f3193534d627d8d349d9f0fec1ef4ecd88c619ba06dc0db01aa26da765c1a11a153b26051812f00720b340644ec788da34a2685c2211a16087218ac4fb06293b161fa85249c0700e41668e029d8700e40e54ec1881a056404e4ebf87de149275ec5af05a53aee2bf858509ad2dde6108b769d730ae415d82ff0419350627d82211c2a350275bc0ef19353ad620486989c6f049c71b413f87f204fa6dccbf31b7133de1fe8cf698ef31dc7034eb38046320a0b6c2ed02d939ae3178e6a8e630ff43984725803e1c92569c23115a5371e0168dc68aa30dfc2a84e1f805e387a6ebc3fd1bad39661ba8e589c27090c7094db3868e36ca143c40f050d399e1a98e669c2b13ec70a4eb1806e0f6225cc50309713abe06c8c009d5b16846044eab8ae6148a754c8c9112218cc4654ea7875e0afa752c0d502dd3a8e20284a7173d3a861be82889b8b0bdc1e14315862e3714088414d81460c541d781271b820c5c11e83f51ce208841af821f029a004c00682c90b993a7e2d784d0820700b462a80f3024e03c466081029d3b00b407988ea8d471a8c2a44e61805e3982711c0391c453a6e2b78522811300dc0444e9987ca33526bcc22b1af10c56095831481e33a6403480f100d53a66026804b01f21ca40364e97847a0c4c135821a98ab00b462a4e95861216da749c24d00553a4608983ed01313a3e055801c9d1b01046b34c6187923182745c2311ada30e2744c6db00de1af26b4c0411ad2320a743c5a30b6906c669f867480af082c426400580ae00140d84c45878e3112742c56d16f93a0e2448612979b11a45e64e8180861cba73fc0430cfe1b743974e7d89f6087273dc573083934160878d049cf3028c08c4e778866336a73ac405083d109621284429ce715b41f28b7c9cd308a403f4bff880a2ffa6e8c04919a637446274551830a0efa2a5c55107de152a0b6ce6902da361a738c0a3022139be09380ed029a38da397c3f90e5d36e630a8be307020d8a2a3c5430a8e0fda656c26f1b71179e2e185e694fb29f46564b6583a614b45b24e6d85ea16ca5eec6c317b939ae2c785b29cd316541614e6785ee39962d582d29cc7195418185b89cc308040e34e5f8b3e16d272ec38b0c29180e2e086029cb70e2c6d54e598b8e180a66ec01f0082337402d45bb8b4a0bf42dd4e5785fa16941694d3f87fa34fa2b8c5711cab17bc2914e53879237ea728c7570039393e181864b182537461c4806900d6374407b81d705c92ea61508ba900fd39361fa8dc09c97168c4b54e49976225d40334e4786aa0f02048c0910d560a82722c02f058e080c0e14d55804a3552721c11d00f1390616681c49c7f0b9464e8313043538f65b684949b8304bc6e04e3b8d560a7a12bc137177900d601a825701092ffe253841a8aa714042a9423f87e600720a0c23f17fd01160228141011933fe67f80589c7303cc0364e378146339c2358e359a9a10f4061498d8c5a2632357c0090d5d38ce11f8e289c6300bc64b4e2f882e22e2716c4b109c138ae5f18552805700ac0424e2980660212713cbab00f93896099819a820705440c940038006040a711c2cd0385388612185fa9c3f07ec0cf81c29c3b080415f4e1b84b213ec7094e19899613142c5469f86e61a7a70bc317043d10fe1fe843e9c2b091c63f44f389da13cc2be4d3f808e2de436e8d3f011d2ffe1368085001200345ff809a810f09740434cf78e62011c67b86e499d309240424725824601fa277c4af09de33a45b2443f8dba2de40238725011a10fc6ec4e1383420c5c11043e180860f82708c23100f5383e1cb81809c1b02640cc804f00a20eda705c0e1088938262f785269c0f00dc1ee4e0580860162701c1a103953806638825e9bff008c6af4181894606020e6c4af039937f608e8dc2877f0c041df4dfb81b2111a6fcc2e105b203ea409c81b102211344094d6f801235ba340c0410d0137de40d8457102937d601c80c71be7005c0e44df19ade019a6f7c3fd0e4937b620480989bd716a42f94a7589120e3430a40bb94c229ac25f8a74815b02ec056801c9bd311143694de799c2379601e83dc9bc728945194681803e1a026f0c0d502e1377e5b6855281a7035c069801c9bbb32f400e4c15804e01ea140c041182a023a13ec27d05020b9237dc69716f2100437d45638ac636b26aec4bb1607009c6ae4ae381ba00724dcc9b914512b4e11c823715a528965128b0304662b6a512c22d04522b8a511c227144926a6430885f08a2) (q (ReplayFast.packedGroup 6 0x15cc1d782bb04c2009c69a84bb07a223b436a41718ae608947538ac6829b15cc1128a5b075e3a9c15d81d719660ebc5e8820d18d60b740c9819b029a129c0b84bc782ea2d325dbcd5d1a692e9e33b8d111a692bee2278dee95c311a46e04a69805a009c07982b900ce098401f808f0d1a329c36b8079079e046c2198cba82eb05d45d38bb714d22b84091802715f601fc34186d917462bb2570cba515c12ede05d8ac6974f29a428383cd16bb08ec100802f140e06840e18c7d0b5e13441e585850966342c10e80a304d6377257dca691e552be6016806b1ae201b257ac2b9057e0df41d383be950f0e042a74a699e5205d45348f0b140d29e60168a7900ce03dc077806105ca06941348cb7043a079c28184e094f309ac1cf82b694ef14045d34a6982ea3c841008ee094172e042968dd693bb35944ee417582ea27ea1ffc3e7083905d65348a0b004e05d403d868317e232c425d83ff007e2e4a1ffcc3303d20ffa534c175141629a4013807b0d062fc465884bb007201740f48c9694d3009c5d280bb0516296c6128cad159d282e013817500f61a0c5f88ba501761af4559426597e237fa0ffc68303e72fc475941759e5208e4112850702ea09b4667850303fe2c920baccad047208941458175160612ec1328cdd03e607a47708b2c84cb380c534417584ca08e41128a6f0082009c0ba81e900b619dc36b83d10976380c5924175834232b401380391c46325c25d83d10daa1b6c5bc806f18ae05d466b8403164d07ce5d2802703e523be0748cfe84cb08e411280bb0a0e282c13288ef157909965058239044a2e9405d8027157a296c6568acf080609947884a0b974a02ec55949e783d20712477c26d199e140c0ff471984de311a0ffc1a1079a00e476f82cd1dc212ec5e381f903fe2c0c71f811b1e2519d636e867e8aaf37041fa8e1687ff08ec1368ccf0d5e3bc21afc5fd191a189c31688b8817702ec1af8557189d0d7e1e6871907fe02ec01383cd06be10242ab8ec116e6027402881570cea0f4453b8b6311de2ddc2ba8cc28ceb1b5436e8f1f14163a045ae435f8176155c2048b73013a01441af867503fe308233acd9901750d7e05d83ff004e0d7c2ab8409013a2dcc02888ef02ae3b042768675057a08341838b510956344a477c3b3184119a6689866911de15fc30b46758aaa15d46088bb686bf08dc11283ff0176155c5b980510cea08941af8699877215d415d46758cea15d457d43ff8176102434c83cd07fe1c661f38e848ceb0aec15c83b304190ffe1ff80bb0812155c5b9809d00a230840ff8d9886bf141c1af87188aaf09b405d43ff87fe155c5a743ff87fe009c03d86870e1229e21ffc239046e089405d840915f2279c57084ed04da0ebc760809d056e2bd40a781e9150e2e241ff8674998707fc15e45e18bc2330a6ccc719184f0ebc6134c11897e2bea53ccb4f15da13b425f85108e0f08f43834a77897e2be2530c23d196d29662c385f286bf3b5409983af059a0d7c2e78e96940f080471841f383e601e24ecc1f90e0f09a415b40bb9e5202ec7698707195a32c44ec81a90516009c25d8a0716c6309450482011b32337a503c4bb140e17845924a078072068411d8027038e39840f48a591822281a52cccc30e161a2461c89fa93b33c2c1278e028e0f3cbc7698f29017629e45348707195a29da383c5e1004e13b4661855714c21c0c3838a590dba1b645e683cf14e610cc74e8e8113b13cbe794832319653b4e7698f2a9e5b066c20b806c9e5708e45924ed381763ca41d7822502660b341af8ed30b9e141c74bcedf0b4e17ca659ca6903423b8409982cd1d2e07fc0fc8c6b19660b9267fc04119fd3ca67908f2799623c9625f8aec9e4308dc576414d9b820fc40a64eff859a3bfa788c6770d1a372277fceff1c453bde2538e749b3308ec3574cc38aae3bda654cc391952315a612c1f3187129862f08121184902ee79083b90aea12ac78d80bb14c2089415f82bb00ca09840cd811b004e346c03c4a619e3612ac2ba83b9004e298403282bd04c2354a530c3b9004e066c675811b027601fc6cc867e81773c842ba83b90176089411b8e1d14c102ee79084ab0772141c01383cd1e2202ec1e886db0d12330c03f4f119e4215d47884e41849e3902788c3b91e2131960a9812b062e31920f9c403008219fc3418b7917e2023404781f300b13c8e0cd80d5032d3c6e2ba8f1a9e430f3478fc57507ce3c6a78ec24f1da93c6e25584209e331a3c35f87309e2f03e46794f1184763872132c6d71e2107ce066837704ca07ca78ac1e10b9932061f5841e98c7088c6318c8082f7112c0bd4f1381420322788c3d10976380a77cc0a11df1068e1e581a300392eae0f184e68e6b1cd430044f397563842278c4f109e53c3e282821c822b053c08a4b95844a308c141850117293c3617b82e49e1712ec65841298252316a1ffc3ff00e93a46052843c822b384c18b812b07ea0452094c0090016053c0948e909e13026400880c105ee064a783c2cb01893c160048c229bbf0a0c0d08ddf18853c0e5b68c3086cf0d9c10983609e03028400e4eff802e26da77ec4ed07f619ba77dc6610781377e1218ddf187d3be6051816a9def13b42894ef58392005c0644ef38192005c0e546e7895e1b9c26f4ef187de026a60fc2cb1be91bfe36b83d10976) (ReplayFast.packedGroup 6 0x359a13cc0230ce230e2059c4f5050a09e42b38be5013a153c059851e8197011c1fe80ca9e7316d45d7859f0a3d2e7e2048b9e9e6f050c6c449878372261a6c0c5d10c1d10662b28418999f075c14445b1807a0684667823b1e1e140c6708de70b1616c40e5460b8c160e2424b4c95992a02622cac5951b0e36043904f3589f6087a799caed161e07bc4fd4f31897e2cca797c3c707cd138e2bf84e2890b121437845898b1216142374f2d8b12160421e47118e2216ca224cc1d003a038c2244f2b8e261cea73ac1af15d935f62528e74810f04dc043420785be0b641034d43878e35f46a14bed82622b42044c1370111286e20284a702b22edc04e841f14362fb42234f2989ea102c69d4f218a9e15240f184e49883053c6204f1382d220a237dc11d0df619fc6fe4eed8d1e1afc7404ecb87ca2dfa75bc2571dc53996361837499db13ec76544298852109c08b4bf797c630fa5f6c58708ca2b4c24b4a1b892612542338ad2861f286c187498785f239924c2c2f905c926061c58cec863f0c7c631494d8b2a2fdc6c3494b87362fb46c34949929226044a58479130d25264c2894908e625324c2c47508ee2612514cb2b143a28945144c518ade3142735c1ef15d937263138eb69b07101c6e449d9847627626aec1831dd90c56125831498ef04b463b4c45880e3112671c3031ab913be0518d8286eb0dd4671442d85ea39aa06ec0dd08590f8e20583e2897b12f42774f118ba20fda73cc68d194e3552065c54f0a92098426e80ca8ad7102c2b5416182c20c7473c4f0b8b12134a60bc407182d3c062a486a3193d375636f86e5194e01bc34a8d551ba93bce11289ba9de30e5c5974eeb91e634226edc4ed1bb5346e1318d1a9dcf2ebc7438c729dc7102461185010506004c00a83f7013a341461f4d8988063622477c01f11dd35d600f8d7483030e5c074818098ff090c63f486390ca21a42848862832703cc099819295a715041c5861083eb0bac0fa4a2595a6289276ac3891bc10036009800d00d53b4e114823115dd2f3e56a8b3e939f3aa476a8bcf139e3b4a76ac6230c5618744ce49cf8c7a189c4e74ed38c46186c4cc49cf8c66273a75bc61b0c4a264a56ac23704622b52758cb3f145608ac50f4e3b9c76023a0f9c1f30d1d3a9e04c809d001207846358f0916ed02261248088863711b418d4e97872202426abc03119aa0f642d68e30806700cc6ab4e6f8b1610e42184e6187ca2ffa720c4fb1c63140c2694e03881a057c62382130139377608d8bbc9ba317bc2b14dc98aca107a6d9cd7d1a75367600f8cf4849b09347144d99803e01fa25bc1df096e13926cbc13d1b1936460d08ee29ae33ad40a64d5d8cba16da61bc65f0b6d1a9e3198eea83eb0b0c35381f48ddb12bc3764aff95fe08b41148adc95ff2bfc1198ad481df028c77388f3005e32f461b80bd01de0b940fd819f039200742d68c60986f028c4798d4d18c230da69ac4cd1d31267e69a899f132218ac4e3499f8c5219044cf4d358c7a18ec31189949a5700e416681ca81ab035406b80989a4f186c4474d1386be22f2688c09b07120262671c5c70619121e243847f07ed2136204841e9077213442082951075335e09a808699870e443a74cbf81d21fe23c3c3910f0d1aae3558c8698f700ec00e456784f2103c27a85670a99178606182fb01910c6e051831b18f5135611c85e08423084471684d5038d32ee08e8a96996f0c0407d4cb388d2057c6ce46f384da08f418b821a8dc713ec69d447b87f6110474085ff0dc61bcc23d4c7d9b660322623c15f1cf130960518c7a9843057c6724c1180421af411b8d26816f04b45e44069979200b403480b71d612f1e01883e51ba1036606c8448976f10346c84ba784da34aa5c3c11d15452e0e2c18b8295f73adc5c34a79847a08721e7c2cd00720f3a539c5ad087a162426b4a699b2e045a52dc359018d27860fc82e4879f0f441e784bb08663bca4dec5cd03c20b92476c6750e611cbe3988b448dab32fc685414d978e15cc0a644f784a6149c2f884f68757127c2ff89bc829b009c0a6807b0d061b6447642b385660ab410e43478dba2bea0a6c14d178e29e41a3872f0756080411281230ae60ff45348ac6868f29e45e3814d0e5e0d1c1198323024615cc11280271c2a13ec5ec81a1195a34d4291826904d612ec2e783d11a161b5436d8b7900de29cc4f08a5b159d29ce0518039079a39bc671472f94f200e45e3814d064608940138e1509f606842b985231a6a169c2e784bb1c32318468583d1014a11ac36a801d07ee1b7401f84050e5e29ca53cca7902992ace2b98d3494f308cc5764a5b880637221d5cd5d140d05360a68b24868f15cc5db420d880233fa0a6c14d178e15cc5db83cd023a089454f84fb1a6a0c5c29185f11a81081608e8aa082e3028c09380c0829b2c940ba83cd029a05c4100820502660832102c171040a08040168225159a15cc27d8d350a463aec2d384d71a8231840d38313197a3c04394420d844a0f340798bc70ae613ec69a85230b4e135c6a08589068e10f40624171844a08340998170841b08945668573057e0e7c1d58cbd14f22be20b8c0f3075e3cb4753414d829a046c09989e114b6337458181e9097606b47208ab2829b2f1c0a68573044a009c0b881e9041a27845d38d1491db0f4425d8d34841b)))) (q (q (ReplayFast.packedGroup 6 0x154648f86c912690b4e0c88efa83fb3c341bf816f023639c40fe81911bba29f20fec11b1e1a0dfc0b781fd1ce20b4c53e444585a202ac05c8d4503460fc41f98e5308890b4e08d81fd05f632e407d41fd82de0dec1df8f0d06fe0ea438b811b1ce202f42b5849503fa154416987730d8a2faa3b9c8a70bb7115c46342d385a60cbc43b845710f90b4e5978a950c6203fc43e41fd892a1c5c43c88b9117a0b4c24b846717d622ec19781fc85a70bec1f78dfb0b0630bc169456b823639c42b58475826211d22b5c41316ce160c2c385f50ad621e441788bb01fe0cbc54a456b8aa211dc464845711511546415847988ae20ca209c479082620dc239882c88eb3284594441388ea11dc45943bf86fa3c3219dc37d03c23c32160c2c11e19059e0c28166812f176c04b841705f602ac05c85db02de104c04b82af056a0bec2b582d30b0602f475e8c73016a2ef419d816f0aa21dcc07983bf043e3cd41c083ef07ea125c5b388f70eeb2d5c59d817514991dce17d856b017a3af463983e70bb51b26196890a812f0bec05580b90bb605bc04b841387720e9c07d8061058309a40d2823f0445025e17d856b017a3af46398e671cae02d45de833b0ee60b042098097074a37e433ecb431ae2295204bc33b016a15ac72b8e670ee60b0420980970116154417d82d30b0602f475e8c73177a0efc0c8844711ee1254527814d16790b0617d856b05a615fc1c086110c260efc20582c088271b24317861b1281025e3b982fb0ad602f475e8c731cce395c05a8bbd0676025c78683a5082637e204bc55105be025c1df81910eea19f44988631127d19f6317867c8eeb29b40a68a108ee715ac72b80b50676206a2b5c33b016a1dd438b87730ad6206a3b9c0b5067602f4408456b88ae15ac19d80b5102915ae17d80bd067602d416887730bb6064419c856b00ca351420b81b5033e2bd23bac2fb017a0cec05a82d10ee6176c1dc80fb00c224b23b9c7711ca61dcc226844b0ef230dc3ba492d83423512326c575083d104e75a8a0f1ae229aa19dc33b0c9a046c496864d0bb629f41d280b9015603cc7978413126f0bec7868dd91e2a0ae2209c64d02de0bec1578413125f317c75e4413855e29f40c285db017a104c639809d0e1e0534522492d81720202326c11b177a2914326816f074a061449680f3044a0bec073892f0242276c786801f012e32a452b492f85ca27bc04b801f1952299a496c11b1ce1193608d833b177a29f219dc11b02de0bec0558bbd06761934786491b82422a7a2edc2fb0bb605bc48d82b5055e317c16945db964a246c2d580b9056a02d404080ab02de0bec2ed833b1e1a24b4326ce71022e06143268166925b246c2d5816f016a02e415a82af0102176c53e819116e2087a48ec909123a0cb449548e791ce28fa48dc421016a02e46788191016a02ac0b782fb01f63ad40b38e7114fa203a483c72915f111e645e88ab08f220ba47cc23b18bd1c3e54c8b21024228fa364c93f1286188c4a2467d928618ec49a464d87da1c3a2edc92712360cb4483416786fe059a2b5c0610671111621885db0b150dee1c08f0c82cf079c0b3433b86fe0e947388a7c8673064407d42c18322107a0fec61b165d079e534811082df0dec16082fb05a63c342bf81a51b6e02d405c8e671d7a05bc1dd83bd030a316c5e583f107ea35140f0821d04be15bc28f416f86f60bec16082d31e1a15fc0d282691b6e16040b78bcd077e03ec0fe8cbd1a8a079c1f9856b09c105be78681a504d202d40b78191030a2f2c1f683f5043a0ad420f416f816a0bec07d8cbd1d6a35140b783f117950b0617d837b05820eec0d0823b06720b941348f0e86730bec1bd81a105a202d419c8c611a8a32f45dd43398c9a0bec1bd82c10776068411d82691e1e0ce46db42c18322061419d837b1e1a111416081850316068419c8db7189619f478781e11a8a23f4521467d9896084c6f78a0d1486284c0a4844110590ce61688bcb07e21764235892d1a8a162c0df81e509710b060c8818501e6062c0d080e700ee19f419c864d06760b040908ca117960fc449688f91a890cee5e689370d8a36da160c0f30cfa0ce4185838f01ce0b04497833b13f21b24021801f1a3d24de5e68e3c925f06140c5864d034208944968bcb1b6e3c3c0f087411a8924b61f883f51a8a07842fd464d86f63c3219cc67d0322061416880f303160dec0d08471088a193478688f702420b44073892d03c237b447c8949067222ec41a8477119523e616881bf11f124b66a288fd88821d5247cc22500a2079447c85d91796276c3408a5691f336dc5e584b91a5119361bd8be316da17543268c891e1a318410982171d1e3512222c18b030a111247bc8f711f224b423c893691f311dc23a892e91ef23e447b847311f919f607989ef0322061479f8b2901ce007c021867d1d013cfe2028bcd1b6e2db42ec84969bdb173c5ec85f884e301446f6409780a209c404b4f3d815602e405e8d451ca21d4c7298f3b88961d52747c01103ca044c1f684690a9a33426f7c051012d1116222858708562f2c6db4c8986f60bdc6688f0d034a09f464441b7836e3af26ecc2fb05ca07640ea8d4581723a3a2a1c4531bdd14fe1fa849b0a7e150c1c584a50c2119c625285768cdf01cc5bc866f011a11846ec420d828608322b3c0271a8a) (q (ReplayFast.packedGroup 6 0xbd435a4063817a018a05ac2051591018e031889500c616ec44c809706a60d3c031885b01fe025c05a814701b20e8c5aa414780c6025c1a9889b0c3603641c0889c81ff143c44d40d9812e02061a7833d0101018e04b834f067a0bec03185a50b6e0e8c040c0b91e1a02ac1464063812e0d3c17d80d900c60ce4103406381b2051c05a8097069e0d4c0318b11040e105c4314063828e03640318061010202d404b834f06a20cf41d7839f1d6a02ac16681e71d6a053474c81d515ca2cd4798890c8103025c1a7835101020cf41608a2c81b3051c06c80b5012e0d3c1a8835302c20b4c032806300c203fc0408167149628b452383af0a1e285416684a3144206b44bb4167816a025c19e816705830e7c05582c082cf059c58842d3816a025c1a7835105f603ec05c82cd075e020456b8b11046e28b207fc147016a025c1a7835100ca018c04080ff162228b40b3c23718522b5a07fc09706a202d406c816100ca0ebc1cf80ab059a0cf475a816703ce0d4c07f88b508ae228a0eac14d0249058605a8097069e0d4419e82fb03220ce4256806500c600ac74c841701560b340b0839f1d6a0b4c0f38be90eee24da0b0c3c302c20752169ceb515da239c0a68237167d0a3616981a503c2086a0a3c0b5012e0d3c1a88147032202e416680810622081a0a3c28b01b2025c1a78351067a0d4c17d80fb078602e4055806506d20dfc1c0837d010204440a38be9051a202a188ced30621036604b82fb076203ec032806101b10c46523822b14410c3e612831b1a510b4e0d2823f847e0882103c86110ce115c42e40d9812e0d3c1a882fb076202e404082cd01560e8c19e820707da0fc42e68aed0136079c06c4207812e0d3c1668aed06a202e4040833d184a03620a3c85510d2215c433882310d620e42c7861b028d06d61be85cc81ff231c42788bf01fe143c0d68a8882df0df410f40b585f6025c1a9833d06a20d3c05a816f036a3b142938087059a30942b9820903ab2bb406ccbe901b106d61d080f882df02d404b8d6107423c3205ac09706a60d3c05a8527067a0abc79a412599762afa07fc81b10fa03fc41940d9900e205c0d68808816b025c1a9834f0a4e0bec16f80b501b215bc1e140d985be049475f8527030a0ec429283f509f236c424b80d9168904961f98524816b064433083c2812f025c17d80b505be0eec0c8812503aa076479e412585f6025c05a816f036a049416f83bb030a062c1de8645032203641038495088e10ac2028496840f39c423a40d988e2036420941fd8eba1d241498744833f115c3af4125836a0bec04b80b505be0eec0c58185077a05bc05e81251cae393c32e8e7103fa081c169819f03c21112169c2d3065e2a5407f882510420a4c41842d3907e21ec149886c840f025c05a819f017a05bc580832f088a0cec0f2854b110221ec436852f162507f617d8097016a0b7c1dd816f030a062c0da887f040e0bec04b80b505be049472b819f077a19740fe8850840f0b4c07f883483fb02ac05c876111860074149833b10e504960fe812502de21f417d8097016a0b7c1dd819102de115c43c412583fa0bec04b80b505be0eec0c881b5077a18640c2830f0b320cbc10387330d3605cc09280ff08f220ba187c2fb012e02d416f83bb032222ec2ed81fc85a739c454741fd817a229c0da82fb012e02d416f83bb031606140b780bd03fa253c4c580ff065e39c454a41fd836a0bec04b80b505be0ef430c83bb030a05bc05e858f03fa18642c78e6d0e421ba443b8207865e179a0fec94712a60dcc07f832f0b860c3c2f341b58b76025c05a82fb05be0eec0c58191017a081c40a40b585f606d42d580b50caa16da05ac097036a0c4416980b503fa02f440a845710210c460c8865907810b4e0fe80b5126607f405a80bd040f0c4440841b585a605bc1bd83bf1e1a15ac19682070156025c1d481b501e6097c1e0856f0cc50ea605a80bd03fa3c3417d80fb0752180a0dac2d1036a02f41db822318c60fd421843b786fe37ec06c842b092e0fbc61742d385f60cb405a81fd06f605bc05e85a51cae06d42db83b701f61114030880e840f0cb405a81fd1e1a0dfc1df837b012e05bc0c882d30782186432f880b05f602f41b48d8b0aa2158449088fb127a24a449c86c3028e23fc0dc820700ca24922b0c5611031051e2e181468ac30bec05e83691b1615442b0881e8b3b015407d45618a1214bc1bc873b0e26157a2a8c923128a2464495893b127e250c2e3859d0a5e180439c87231cda240407d8065124d0cb62b580b503fa0efc1bd809702de1b1425d872d065a1de42a8819105a60f0429386190ac2244c49f850b0d9115862b0850f0d93317c6f14561922a243c29783790a123cac2b04551817a24742a8881d106e115c3648910906f143c79a8b10903b115c36489428ef305bc1df81fd0ad602d404b837b0e5a1de4117822d1e6a291a3bcc1fd016a2022396c0bd0d921de44898909122a241448885c30c3639943968b6e8ef33cd462f8a288ee7207440f861b10350a3614688068d8b02d40fe83bf02de1b12364cc5f1cad1b1617d892f102d0cb648b8919065a240a361c5930b32250a2b5c1fd012e02f42b583c10322062c301c8110e2e37da188c4571035051e0e782f51cda1c7c36187370d760c440a386028ad702d465c83b71ac1) (ReplayFast.packedGroup 6 0x3444059875d17b613a441742a98552215c0ba88368553059c42985eb078e0b145208a1913aa008c15484bb1d120f42154c853058a2c740b389d5078e290437b8a270226006c00781cb055208bc59782cf06910aa6089801b10a617ac50c8d2b05510d2618c8c60858b2c7411881130e8d0aae40382a9963a044c2f582ab165d059e154816685570f043c342a990a60f1c154867d16390aa608985eb0ea21d1c20b875d05360a3c14c874f0e921d1417f82aa82cf059c41a817b87921d7c22e84510e7e37ec3aa41678036003c00a80191ca1044e42b82a90226059c21983f1001e0064612812f068a03220b3cef3106d044e5558225106e305434186d91cee218c08e8225106e0aa4191811302ce1dc41ae835906aa0d243e687950f521e8c2cb82e9058a0dac3614113906e009c1128c150d062fc400780190552158c0738e0510c60474500800f00320aa42b1811310c6089441b8c150d0a31241e48dfb19a604ec0bd87548227044c41b82a90496090c53d8ba514c5044e4318225106e305433f8b79004e0aa46b28d8d0276044c1258243155a2e94545411387e2044a431c5eb15a120be42a8b62855320bc42983c70cfa3cbc154855507d610722b3c0470acd0a0600f828090af214c52a482f965e214c2f58b1d0782218c15485eb07822c745978225198617ac1e38ac3182a1a0c5f8867f16f215541f5841d19021d3c14e8295171226ec3a28b8113c62ec452e8cd300ca1d7c242882e8553215c58e82a9078e2d0c429814d14a9218e6618a1890af2cbc2f5828b07821d3c1c88ad085530aa43ae48558eb614ac3b142a9802a0fac154485390a617ac42a800f01060214723874e90ab214c42b8855165d215e0078ce890ab2c741c88bec90a7003c5c8483f801e02141aa8082904b1d3c3b083330e9517ae2f584a70792110c47e8b4a8bd720941e383eb0bd520de1e38b38904b04c44124835801e0054724482594aa0f1c5a188250266209441a818d094e003c00a806717620f24221873f0ebe11543aa483587d6009c412811b001e0f2400a80f300ce2ec441a80991b463ad40aa880700fe1a0c36c8cdb086637a241ac0270036003c00a8019029a201c03f86830db2336c0cfc19f1ca120be226845b0ed120961e3800f079200640798e349047103463346e185ba301222fc6e108bd207e095881e8227006408983490231207e0a78314875313d420383a8903b0944755481b818a3a4406048178ade205a40cc4f5080e159469f48178956213240ac4e11023101c405c1e317ca1522403cb2f045a2c723bcc2df09ca1a8a3bbc3cb198d13ce2dd8bd3018d00062ac823102de098c00084f28bd30c142f4473b871e155414e883a8e5b06841218e44814f1684268404b8096029a1a0c3411b5d1aee1ea85ad06ff109c21e436f86fe0df404e40cd819a0dbc35d42ab86fa0aac1e142c185860b045b447218c6e0a741cd46d593661b544d8471d86b6261a158c2ff05620ef2389c18b18b11bae17f82b107751b5622b845d08a226844748eaf13551b262d08ce28d8b3c446d8409f9ae6027a34fc0cd0d3d1b0e5ee86b28d6b0bdc1a783bc8d3703b4031466398163b620f1c54903c6153a290c4cd0a41191625b84e507960072301cb351e622b922fdc68b1a2917b601883d88bd70f9c20d45e983ae0bd22f3c0271c21176e4df89c10c66263a2dbce2d134916962738be103ca2dca2b5c9c7139218cc4ca456394b6030a2b0c5ef0496158a293c2f705fe072212ec3f304ba149c291455184b234aa2a5c5a9087914be2f485ed18c1149e2f585f118c114560d2827b1cf9134e16f82d9041d12362468e0a85530aa404d447b84621bbc381870b16f21a245cd80011c2111e61158b0088eb1b542914033825a00ca1dbc1d7076e083a218c23108622b32222cee1014207ea18cc505063231fa218c4310452111457684cd158111161128431045a0a2c2228abd1c2a13ec2fd83830996068418c80391dc2075c1e98e1918c207ec72280a5065a034c071804b01c911161148aec886310c41148ab0861f0c5c11081a7061d10c61128229045a3b7c27d8aaf0a4a068476184fb0a4238542e7856f17d5104e0ee828887a7385418c81a117b23b7c71182cd097638640eb8b03014a2f0408d89b6877f34440b543b785b20a221d4c5650a9d0e8e73f839f846e30e21bdcba704da004c5b940b3880e15cc0598b9e86e700e46c8436986de2e1417643538702327a19dc2cd00723bd2196c3891a050bd61c48ee885db166c19982c281c7038c57142d381a6018a160c6f90d710abe6c08bf30a4508fe06180c7059a04e2103c49f08f5081627684030dd5079e321851e83ab1c7461c41b598722dd4377416f87fa098c71d40ff85da2532040c48b193d018e03182fb010203ea055c8b91176186c45e4097823a2a92040c09707420202031c0f3012e0b3404b80ff0746018c2d782fb017232f405540b9878e0f2c26b40ab80c60bec05580b9012e16bc1a7833d036a05ba0b3c02717fa0f4a07fc097059a018c2d78097069e0cf417d816701fe05ba0d6c5151c6105be720821e82cf025c19e82fb00c602ac1a9834f0b5e02e40b3816f00c206b425a84d31c82148a0d6c34f067a08fa0b7c39f120d059e1e18e4102dd05861f283c4828f186c42940ff86fa0abc1e140d9885a))) (q (ReplayFast.packedGroup 6 0x32043b080a7094a0fcc28f832106831d64284875c86430f2422188fd16ad06e6101841907d6107403280db079232043b080a7094a110c05c81d709560fcc1e3801b002a00641a0836d0cca0e2c0dc82210baa0c840fd80e51b5e03bc51741b9835206e40dd824706f21ebc3f686a70f350de6216850916990db6007801909e50d061e484430036003c12183410cca0ffc2dd81ca86830fcc63f83131c26090c00a801919a20b94621816901c9036e20c8c810ec2029c25280b903ae0fac1b684ab04aa0fcc00a82ff06fa193c1dd85491d4202641048c7f1c260c641a0833d01b605aa1b6c3cb09c906f639a8d86817310641f583f306da153c26887610ec61d243ae875b0c3a0de439c87010e462d943ac83ff0ebe361c3a581bd0b5e02e21b6c761014e0db4327864b090513461e58b6a86db1d8405384190e9e13441b6864919010db63a4875d052a0db41f983cb07d61d7c27481db0a9913a6178858f014e1864668874d06520e6c36887230b65134620c80a7094a320220cc7610792029c20c8417094a110c053865b09a21d943af80a70cc218643d387b9089a1edc05e8793066603fa268c7c108aa1ee2246c2dd05c6083a20cc0a708321344246851a89a313a45e9853b0ed213443b3453b8a76134422987c88a771f3c22c87c689d314ec27487cf08ba1f4a29dc76b0ede11443b4451b87e20f241f5844301c3111c070849688330fac20c841a8a1f166c2c7879c8a1701541f344e988aa114c3ec44d1889e112c3b544c18706385225ec5af09ad123632384838036003c00a801909050c362e1836b06520c32241c17b1ca110b63f287ad0fc61a9c3cc40cd814e03343fb441980ca3cba1ffc3f307960f1c16285a10376148c26842d585aa1e343c4878a85ab143c286850b0fc90a9e2558c8084ab0b5420c83c707d60ffc75a82d504020f2c0ed876108321d741f983c7001e09541538747010a148c2868b3f029a294212ac75b0eba0fcc1e3800f07d61d242a6852d168205345298255078a2d7c284875888330fcc00d82b285ab0a2c3a28761014e120c3af80d90aea1d7206cc3c707d61554216871f0e6e0b5406c805507fd0b56053861907960b540e781d108321d243ad876309d214a46da4483814e16ec3a58745078e006c007801507d615d420e83e700ce25ac2d08759039239d220cc3cb039e07443a485450eb50b161e583c705890e661fa8da686d305cc591435984a615c21a4c4090c990ce6180833885d3009c1e842c18812372a155c40708310aa61f285ec83a710ac24640a78bba029a0b1cc9b02c5073607a8f0882ef13b425e41138ec2029e05980a70226006c007801500321d7c3188e5082271d4420b8113016618bc3ae4113814e044c3f641678fe21e143f587e70f3e142417581af0581029e5da8167014e1f6c3d341678166029c3d840d1814e1d3a067c1d30e91033606680b30bfa033c3e68771082e0d62067c6230c3a1fca066cbb50bfa029c05987b30f6a187440387ae814f02cc05386210ec1029e059838f014e0aac05380b30ac60e3c20b8166814f029c3ed87c2814f02cc31c85eb019a029c36c87d715a615fc60480d0814f03342f585a3014e05dc20b853d0f8a120c569857f0b7e175474a8c090efa1edc3dd87650f721e843de82ef03a21664067842306d607320bbc0a7016618dc1e582a90f961f8424185450b321f443f48bb1084612bc3c187170f3606bc17486b30d7219cc37c85df0981029e05986370b423a5405382a90f961db424187dc819b17ac05980cd02ee168c5d883490552105c3e24349816618dc1f983eb090629d43f785bf0fb60d245f380a70a990d2629487bf0efa1edc3dd87b90a76166421186ed0f7905de059863902ed03362f580b30c7203340bbc7d71762034606887d5014f029c1a440d189761dfc00d800f0e2e072473a8796819b20bc2f580b30c6e0f2c1e482a90f1e1dec241836d0fa203441b487e11d5a16843c18e9517be0bbc0e782910eda1e940bb8329019a0e621b4c0b30c6e2ec43c1871705de073c3cd81af06d1029e28d80a68b470f1c1e485a28fdf0e3474147db906a3cba3dac6d90f6a1ecc30f87aa8faf1f5c3f786410fb51f5e31b86390fad029e1e583c7014d20be20b87508f63059c3d886310f56201e20b87a68bd717ac05944838792120a26cc5af09b1168e2d1843c8feb0f2c1e385a109b11f7622787d08f9b1fb43f8861b0fdd1ea61f983eb0f470df454347898a121e223cac2b504391e1e5e78eb08a1f1f8428787ee859f0f2c1e3801b001e0f1426882cf03851dc63b887870fba186c3ed47878c4a18c43fb47718fe61fd430f87d88a7b0f2c29e84e88db31b643fb862d0fb51b6631c86210fb9158e2b187f30c7e1f6a361c7171d0e25d4063467d8a961f2a1a4cead069117ae319875e8ac718cc31c87d88907120c22142ed8b923182174c2e905d90f4e57f8a351456089c50f43598f821f0c30d87c486930f2c1e3801b001e36fc162c5a109ad0aae3d387c10c661f0a0b3c1670fde1fb431987ae85530aa431586370fed0aa63f886210fdd059e0b387b30c5e1ec20b3c63d0c6e1fca089c0b30ebe18bc3b040b3878e2d0c4298a550bd6059c0598b1d0552044c5688a0916c20aac69183d315d902ce154811307e60f2c00a83eb16c205342b9852316e6) (q (ReplayFast.packedGroup 6 0x29a022c249048608f41128e6b14622bb40f581f100e214a40668a65187219fc5bc8b811b1a0ff41bb82670d520b5c0a58145008a2c545488c65156d0336124823d048639ac518824b163201c457680cf019903662478c9e819f0894124823d048639ac518801f00f619fc36e82831d823a0405940cd98222ada038c23d048639ac1258249146208947358b1b07f6010c58c84ed15da007c0388c11156e01ec33f86dd1dfa3a042308b15080a129c337849302b22992059ce6b1629021611183450439020e1178adc80d708d423c4065969a018e5878559169d006e2ac8b2c803308c400ac263004e354a007c751001e105c00d400f802a02cc00780630e9e1d7400c863d0ebe167c1764019802a02cc007874f0eba18ac3b140158036018c1e583c90c32195c3218085002a137408982f100ca16ac066875d0ec621541b88019073614bc2c585bf0b9e18043a68739064e1c8c3a3806b0105006636687370da21c8c042837102260bc400a80630036195c30c85b30af2164c300852b00310336032808500c6006c32b800f01b1019600d80630c861d8c089801509ba021400d80630c86195c30c8371019e033403285c70eba1d2c42a81bc819f044c30c81170e96033c39c87231b0d033e042837102260bc400a84dd0036018c32186570c321d7442a874d0c02361c4a5857b0e3e0cc437e874709be084c0674117810a0dc408986190e960bc4192894a8227006c03186530ebd03661bc871d0199005600d80630c86195c00a875a8107020c3ac401b80363202032c74d0eba084c14a87488037006c05980630ca2120a00dc00f00ca1d3c00d875680cb018c2cf806481a30d745f7406580ca1d5a066c74705361d72042c00f0e9d01ae2c885b280cb003c3a780630c5a0bb43b1401b8c7e1d7a007c063078e0f242a5800e80330f1c1e4867c801f003c3a9401587960ffc270400f8036003c00a801900ca01ac72880630b920f2c1e4858b0b3e05ea035c06300ca2f143aa85c907960f242c5859f089a1d7a032c0650166018c3b180850eba188c035408580ca02144178756810b02cc031862500d7398c3af406580c6006c00780150032196432a819e80c71d840898065001e0054042806700aa018c72980cd00d6196c32e82c50b7625ac2c680d91e761dfc3ea87970f5607440d780d081b301940078015010a019c0358e4b0ea5034619981f480d701ac3af40cd80c6044c3ad83cb0ad21382035c06b00ca021400d8019001e005472880671ca611443aa406b80ca003c00a808500d6105c03140a7961212fc58c40859e5e1d42041c1bf0371018e03180d1010602142dd8664810b018c0688c81014e0194324808480c70fcc0418063069e148c19e801907e20d4408b883f014e0954066876105ce1d0455c8a33023a2a4a066c3b10225018e04182f704aa018c1538c130199018e04182f704aa0eec170806302cd029e03287450ec2029c30c808300ca0de417b825507e6003c00a875d03fa0a641be8747069e362c28f83410eb2084c59585970e9a0cbc2e187411aba1c4c3a180670e7e0bcc4fe85e303da1a7c39940b983222e2a042c7450ec21d7406c875e81070194041801b001e07240b08aec81071d8405380b9010601941bc800f002a0b0c0338301054e095404283bb06fa07f2042c355059d020e007808300ca02e430c8379010a0fcc1e583c707d63204327880b102a1d843ae875f0e961d8c16a885502da17045a08a53174a165205cc4bb00ca09541e3800f01720b3c112825d01060c846588b0886430954518425d80ca02e416782550976046c19b825d1462089412a83c706410cde05c8065059e046c11284bb04aa0f1c1e2803514620c8658480271aed0b3e1f98523059d02e612a8b0102ce02e416ac7610e960cdc3a040b984aa2c04412871305be1ea458d8be50e260e0405c416780ca003c00a83eb00ce059a042c065010a0b0c162c5a1001e005419042c387d6059e797841c810b0214032801b001e07241f9851f04aa05841618ada82c30194162408580ca006c00781c907e6147c0b3832304aa0de41818e4f019a197c0428e01010635740b082c58e8a1d2c0d7875882c30fcc28f816105870d043b0416187e20fac24b80150036003c00c8af70ec6394423b8742810b019400d800f03920fcc28f8255010a0b540b041678ec20fcc1b583eb083a0b1428f8c81093a019412a83cb0792029c324865f06f22c04161839d0b161634797805507fe13840b3836d0f02142458c436d88320db43c844198b82029c30c82ef06e21c8436686cf0e6e1ba46da85e50a5614243ef43ff87e6003c00a83eb0032078c3228548873b0fcc1f88c2c8587029c30c87830f361fc43d782eb0b3617041b8839b0da21b3c35b86e9058617940d785070fea1f821bcc7450eba0a743a7436d86da166c17580a70fbe1f540e886490cbe07dc0b387ad0d4a0dc4368872086db06bc2848ada86d7019400d800f0392168400a83eb083a3cbc190c96b00cd0c361b5839d06190b9e3ae850d0e8d06e61e583c709b105863a380db965628945118de2817321543ae406588320f1c1f5841d07ce036c1e4841919021d8405384a5088602e40eb83eb083a186412a83c700ca06e410482d905ce0c1c17c86650a1e0c840b08ebb0a0e185c2948eef0ebe1c442af43218832) (ReplayFast.packedGroup 6 0x343a2b8c4690379015e1458e6b00ad14d664389ee8a6712ec13c44f19bfa04f42bd44af829e05846928127063a0fb475341cd813200240e643ff834215c47704299848e38545ec8d2f07fe14541c18984851f0a3c14c85fb180d0fa627883e90a6a14cc2e284af0af90ade78788f91b6e0ada2d1cb0106a2048c55c41f780722f641ff82cb03ed166e13a8dba8b33325c74f8c5c88bf3a04220845e8b2f053c67243b78b4e31ca0e3c03d17b2133412381a1076e071a2c8c5d70b210876051803b1a721cf42f041a7834e0872290cec719cd0ab612084fb007a13345ec8521055a325a2cacc6b1c19164e0f48efe8b2317640de458f9af2303c6c442e78ab20b9a26fc13309bd0cd619a807c8b1b00bc0fd80668b0308b41188b2a89bf03cc26f407b8462346c03d457b96f636222bccd4d06fe030a2b8c4fb049635622b5c9750e2e2ec45d78df089bf0b3426f456388ca111a095c12b032d0cd61318559045a1a3434987050d62376c19a82a0859f0ff4167455f804a39a2287c50f1a5d153e11480148a9b008c6b4454b85063c0c365452f8a5e1caa0cac1270329151e3788c948a8b39ac4e9453b983a14ec0644543842a06f229fc5831e1514f607486808a772f5c06045379cfe323a297c6950409148e079831a8a37360430785d3037911de2e7872687e30fc423b416d82da06f21f8cbf308250a4e4cf83f1052618fc31689cc85270fc44cf899b0c4a265a148c83b05221cec149429191160a44438451189f6091c291450f97b213062608cce8a1b04cc0798efe88f3143423c88c10c4a2312286c8bd1172188c45b450987da3c021a9c3f506a501ae145806a82f7091c0bd431f8b0e0c7a1c4cbaf097d058e1c48162847f00e411f420580e60812274c3ef0a7d0a4e149886e89c316042c285f489bf002c4db44d98bb210bc2c544d785ee0712268c6d509a237244c64445888a226a268c9b1135e186c4d6447788ee134431b863d118d1346446862f111d12fe38b8bb1038911d631a8474892732341af8d130c7e2322243cbaf022d120e46088c50c36230a23cc63b0c522322178c88b05e2230a209c41308f218f431588c888f3230431388c488ef230c4608633111511d631d8641133911262ed8449138a18f44c944498c6e18d43178990822f3aa408b8d271119051e4288147109d0e361c680cc888b226430d889c888715ac6e489c50c422642216c35f1d51106676381388827222c446862311210ffe0d0824703950fee522891b16490fde1c683890a9d0fce0f5872687e3267c4e189bf0c4e263a047c04108023454345808e87d739ac55b43e3871a36aa1e5cad9045a2ca21e4c73d18e50efe1df80988617098418543c787762b5c1168ade877708cc1148b00873b00e4166813301da26d21c0cebb06d6184c405415183d62faa077c02f01e63a740938e3702a203ba023c04707010d4e1f683530a9d0e6e12c831b002e34aa1cac1eb0e790e0678c8d1c86f300946b243778a8605e21b9cebb0b1211bc2c184d686e30294051846e82db07ac0b685f486db35fc0de4111802204421b5c2df17ca1a8a13ecde70e7a338425c41a3814600f412782cd04fa068c2638dbc86a308e41188b0084cf065c2f4819a813f099c04f43458402309a18dc2cd026626da189ce1b163d09f618d873d1d91090e08d8dc281cb028c00e40d3859a00e40d08501048631fc3968e211c3e0c4c13e8295197a111406980e301c90cee099833a867b140419e434188aa226219ec40f1bbd002e0058df2866f033c322433389f6092c70b4329950a155c59442ef85de29fa186c32906190cc66838ece859f011c5bc86dd011e0b3c6c64083809a0a22035c06b01050c2e1858f34865f29bc75a89fa82f706840bd432d8456089c59542ed85da2a4a193cf07145d0c963988b4686430f041798882861f08047708b5c85e70b5c58e839516010bc631088c485df11846e0411981ba0462176c0a318762c5a175ccf716190b9e39582630d550b5616a8b4885af0e4477842d5827604f46d28aa285a7102c0ef42cf827609841f1404b83d611ba007c00f00950b1600788228587003c36242a7801e340214ac00f0659099e00789bc84bb003c16940e3801e038a069c00f01a509560078d44836f003c0db4235801e112210fc00f1ac507f6007848683ef003c1b941f5801e151a056c00f015907c60078d5a83d7003c2e541e5801e17320efc00f1af507460078b96839f003c5d041c9801e14da0dec00f07ed02a600780a8803b003c00e41b9862609fc10f41b38be20c3a0d7c38917f60a220cfc2210712104a0cecc3500262984771417b89f611d20b6c58308dd059e00780a318f505860938e70829733f466a41458862305208bc6210c4e231a089c00f070e356c5f140cf801e077c0f2801c819b003c64f8f110c25029e476807e810b047468c8d9680e32ad408e8a8e808b011411e89ed00e22c6c125823d163213b41248a3104862bb4012822500f61a1c33f870916f21b745d28b091d322f1c25d8a6514161442038c249047a28c41218aed008a27b41258b191a922994038867f198901c65bc8529049208f4518824315da009402289ed044a01ec5c08d8d0d0e09840e783770d42099c35486a503ee0bbc1758501049608f411280710446021419f887480e306740d984bb1d32))))) (q (q (q (ReplayFast.packedGroup 6 0x34201828104c22d3427d82410ae6054c75c4105811a02a403980e90bbe2bb2006c05500e60034046808b020901ce0e789fb011a00040458aed020a3a6415485ad169a3904120807306fa2d142128b25088208cc42f41cf93f602340548aed004a022c082850700623a641f2814b008e359454f41c79aca2a620e1cea50af102a60008ac68127200c3fd84171001023e34b8003012502367198a44810710140e7400d8072080415483e500da003405e8cc880f72be476384ee80e710146d94047896a003c6658906800f00e427d82471c2a2f640d0850f0706130426284cb05720a2477081c305c60b6c0f08255036e039405280b109b205ec1858de880030004283808d02e6022c29485c700ee001c0d4807b008e020c0398b0d0072009c0458bd90a1e098425d8c031a6d020e0238083011a27a42e589f8808f020c04581730b8e01ec0138077000e011c000808d0a5209442b98f1f13f60e24157808f075e15cc70a8ab308ee144203dc1730b8e020c03d808b000201dc0038d0d01523bb469b40a9811605cc03b804713e5020e0b9808b0b8e01dc00380010a5202a427d82471c2a2f640d08d590706020c64c40a984a215cc70e8cc119bd01ee0b9808b0b8e01dc0ec4001826200040b9808b000e06a403d80a90b8e02340e385cb0116053458841c781162814039814d162d02a60e3807b0152172c58840a9811a2d5a03dc07b000205cc2e38019161d01ee00081730176171a000c13102e6022c0238b3f02e6022c02380010b8e02a44f8807b160902a60ef808b02e6171c00380470002023429483e71e3607e41278389007204cc16682111b7214ec05489f283f300041f38f1b02e6171c39886df163e1c14653823909aa30e44fb41df811605cc0ecc047011a2cea000c13102e6022c0238b3f02e6022c02380070b8e071c0ec8b0908f6000425d81e909bd07660b9808b008e171c04681d902e6022c003804701de077c2318a9883bf14bc58441d986a22c1c59482631a360cd45c041c78116001c100850d02e6022c003804716b90236098808c80e7009c131840300e609dc0ea828f0d1a1a4c36b86f507a20fa466d419989f6077c2b8819880f7007c03d40e381ce164a046c08d02e6022c02380e2811b022c0b981310119015e02a8056837700bc2b541a587760f2a0ccc24719d9059e1fa850882a706946a740f185b63b42046ca45008e10540468b330a520a2c00c8bcd080a2d340d080f0811b011c20a8529011a2c3a078cbd9048e077c2608e2319d9038e1f38bfe811b08047518405094e00bc11d81a104ba281c2cc85750b0a12cc04680f11a15011e20a8529148a011c07183ef161e03e44fd82770d1a1a3c65386bf191e3a045ab40f987ca3a6462a80f3002201b429181bb0b02216a076c3511871038e2948e61038e3984587872b0d1a329c4fd8c8f1699011e52280470829037e0f585f281bb160c2bf843b1bcd02b67438baf1bc902a620180e2808f054c01e85290476068406f82b901ba08d40238211015202b41ec8411082e146c4fd801f011e0ebc0c78191102623ac1fd408f857e0aec20981e904c2023c5a540ad847600f415c84030a520f5421c80ad0c2a27ec071c8971132224c44e84550a620a02056c26b0b6102a60d0803d046a08ec06f82b9015a1b4c07a80ed01520e9434d89e118b902a607681a113b2014c0b380a9032e378476a838511f102b61ea8b7111c6353c07680530159037606f84cf034208ec156803d094e101477b8bcd03be15d42f98f1d1a160e6406e80e3003a014c0ec8269056d037e0d0823b007a325c6f281cb03f210e405880bd017e007402980df1a8e16c2023c4ab077215d4023869881e30d1439683af049e08040d08707052a0804134826b1e2e03e407883b30332105c70e43ef9a6a071a0a9c3e5040238e2046c15308d202321bec3e50ae60df421083ef06b212b220ac007158d0e8e338841a800f001c0d5c1ab14890c2e20a81bc8357178c5764007961e29140038104823312ac6754105829a2cca081c14d1669001e0038a448203132421d8c72808f19ac4c0866c800f14a40808007020615cc5598241098613240828ee7055e2d145a8804708f2104c54f81890a41041625583b90b863682081caed13f62d141d18b4c800f2f347518aed13f62d340038a9e820303cc73083e51d320aa478d8baf084a238c24e81011cf62d145a885ff08820aa421283e50a5216dc4d585cd0a5a39744c4410187ca3c6c74c8baf01e63984154842511c610e421d85290bb6355c27183a50c1e17cc081846f037a10544e78b50811b373408c8496800f0104201839f0cfe2de4046868317e21b7411b84ed004a01cc5c48a0b1dfa366c08081ab000d024e5bc869701260c2c08243e9886a10dc1f445e39cf21caa2efc2370d0101ee03d8b3e8bb700c41f280f08bb3008402081ef1a61175e09e88288bab198c43745bb827a3a5a0f9c04103e5073e23481ce86fb0f9473d41f383e609da15cc5bb17aa317212ec201005e08ec0d08c5d057e0ae417b825d06fa33ca2e7c4a3109104661c381188b9b269c20a89a2856f068411d82b68b973c6439545c7958e17160988a448b6f0aa41f28e99084a16da2e1cbd10cd11706045814c8b7f00bc0d0827b0e5a0a522d9ca1d137115f63638e588a1b093c286457b8076) (ReplayFast.packedGroup 6 0x1fa048c003006a01c45228091153d01c615484391d3216b41f2840708362df42b481d1095900d600180ed01fa01c44fe8a47016a00d2038c071025a179c013868317e237fc4ee412d93a2008c6ff86f70cee1bfc51040fd969a03f4038ca3b00e227c207ec0fd0bce1a0c13289fa81fb27440118dff0dee19dc51086d71b0a3b22076c0ed148e2cd40138cf71aca2d1c5708aa081db000c0768137046204b400180ed01fa04de51d8a131b2e1a3436b8ba301a62882096c085152d03f611880d31e4d03b657080a881bb04bc05185011b820fdc0e140a999ee2d12048c2310109023e6cb868f0d221afc624837702f9022633d817880fb20c4410829d104d01ee251867880e731247074071846214f2001cb0f00060232003c00114a5000e0018b1101160534001800700e204f400189fd07fa23ba003c0071ce62cd2038c0031542000c00381f1001b33dc5a3400780022d4a001cb0f0b8200340388003000e01cc0428ad501a60d42039ccad06f22b92003c071001a001c5468cad150200940e34071801a001c00180711ce60aa474c8073098e1cf467b82d3161901ce739837915ad01c67398a8e80070034001811d00e232b401a89e880e3047401a837913c9000e0068007151e32b44ed8003150500360038001001a2a6c5858001008e27d46b28025061e2ba2006c06100020034554811d16260f94100806d0af6203a006c06100022c4c1f28e99006200040458d57029612d400c813d1e26101420d841d093a003407382b300d9003609e811d001a08dc578406980022c4a030c001154627fc023c11d006b007c642807880330004554400f80022d3a006c69d00f9001e003800d001e0064582830f003339cc15480dd08720744175400f801a001c00c8b090ada101c01680a304de29dc06784b7066e13940078c3f1e5a0c743948907197a0af403086c08033101c01680a31ce63a64154843b08722b5c66281d118d219fc58681bd16f23b1c6b3803f0eed00360038001001a00641878b0a80332c4c74c84c701ba0f94100806d0af601ea006c00700022d040008b1307ca3a6401680470295001e003800d00322c1401a8cf703e227aa01ac07701d21a040cc83508033001c56b800313d100360008b13000f001c6568001166e00040d189ff000203a43408239164d001e003800d03e2005667b89f8801b03f4074801f0d0208341128239046e07c41378328800f00044ff8c1115e1000e07485de800302a400c824d00d200040458a4509e2006400685290006001c2a78a828007006400685290116000c00c84fb011629140008069001a14a40038153002a3cdc3468ca7078e305200ac1a50029000e09784fb04960c5c199819f0629000600c806901da29140018035001a006403480010806092c27d8a8f00e601c409e8dfd080a19fc0de8461011d00d601683cd014604bc6e3812f0146092c18b8dc106660c5414682f50af1000e5228035001a01a400c8b010246370c33f869716f2100c044840509f62a3c0de813d1b3e11840014089801a01a4039ca8f0df62c3201ac08b001a00642948007148a0064034800d09f6054c1e385671619006601a801903aa098c039800d080614a44fe8cb9005604b409b822515422cac09e839100ca024201ac01903aa01a452284f1154200d47268581002900d603481d5148a0c4400a4019803201a40ea855904c601cc2018035005632e4112812d026e04ec1228088827700a40344089950616ec56f40358ab2098c044858f1b12279434980350d6214d2044c13b027a050c4ed8da513f1006603481d500322912034c06901123a4c03989fa811307540348b3300e606ac69a89fa80d301a459a8069039e075403989f1197204dc1738b1e80d3073c0ea826300e600340008529011601a44fe8cb907ca04b409b8aa11656175c1c881af0ba901a60e781d50ab202240158cb907ca08942bd806900da00fc0f4816e811307540e7807305ce02244f741cf83aa2ccc0398a45039e12ec23d8b4c839f3a644fd41999c9a3b8476f8319091a131c67084990e7a0296052823e800f13ec1238007034235642028e230331054e202857081db00344f6807381da01cc0068001156d03b607680411d6619dc6538023080603a467f813d027615340f98153001a07645228033039d07666e1811b161a30f4547415382a60764039c0010806098c03985c683b300040a9800d1569054e07680411d6619dc36b8ca70046100c0748cff027a04ec037854d03e600340008153039e369458641cf801a03b40f98023080603a467f813d151d054e0118a451b8630e408d82250b460bb41e78ba305de0812076c0ed0b8e03a40a981cf03aa176412d8aec82a7003429481cf02a6075413182770d261ac40328b4d190e00d4592415381d2054c0eac00d161d073e0768a4482a7176457640ed8152007c006840301d2357c106828119fe19dc131813d194e2c145868a8f080a11a43718b11073e03b47268ad6820710141d1841c80e710c40ea400d80e600344fd407382a602a4074808d003e01cc201808b1abe0a0467f867704c204f46538bd9029a040c54b8c391d9a08e458f415382a60004046807717d235d4054415380e60ab4054808d08062d3407482810d02098411c8ecd1649041664287248207022c081407380e6041405480e9011a)) (q (ReplayFast.packedGroup 6 0x12ac203856509ea00cc3d18191009a01a45ce851f0d6a0d5c77580c480d3159420384f50f46020475d8a731786078c2a484b100d101be2d4837e806700042b284f5000601bc28f8b9d0956101c019824b1dd6054406240338002159427a800300de147c02684ab01e600cc105807d1b560e2c1488b0e80fb000c000804d01e600cc0c3806f000600042b28b9d0752084c0b084ab0826082c58e807d155605245ad40338002000c03780328103101c2b280390996206c16681bf07e636b2037c4ab00db101c2b284f500810136742804d07cd01a619384bd018901362558273009901860f5824b0be90136203856509ea02141c08b9d04a6138479087791b550106405836b019900ce1238b9c8003000c0988000804b3a1c5d78e06800300045a6400789720f22000c0030002001c01284a7081629140198b0f191e1a0c5f8867f0dba10fc6eb8b8908ca119c26e827d1cd500ce0018001000e39844fd40279092213c22b845108ba21144238eaf0ff100562c18a58800f00545ab8401004e00540008033000e2c646ea8e80806700545284027802a01045ab4015948a00540138b150066323c33f8683080e2de436e8bf107fa14046038dd7171234fc13084dd016615a47158c788067009c5018001080e291400a8027162a000c07c8032804f29140138537008300045228027009a0104576404d800603e44fd404191da3552019c03107ca355c0a580f318aa01b40268209037a0be40b88588804f2c3c00ac001000f000c38a856d080e1404137800714ee1c6425b81130445001e2b68407188a09bc53b858906a6076c15e4001966600540208a4500d2001c03080010352009c01986db0dca07b466d82e9086e0ff437383e0800f0054522800700d10186030867719f22bba019c0270db6008c020805b19ba19dc08d8ca7006630e2034ca45011605345874007804608c40038e1080c3329c1888c38804f1a241218026806708941e78580804f008c344806f1872345462b822501c61602012c56d1ded0066022825e802b00545a68a451e4a000c05d802705d21b6c3448e11161d00564fd8a450032101c6568003004a129c3868b110a0203cc00a8581037630544dd867f086610fc08282ce804b000c6568b11002a160460a867f0dba0c9200cca45000632b4280840701e60054077835100321c3425381bb161e009c708867f137610cc167843f0da618340404019804e0064708867f0dba1cba00cc351004e2c045868a8f0242029a00ac0f3007204cc1ce82cd0636031440d80110b5216341d08ee50325000e0018ac6800f26ec34083470cfd000e0008003002a009400c8033000e01842388aa91a2e021c0008b13164e047c04740619a2e021c0418068800f0054012803300c2001a019c019000604040128e99055210e401984051a85006601280150006032405480871c6600640008b3700d204f400089ff164e03a46ff811f07220222064c0031d2602a600a802500022cdc0008007004e359455140258006360c00180a9004a101c2b284f51e5211fc06540a98006360c00180250202022c00a816909ea101c2b280dd095a06f42c48f210c0a192439e858b106620ac215844d10590096012800307ce2dfa012c003080e159427a8015004a3b2c04381bd04b6360c0548d7d08fe204479084e10a3d02a620384f5037a15942c48373095a079c79040258006360c00180250e1a0324203856509ea03f4054851e8193000c6c180030192092c5ce40c980060094203856509ea02a60fe880a804b000c00a8025027202a427a8565080e00b40de85891e421814304846f06e2109c2f080c901da32f40db851e804b000c06983e5004a0aaa091c56509ea2e741ae851e81a7000c05480150006101c2b284f50bde3a6c28f825901a5041624586d281fb13840fe8f208097012c0de40ed880e159427a85891e42190c6c140dd827a050c54e40d386e606f2048c80b06d636aa042c4070aca13d440e83810a3d020e0008b270722021200ac00301060054019c00119ee2d2200ac0150066000a00ac091002a000c27a8407037a118410f80d308fa290c4fc836d003e2e7411281048123000c10f801519ee290c59881231b86206433f4015800600cc00a40258ac212b200ac00309ea101c0de8461043e159401280d3002a024400f81b11abd009600184f5080e06f410f802501da27e45948a431662037405440ed800613d420381bd004a11ac2368565043e022c0a180ed01fa10746c184ad1ba217bc12c8d950d763ccc1058821108a0fdc0e98ea5108e113c3fc40fd89ea15941ac825309ee059c6d685a71b1d00960018407043e1594045802d19ee009459440ed93de153458f40dd9ba217bc11285331b29034e27a840706da3a62054c4ad1b05024623e8a42811f0e440008aa305aa023a042c00113fe2d2407484a102863a346b5817e808f2e1c52440038006003a006cb5304622922001c0a9001a000c145870d05ae0f04023888900e3128c5a8404781520034001828b0e1a0c8420384170a0207f40654035827229f4406400d84ae0032012c12f062e0374738400d800600940068a45006a27f40238aa0806b08c429e808513b500360018025006a07c400682310a7a005201accf703e2290a012c035000601c40488a47154202d46cb868d194e034c1888aef004a) (q (ReplayFast.packedGroup 6 0x15d40b0812d0956059a07bc13f02c238cc3ba808f02c204fc08381191c6604b475a89fb01d210242a380f6825b2afc564817514290466047814f0231041e047813f020e10242b68c35002604b2083c08f0812056c078816502ba0b9409f81410c2a058475a826d171e027400880090026053c3798dd3095a17dc361816d02b2041c10d82b5088605be251849f158905b60478409171e004c1368b710f2a13420acc08f08120f9c637821c8283023c0ac814114a90566047813f1d6a27ec0b6815915a105b66ce8b5a805717fc220802a82d72d645298d9d159d05a65cc808e82b7023c027815b01310596047840902ca33920b3c84d011d0596047814f027e1024256841e82c72e4c0474101811e11b4080415d811e102413a815d013905861bd808e82b3023c204859682a31334105414d8c063c945a6414b882e052c717844b1149052e22684511141052622588d280e703a403940e1811e11a407e815f081a32cc24d80e1094a0e1c63a4143976e111a09fc08f081a3082019ca25006504f65a2813b81da2b1a09cc54b011d04de11881b4825b09bc5fb871882571644631409f8146026404e8e710012013c1c185e1013d048e0a7812a82430a0c61180d7013a004c0278dc11dad047e2d08c6c82270a0c6188409050a02740a78b6d09fe324a087c385021e05aa082c409171e004c136809d01fa29e476d402b80560eaa080c4f901fb10240de40f99d6e023a07bc4410ffd03b604780ed143503be1988b8881db0564254840d176e3b04076860b0716158c24a40ed89520564138840d0b29039626d83b70bf1038e2cf85f2815302a431c862d12f5038620483f509d2021c24d40dd875a04cc63580db0956066a06dc3ad081204cc63582c9018a00bc479809b1bd60d9a06bc28318460274009804f11ca374c0b540b38c22059405940d3917a227420b88c4819f004c29383bd041e1abc1a78d6e81970e2c06640c99b52185c059c38b013902a64ae861f12b5016e010804307220a9402d40a78b52037a005c2d10015024604888df1306116c4be40918122237422a897e8123113c22688e080e32214446844d110d019644f88b108b61ffa018c031114a11543fe4031889e1134402402f802200240604029802634f2000c029161e0004197402b882e26aa014c9fb005600a4047802f19a606841538c4f04f601242048d1103f6058a014c00114de2f1c5768029166500ae4fd806500562d34047806509f602441258515010a0324024828b00e200c41f28b8c80e310240de8cd300e2352c62081d306e6217c292806f1cbe2174226886680e32b1c4328049051600b45c6841700e22182048c4fb011e02440658e148123023c749804900ca02442048c4f1a22098413d80a7148a2eb40f48afa814f288456f8c150d0e1ac4150839307222bcc40b8ab08123022c599406580ca023c2aa884c80cb14a4048828b1d260192048c08b051614a404780650ab6012424e85290812334c6278d11175629145a88485102e12945638b45088204fc456802d1df22a7c295801d02b622cc0ee81e51b522bec17c80f711e6031a047c00114dd022e0008bc714dd00ae294808f0056022c4fe809113ca08a411389d113de335c04289df072e2802048c001011627f44eb8409071e08945dc89d1045a029c4f7851509f6385404281b9070e28041cb843116ee0c141838413022e14641cd402b844a0244059822500562914112809100920e3c1458229019e0f1c054840919a6021428a84fb0412344457981bd060e0e5c06c8413092610c420b8c54819f145427d8e150192032e2048cd31a0a06f2064c72d005e06845ec829519a502460008225051614a4064408f800208941458529011e0244064c02b141a08b4118822914ce29c41ff8a5e8123089404880b38056334c6278311016616fc2c040b3844a00ac1888c4f19a6291c11785bf146d024604880a98092102468882250a2a2bea048cc4f009210246888cd3012208a414581d709f606f405483c704123544042830701b22bcc44884930bfe120457540a9989e075c669802f0406068414a4091844a00ac522408f844a023c04882a303d2029c71489d0814f08b411489ef1dc22792048c001011627f44eb8409044a1ab46538e2913a208b411489ef13ca0c6470d80850a2a13ec02989db037a06e44f88dfd1b8610c408d8a1b16ee32d407a8326811f000404589fd13ae10241128261189a39f2045c225046208ac4e88bb913c902262c38467010e0384248408788ce17440de40858ade13ec1258e54810731b40d3858a81030c4c572407d8afe0c7a034c22d0e49014e266804d807207dc0278298808316bc06340338b66036a007c5451461000e1a088928003003c0008d83008200cc000800301162dfc2558565094e13d42038d3b02ce0244026812309c23c8427282df1b55013627a8565080e129c2558d3b01222e740b384b707ca07ac0268d09196a0f5c1b8835b01ca033c06080d700a5013625584a7080e159427a809118e501060008d830002000c25584a70aca13d428f8407008100ce01980010006360c2b284f509563ce2019c001000600cc2b28ef6806700046c18001080e159427a8003095600cc0938133009a05b428f404d8006000425584070aca13d41c08001000600cc0938565026605ea019c0010006) (ReplayFast.packedGroup 6 0x1160208b1a80772f942a9808e804f010455b8a17171210c4690401d889e25b200bcc9d011d001e00e8c53007602ec00e8ca3002e379404a8007082e009c74c89fb00a60114522801f19ea2d12029c08f007602ec00e8ca3002e379404a8007082e00f474c89fb081212ac056851b00a6104c5b18a55011211045ad4089915e221c14e80ee80a7023c02084ab081206241b7809904e2033a022c16b142e2b2c22080ef115a22bc14e855b0a56221c568864f116500ee05d801d002e379404a800708e203b407084a5007604f476f803580820f0416b80348077314c00ec01d0175009e0478bab09ce01445b9401d9d3227ec5768021002e010c00e80271a5a00ae047840914a615642ad8a5114aa314440b8a4d19ea285a013c04113f639ac105824d1c0e04c401380e9177e1fe2013cacf0ab22b3200ec041000e3a644fd820b1cd6210c20b8056800f023c00b8409083e3a64003824d0ade007401d8053008215bc4fd820b1cd600ac52a8b631092009c07784531d0e25d422588d0805701044fd8e6b041615bc01580ed15da01142e78a16805701044fd820b011e10242a38e6b0ade2bb40228a5300562932022c0af1092009c28e8bb5015100ee04780410812005c20f80070ade00742aa8e99163a2c6c01d854700562c5201dc08f00822c744fd80ed176e2adc07484a31002034c4ba8cb706bd0076047851b011202ca003c0411d3200740038bb3008a00ec58c804104162bb452880af845220e201dc0411d3200740038045041600ec576822b107100ee020803b1d3200746398095000e2ecc022820b15da28c458a8441046e2542041c0411cd62c62003c01d1d32001c022c0411e65001e0208045003a097c098808f0082102420f801718e6011400e825f1792025474c820b0aee18644fd80070b2207ac28280fd0ba62efc05f808301d22b1a003c08f0812107c00b85a5000d020e05788d9119e0cac466404598e6025400e8e9913f601140414095811e30045db842481070104047832318e6005c204841f0b4a12e474c801d041615dc30c8083012a1cf40f5850501fa174c05880af1c96035465b86668163023c0208e990416005c204841f0aee1864424808f0812107c74c89fb01d203ac229845d12e625544b8830d18322562057c8db11aa234c46784730afa0dd201dc08f18e6005c204841f0b4a12e401d4095811e31cc00b8409083e169425c85910e79020e020808f18e6005c204841f0aee03b41d881230106085c2c88cb501f9020e0478041002e102420f857707623894020808f002e102420f8577076231cc2d280bd0266023c25c8409072a0d8203fc45908a62592019c04100650076047807f1bca00f400b8409083e169463881a109720b2c04780b1012a00740278c9c80ff023c204808300fe004c00b8de5083e169425c8095887210ec095873c810701040478e99091a134c00c898500fe36f40088017007a379410782c70812107c2d28095042a314c25c88f501fa020c21d84188107010474c801909a61234041407f8082023c74c8019041e0bfc24684d3130a379401e80170812107c2d2809916e6068425c81cb003a085405780fd04ce04341df803b81121cf200cc08f00a2075c5b94017811e010474c80170076032c14280190416083c47a814f00e6076c19e4019811e3b8c615808f172a023c00b80cb081200ec38a80f91d32023c2a38d8313f6006403f808e8033010401389a91cd60062066c8d102922352065c08f0076005c2048c17011e010404b8d8318e610ec06f8ee716a210b409083c0812f023c1c680cb013901fe743807e8077140404780fd00761024255801701ad020e020820b178226144db403b8076105c699407f9e0a0f72039c08f09fa041a01dc017095a023c2048017050e03343654017802e31cc01d843908760f6c20b808f18d207f4365401798e61c340478eb70082023c74c80ed00e61b8465b83c11a660f5c03f8e47067e0d3c06080171a7901fe047843b08720b140478283010501ce047843b1d0e10240398225173a037c522807f01ee10b40e485410c1a036404e407f8082023c1128b1d045208c46218afc80e73a6452281f101da27ec0398ad1003e35b404b807e80e702ec0f880ed158e2fa46cc80730d0902ee0208b0e811b322c04740459cd6011203ec04107d501e602083631b8a0d92020c08f06f601e408c808d01762ccc047840900f204b4076854701e231ac047803b08122e3c08285050a0600441fa804080f301e456340418e7a39bc0208c7280f3023c2048b8f007e3ad44fd808d003e01dc03e8c830cee329c5f480788233046409f80ed16ad04fe0478eb513f6023400f813f0d062fc435e8acc827f023c0a08eb513f6023400f8e431599046608c8b5f011e023475a89fb1b3a2b340478eb513f605042318207027e2d820a0c07d154d04fe04784ab069104b604784090b3504660ce808e820f162407e40f7889211d407b86390c62265a07bc475133218fc4e5407d811e0674047840901e2041c2ba815b00fa09b41d382ba80fb023c0b1801301ee102407881070aea107c255813f02b605840ae826d047a01f408c80c901ca04b41d382bc825b002400886eb09e6199208cc08f1d6a0ce424c82bc81ef38cc04780f7020e15d4204815b1d6a04640b9849901f60ed466c4119820e)))) (q (q (ReplayFast.packedGroup 6 0xc24e809301aa061c0c680f705c9026e002850b02d100c604c803100fd0106099804080a3014405b806c81170c242ce408981fa001c29c80c8810f03a450a400b801600e4019809d1011002e06280c1103616b400580cb00662022035c3010b39019e00c80490135015602a808880b7016c4fd405381e627ea016c02d13f5012602489fa806b05cc01a40458b52014a006c00d008900de05f8f208057028c01b40258056146a010c0250041019601280b280bb01ac00d405b8092019a02bc2ff015900de00880a1027900ae04380b2804311fc24481f500fd005e00b8152803b00f40ca401b800a029200bc065004a03ac10c807e801f3c8c0cb819b006203d4635801700a201b2003c4fb01f9001605d8007011627ec02e8e6b0112003c002801b00e22bb451c80211b26089c02d802b0e1a293200dc323011627ec02e8e6b0112003c0b980190036035465b80fb10820c2417d8397109e03fc41e401b801e022c4fd805d011239ac65f400784ae022c02e808913f639ac0078019003621041c88006803705cc090810d197d001e045805d011227ec7358007049a03e401b83d5003214fc0538b2b0036015c20b801c80e305cc09b80af108100de01b807107b101766298a45000b001c002808b13f602ec73584cd001e007c7458b4c800b02ec003805d099a003c04589fb003e01dc0b984bb15da08a4074800500d2157c5928cf517d22b845a2405d969a022c4fd8c8f0d062fc402e800e8083010409c408f813e023a0a4c4af011d036e06d808e816702cc04740fd81fa023a06ec0dd011d00a6014808e8227023c02081128287151c04741419c06023a026c04d011d04fe40f808e827b0efc047413780820bca099cedd011d02e602080b880c70104031412d80820f4a095c817011d04a602086e08247010435a412186de023a08fccaf011d0466160808e822b3254047410d80823162083c0410f0d035606a808e820b34440474103976e023a07bc1cd011d03c608a808e81df308c04740eb988e023a072cb77011d03860e0808e81bf0da404740d99956023a06bc129011d034e6e7808e819f38fc04740cd8082391a065c0411c01017e02f808e8137026c04740c9808215da028c051011d013e027808e817f103c04740bd80822c4205bc27b011d02c6141808e815f01041e040ad80820f0a054c041077902960208b08813b010412f409984fe023a024c049011d0226020820a80ff0274047407d8132023a036cb73011d01960af808e807b053c047403b82aa023a018c157011d009e0208a30804b103404740198812023a002c687000a1a0a007c0250262023c01280ed000e102400c8dcf0956025c00782850075003e020808f001e009400c8dcf095615dc5cc400f8082023c204802501da00646e784ab012e001c5cc8baf011627ec013850702a21464007895f12c6258430d8a54803302ec020808f000e022c4fd80270032003c01280ed0812151c1ea8a51099a0544264881700622bb40368021005500c600e84170079003e020800f099a294200cc08f0082001c04589fb004e006400784cf0a0e0094076840900ca2ebc04b8a55006201f420b80df090501f60478065004a001c5d780ed0812151c1ea808910990196020808b13f6009c518808f004a12ac4268715000e022c4fd8027003203b4204854707aa12ec5298a4d08823a0436f87050dde0a5c04486c9110d00c6020855d146100660478041004a03b42048547000e0f5404589fb004e0244018801918362f043038064807b25a44b7844f089a235c4b58978804b022c4fd8027142e314c047803d1d6e01040478025014a001c1ea808b13f601f41058409007a093429f80a7003a105c27180c9000e0934271853f011e01045d98249049a001c2048c7701ca12b423781bd023e08543328c91013900960478041014a001c1ea808b13f601f41058409007a093429f80a7003a105c2718bc9176612940128e4704ae3adc2fb80b3139e2b4200ec8f10b4225ac066807f003a259a053c08f0286151a052c08b13f6009c0528037142d02960528c53007902961ec808b13f6009c50b80718082023c6e780070b5a102420e81ad01fa109c1268bc919f6138c038809d016e11bc141810280e31204084858880a7195c06f403d811627ec50b80278176009c02a8007007a13347358030807b023c07684090a8e015400380311cd600f4267805307aa01c4426808912d6025445087fd08a6227a04ac0950896113c4004095915611643ff4089829622ac44f8457116101c6047800700aa00c4735803d00a6133c07684090956105c5d7809701be2d44241855d1699014e04780ed0812151c0038dcf07b212742558433014e2ebc04b84450006117c5ad4031811e010407684090a8e001c0298031108600645ea8bc100061fea018c08f008203b42048547000e0f54048801917aa2f0410782ff0da600c40388417053622ba029c08f01da10242a3800700a60f540448091908e2114225844f089a21243fc884f095625d2044c041003232945ea8bc10121014e0208843194a216a013c0bb00ee001c02984cd1cd6009a029cacd00a602ec647868317e239ac5c44053811e014c00384c7099e02ec647868317e219fc36e801f00ee010c74080591596039c0f882c50e7a02942c54053800e12ec05d8137159d) (q (ReplayFast.packedGroup 6 0x2ec116800908620e5c11880010352001458f8b35010238540928011869a0d0c4064001801608947148011004e00440058225011a002430c8a151492128c2ad8001010e013c02b8092802300440058015862202ea008c011001608940468009002a02ec27d8225045a08a4218811d15be06cc54140158012002c05d82290862370c3428af11892060400040118016001400d8011000a28fa004c00b000a18640018015001228fc00d800b000a00461148ae4801318640058015003a03c430c800b002a0074002801900a200840088009004a17c40038e1506fe0d3463e4025863200c42f980e50b4e0b1a010c6190016005400e8051003200c4002802101b60392010c01900fa00ec30c800b002a007418c8051006203b40038e1508de0d342178ccc803b000c0768225000a006409681eb17d61c9c6de811901050056076822501ae33bc09a8082801f0064012400b802a01d430c801902420084001801b000a0074283855d001e002c1d6801902420144072400b8262048c05482b106020524387800a801f04c400c8121071e000c00d800502360d540c182b100fe003c13080951475007630c80190242048c00180ed000a00740c18127031601f40088009018e23cc65a8007167d007630c80190242048c014801d030a0c0406a811f05c9007600180ed000a0064062801d11e632d40b38b3f0a2e06f2014c121031e062405c802f00f9005600a802101da006430c8097022e008407686190032025c00a8003003600a40158bb1005a0bc4428829d111d00b630c802b01da006404b82f10c6e1874448402b8afe160c30c80ed0032025c015889b113a1884441402b81da0014070806d023211bc04440298c3216d200ac02100ea001400c8619002a167c2dc806105b20b6c06d85f6802b186400c802101da01d401480d117de0d2c01e802b00ce147400a8215009500ae010861900ea00a40688bef069600f400282490a3a000c59f80150aaa006407685dd0036012c27585130e061c2c36e8689191e3a0451e40298c32006407680650825008603a80190c3200ac014824900b600840168bef03d617d42cf8412805b016c30c8021008a040c03580bb022e022c02f82f1176200b414e863710a1017e02f811680d70064024806b00f9017e20b8619175e2ec405d889b0c321c5c743889d1bea18847358956808b092430c804480b7092400c8619095a025c022c06f00bd00a601580750c3200a402284ad02de02ec02d888880df2fbc0b3405b8c3204dc1c98aba808b050430c80bb006a04ea014c02b00ea027401480450276013e05d839700f5011605d802d072e04ea016c619111e187401088908053001430c835d06b600a460680c511e601bc00380e28053186404e802906ba00b400c849308261474022804f013500a61a585c9005100b630c802100ce02c430c802d0032012403e809f00d610b2016c02d00b5027e00c804900fa00b4002861906ba0d6c04f80a100d71204035806681431864149851d0191027e2cf8c0d1035027604e8619095a001400c849300be167c60687170b720d741a582dd018a00bc09e84290879027600c8619012d019672d83e300fd017e02f8891111e187c444405f80be232c31c88bc80bf188431688ba805701d400c8619019a048405780370046048c1ab83030602019402f802b0c3212b402c80bb028e02ac0f784a3156100ae00c802b136d017e30c8075019a00640578357006e0c0c032877300be095c5f4409b80fa01b4240854280cb006401b8301015e0cfc0908123019a026c00280c511e600a601480648137006401b8301060604a400284ad1786161c4798de880b716f4184830700b5020e00c85f7170613ec0254075810601d4435408380321864012c0970043006401280210c1a059c1618541091e01fa03ac5fd010601d4432841710b501d630e86230c5601d2046c08d002603ba01ec03d0222026a014c02901dd026e06c803d07da01f204ac01f175102462188a168107218443586250c5a187c03ac86710b2398c4344073800a2cfa027c0110012013c2f0859d018501ae10a80fc80c7008c1f84059805a016a02bc12900d5014e7408ac4806f048405640238242015a007c02d00a6016a001c0ed0032003c09580970006012408c803700022d3a001c00f02e604c4001400f8262003c528800f000a006405e80590b020144018802280b3003c02c80ed168e39fc61c4059809200040778b5280830f1402a8083109500de27a856500e600da007c5c501da00fc05d8c8f168a19fc36e8231003232c44dd800f04c201fc01e8bf907f20f7c54f81ed00ea0f842118176801f00fc05d8231137610cc6588f25097601dc283801900a200c4072800f02923b7c048804107f607a40318e26807f019c00080b1169d003e01f817300ee000c05d80ed0226003a01fc0bb182a1a0c5f886870d62155401f81e904f212ec4dd8433067639aa011c0dd01c9003e06484ab004626ec38d858102360ec40074023804608c45a64023982a1a0c5f880c90956008c00c804300b2039c0a18094812331ac60f403f853e30cc130803f00d9000e522813b0176001c00c809b137610cc04e80031cd601540484003803200c40288247000502760e98114813700640188051044a08a45768003813615540958389000a0064285814301a6) (ReplayFast.packedGroup 4 0x2eba008c225000a03b40018011020e04b427d8007027e0dcc2924011800a000c00d824d04ae01741968ae6801b008400e800b044a00640288031001a004407283070389003630c800f0002003408b4021803a002c112800100321864010800f022e00dc01184d68043007400582250c3212fa00ec0010c32003c006848680230bf4072400d80a2006430c81210072003401182ff01c9003600c81210c32002c112805118ba0bdc07280368013045c000c00d00160894000800900222ee450b40118c32002c11280510002068400e80110175007617082d90132033c73e85f680230e5c00080090c32007401080af0bee3854003801102162032010c0190016089404680010012186470d831915c2038c2f985a70b5607140648062803b002c112808d0c322f6c0008bb9006a000418c8009003218647708edf00462fd47568412801b002400580bb08620e5c118822500022ee430c808d0342003400e8035016a011c70a85510ab60d0c28c888a803b004472685f68023046c00c8e15000e040470d8d051a12023a006c009001602ec2188397044a00045dc8619001a02bc2fb8035101a38540858006801b02ec00e80091b861a1c358800b044a0234218839700022ee430c83190022385462f800d0be609842ad85a70b56279c151401d8016))) (q (ReplayFast.packedGroup 3 0x2d403b8e4d062100360028a4718a60534020400b8ade3822004c0031671001e0028b328003002c1128e290016000400682250c32004c27d800f0a4a001c05d80551cd6006c0a340078012003400980010016089427d8525000a001c1b98619001e004400c804900fa2ebc240842d006e008c18080588027002c00680148013002c1128001001a004430c80090066155c18b8099025e01e2004c00b0002003400880190c3213ec009807d020a0022009c2250026012411080bb00aa39ac18b807101210026000800b044a13ec29280170c32003c003801902b600340088005021e04246a080790b4202bc004401b8c32) (q (ReplayFast.packedGroup 2 0x2912000c001000a0034005812b0011002e00280bb00162afc09d81450cea014a005c00d0002001405d801f0d7a19dc653806900162c7c0428b388017000405d801f0d7a19dc36b8ca71b3a348c60a8dc307a2089406f84bb00160134579400d801a007c039800301762b2435e8677194e01a460a8dc31656) (ReplayFast.packedGroup 1 0x1f8007000202ec37b8005148a000c00080bb008607fc647400598a62bb2001c003158d00060068001049a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20508 : (runProg 6 (evenMask 217) (s20508,get4 s20508 0) p20508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h46 h52 h72 h74 h85 h99 h102 h104 h108 h110 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6657 u46 46) u52 52) u110 110) u116 116)
  have u89 := (R (R (R (R Z6658 u46 46) u52 52) u110 110) u116 116)
  have u59 := (R (R (R (R Z6659 u46 46) u52 52) u110 110) u116 116)
  have u123 := (R (R (R (R Z6660 u46 46) u52 52) u110 110) u116 116)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s20508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4744 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1027,(R (R Z6873 u46 46) u110 110),Z1027,Z1027⟩,(R u37 Z1973 37),(R Z3233 u59 59)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4848 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z7310,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2412,Z3373⟩,⟨⟨Z631,Z5086,Z631,Z631⟩,⟨(R u91 Z1426 91),(R (R Z7639 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3787⟩,⟨⟨(R Z803 u8 8),Z5481,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u91 Z1586 91),(R u121 Z2932 121),Z4292⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4768 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6953 u46 46) u110 110),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u104 (R (R Z2063 u72 72) u102 102) 104),Z3268⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4869 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1225 u8 8),(R (R Z7385 u46 46) u110 110),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u44 Z2442 44),Z3495⟩,⟨⟨Z679,Z5132,Z679,Z679⟩,⟨(R Z1496 u89 89),(R (R Z7693 u52 52) u116 116),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R Z2802 u102 102),Z3859⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5760 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1635,(R u121 Z2974 121),(R Z4476 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4788 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1125 85),Z7000,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u44 (R u35 Z2175 35) 44),Z3284⟩,⟨⟨(R u74 Z506 74),(R (R Z4898 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1307,(R (R Z7449 u52 52) u116 116),Z1307,Z1307⟩,(R Z2563 u52 52),Z3579⟩,⟨⟨Z729,Z5189,Z729,Z729⟩,⟨Z1529,(R (R Z7764 u52 52) u116 116),Z1529,Z1529⟩,Z2841,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z929,Z5848,Z929,Z929⟩,Z1656,(R u57 Z3106 57),(R Z4580 u36 36)⟩⟩,⟨⟨⟨Z176,(R (R Z4806 u8 8) u72 72),Z176,Z176⟩,⟨Z1148,(R (R Z7091 u52 52) u116 116),Z1148,Z1148⟩,Z2276,Z3310⟩,⟨⟨(R u91 Z557 91),Z4963,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),(R (R Z7518 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2641 u99 99) u116 116) u123 123),Z3645⟩,⟨⟨Z766,(R Z5380 u36 36),Z766,Z766⟩,⟨Z1549,(R (R Z7850 u52 52) u116 116),Z1549,Z1549⟩,(R Z2881 u52 52),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),(R (R Z6789 u52 52) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R u35 (R Z1788 u33 33) 35) u36 36),Z3173,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4753 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u116 116),(R (R Z6880 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u104 (R u101 Z1988 101) 104),Z3246⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4852 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1199,Z7317,Z1199,Z1199⟩,Z2418,Z3380⟩,⟨⟨Z648,Z5093,Z648,Z648⟩,⟨(R u91 Z1430 91),(R (R Z7648 u52 52) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2764,Z3816⟩,⟨⟨Z813,(R Z5543 u36 36),Z813,Z813⟩,(R u91 Z1596 91),(R u121 Z2942 121),Z4348⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z6971,Z1107,Z1107⟩,(R u121 Z2100 121),Z3272⟩,⟨⟨(R u74 Z486 74),(R (R Z4875 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1231,(R (R Z7393 u52 52) u116 116),Z1231,Z1231⟩,Z2471,Z3539⟩,⟨⟨Z699,Z5159,Z699,Z699⟩,⟨Z1504,(R (R Z7723 u52 52) u116 116),Z1504,Z1504⟩,Z2806,Z3866⟩,⟨⟨Z883,(R Z5765 u36 36),Z883,Z883⟩,Z1642,(R u121 Z2978 121),Z4520⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4792 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1129 85),(R (R Z7025 u46 46) u110 110),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R (R Z2221 u99 99) u108 108) u123 123),Z3296⟩,⟨⟨(R u74 Z510 74),(R (R Z4902 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u74 Z1345 74),(R (R Z7476 u46 46) u110 110),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2584,Z3601⟩,⟨⟨Z739,Z5214,Z739,Z739⟩,⟨Z1534,(R (R Z7835 u46 46) u110 110),Z1534,Z1534⟩,Z2853,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z933,Z5852,Z933,Z933⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z3132 121),Z4596⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4811 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1175 85),(R (R Z7124 u52 52) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z2317 101),Z3314⟩,⟨⟨(R u44 Z583 44),(R Z5020 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1395 27),Z7529,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2646 u99 99) u123 123),Z3663⟩,⟨⟨Z772,Z5386,Z772,Z772⟩,Z1553,(R u104 Z2893 104),Z4092⟩,⟨⟨Z989,(R (R Z6823 u46 46) u110 110),Z989,Z989⟩,(R (R u37 (R Z1888 u33 33) 37) u38 38),Z3186,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4759 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1041 u116 116),Z6900,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u104 Z2042 104),(R Z3259 u123 123)⟩,⟨⟨(R Z324 u8 8),(R (R Z4858 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1206,(R (R Z7339 u52 52) u116 116),Z1206,Z1206⟩,Z2429,Z3386⟩,⟨⟨(R Z665 u69 69),Z5099,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z7675 u46 46) u110 110),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R Z2776 u38 38),Z3828⟩,⟨⟨Z822,Z5735,Z822,Z822⟩,Z1620,(R u57 Z2948 57),Z4428⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4780 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R (R Z6978 u52 52) u116 116),Z1111,Z1111⟩,Z2112,Z3276⟩,⟨⟨(R u74 Z495 74),(R (R Z4880 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1238,(R (R Z7405 u46 46) u110 110),Z1238,Z1238⟩,(R u121 Z2516 121),Z3550⟩,⟨⟨(R u74 Z708 74),Z5174,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1511,(R (R Z7754 u46 46) u110 110),Z1511,Z1511⟩,Z2824,Z3875⟩,⟨⟨Z906,(R Z5773 u36 36),Z906,Z906⟩,Z1648,(R u121 Z2982 121),Z4544⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4797 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R (R Z7031 u52 52) u116 116),Z1134,Z1134⟩,(R u44 Z2229 44),Z3301⟩,⟨⟨(R u27 Z531 27),Z4943,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u74 Z1353 74),(R (R Z7485 u52 52) u116 116),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R Z2588 u116 116),Z3616⟩,⟨⟨Z753,Z5319,Z753,Z753⟩,⟨Z1538,(R (R (R (R Z7839 u46 46) u52 52) u110 110) u116 116),Z1538,Z1538⟩,Z2857,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z945 27),(R (R Z6725 u46 46) u110 110),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),(R u121 Z3142 121),Z4636⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4822 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,(R (R Z7160 u46 46) u110 110),Z1180,Z1180⟩,Z2382,Z3322⟩,⟨⟨Z596,Z5029,Z596,Z596⟩,⟨(R u27 Z1401 27),(R (R Z7555 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u37 Z2712 37),Z3753⟩,⟨⟨Z776,Z5394,Z776,Z776⟩,(R u27 Z1560 27),Z2900,Z4156⟩,⟨⟨Z1003,(R (R Z6842 u46 46) u110 110),Z1003,Z1003⟩,(R u101 Z1898 101),Z3202,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4764 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1083 85),Z6945,(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R u104 (R Z2058 u102 102) 104),Z3264⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1214,(R (R Z7358 u52 52) u116 116),Z1214,Z1214⟩,Z2433,Z3443⟩,⟨⟨(R Z670 u69 69),Z5113,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1482 85),(R (R Z7682 u52 52) u116 116),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2790,Z3835⟩,⟨⟨(R Z828 u72 72),Z5748,(R Z828 u72 72),(R Z828 u72 72)⟩,Z1627,(R u57 Z2952 57),Z4448⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4784 u8 8) u72 72),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1115,(R (R Z6988 u52 52) u116 116),Z1115,Z1115⟩,(R u74 Z2152 74),Z3280⟩,⟨⟨(R u74 Z499 74),(R (R Z4886 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1250 u72 72),Z7431,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2537,Z3568⟩,⟨⟨(R Z721 u110 110),Z5180,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1520,(R (R Z7758 u46 46) u110 110),Z1520,Z1520⟩,Z2836,Z3883⟩,⟨⟨Z920,Z5799,Z920,Z920⟩,Z1652,(R (R Z3101 u108 108) u123 123),(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4802 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1139,(R (R Z7064 u52 52) u116 116),Z1139,Z1139⟩,(R u44 Z2236 44),Z3306⟩,⟨⟨(R u91 Z548 91),Z4950,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),Z7507,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2592,Z3635⟩,⟨⟨Z759,Z5365,Z759,Z759⟩,⟨Z1543,(R (R Z7844 u52 52) u116 116),Z1543,Z1543⟩,Z2863,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R Z6744 u52 52) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z1760 u102 102),(R u121 Z3150 121),Z4664⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4842 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1184,(R (R Z7169 u52 52) u116 116),Z1184,Z1184⟩,Z2401,Z3353⟩,⟨⟨Z608,Z5066,Z608,Z608⟩,⟨(R u91 Z1422 91),(R (R Z7562 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u101 Z2734 101),Z3776⟩,⟨⟨(R Z798 u8 8),Z5412,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u27 Z1571 27),(R u57 Z2915 57),Z4180⟩,⟨⟨Z1016,(R (R Z6869 u46 46) u110 110),Z1016,Z1016⟩,(R u37 (R u35 Z1969 35) 37),(R Z3209 u110 110),(R (R Z4735 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4747 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1029,(R (R Z6874 u52 52) u116 116),Z1029,Z1029⟩,(R u37 Z1974 37),(R Z3234 u59 59)⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1190 85),(R (R Z7314 u46 46) u110 110),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2414,Z3375⟩,⟨⟨Z640,Z5088,Z640,Z640⟩,⟨(R u91 Z1427 91),Z7640,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 (R u85 Z2745 85) 101),Z3810⟩,⟨⟨Z806,Z5485,Z806,Z806⟩,(R u91 Z1590 91),(R u121 Z2933 121),Z4300⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4769 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z6955 u52 52) u116 116),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u57 Z2067 57),Z3269⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4870 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1226 u8 8),(R (R Z7386 u46 46) u110 110),(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u44 Z2454 44),Z3508⟩,⟨⟨Z685,Z5136,Z685,Z685⟩,⟨Z1500,(R (R Z7718 u46 46) u110 110),Z1500,Z1500⟩,(R Z2803 u102 102),Z3860⟩,⟨⟨(R u65 Z866 65),(R Z5761 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1636,(R u121 Z2975 121),Z4480⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u85 Z1126 85),(R (R Z7022 u46 46) u110 110),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R (R (R Z2217 u99 99) u108 108) u123 123),Z3293⟩,⟨⟨(R u74 Z507 74),(R (R Z4899 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1329 u25 25),Z7452,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2573,Z3589⟩,⟨⟨Z733,Z5190,Z733,Z733⟩,⟨Z1530,(R (R Z7765 u52 52) u116 116),Z1530,Z1530⟩,Z2847,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z930,Z5849,Z930,Z930⟩,Z1657,(R u57 Z3112 57),(R Z4584 u36 36)⟩⟩,⟨⟨⟨Z182,(R (R Z4807 u8 8) u72 72),Z182,Z182⟩,⟨Z1158,Z7094,Z1158,Z1158⟩,(R u37 Z2291 37),Z3311⟩,⟨⟨(R u91 Z558 91),(R Z5013 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),Z7519,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2642 u116 116) u123 123),Z3647⟩,⟨⟨Z768,(R Z5381 u36 36),Z768,Z768⟩,⟨Z1550,(R (R Z7851 u52 52) u116 116),Z1550,Z1550⟩,Z2887,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z6792,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u35 (R Z1791 u33 33) 35),(R Z3179 u46 46),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4754 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1038 u116 116),Z6883,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z1998 101),Z3247⟩,⟨⟨Z300,(R (R Z4855 u8 8) u72 72),Z300,Z300⟩,⟨Z1201,Z7319,Z1201,Z1201⟩,Z2420,Z3382⟩,⟨⟨Z654,Z5095,Z654,Z654⟩,⟨Z1447,Z7650,Z1447,Z1447⟩,Z2766,Z3817⟩,⟨⟨Z815,Z5677,Z815,Z815⟩,(R u91 Z1597 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4356⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4775 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z6972,Z1108,Z1108⟩,(R u121 Z2102 121),Z3273⟩,⟨⟨(R u74 Z488 74),(R (R Z4876 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1232,(R (R Z7394 u52 52) u116 116),Z1232,Z1232⟩,(R u104 Z2481 104),Z3545⟩,⟨⟨Z700,Z5163,Z700,Z700⟩,⟨Z1507,(R (R Z7727 u52 52) u116 116),Z1507,Z1507⟩,Z2811,Z3868⟩,⟨⟨Z887,(R Z5767 u36 36),Z887,Z887⟩,Z1643,(R u121 Z2979 121),Z4528⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4793 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1130 85),(R (R Z7026 u46 46) u110 110),(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u44 Z2224 44),Z3297⟩,⟨⟨(R u74 Z511 74),(R (R Z4903 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u74 Z1347 74),(R (R Z7479 u52 52) u116 116),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2585,Z3613⟩,⟨⟨Z742,Z5215,Z742,Z742⟩,⟨Z1535,(R (R Z7836 u46 46) u110 110),Z1535,Z1535⟩,Z2854,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z934,Z5869,Z934,Z934⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z3136 121),Z4608⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4812 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1176 85),(R (R Z7133 u52 52) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2320 101),Z3315⟩,⟨⟨(R u44 Z585 44),Z5021,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1396 27),(R (R Z7552 u46 46) u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2700,Z3670⟩,⟨⟨Z773,Z5387,Z773,Z773⟩,(R u27 Z1554 27),Z2894,Z4096⟩,⟨⟨Z992,Z6824,Z992,Z992⟩,(R u101 Z1894 101),Z3193,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4760 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1070 85),(R (R Z6926 u46 46) u110 110),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u104 Z2043 104),(R Z3260 u123 123)⟩,⟨⟨Z326,(R (R (R Z4860 u8 8) u36 36) u72 72),Z326,Z326⟩,⟨Z1208,Z7340,Z1208,Z1208⟩,Z2430,Z3388⟩,⟨⟨(R Z666 u69 69),Z5100,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1475 85),(R (R Z7676 u46 46) u110 110),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R Z2777 u38 38),Z3829⟩,⟨⟨(R Z824 u72 72),Z5736,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1621,(R u57 Z2949 57),(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4781 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1112,Z6979,Z1112,Z1112⟩,Z2117,Z3277⟩,⟨⟨(R u74 Z496 74),(R (R Z4882 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1240,(R (R Z7407 u52 52) u116 116),Z1240,Z1240⟩,(R u121 Z2519 121),Z3563⟩,⟨⟨(R u74 Z709 74),Z5175,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1513,(R (R (R (R Z7755 u46 46) u52 52) u110 110) u116 116),Z1513,Z1513⟩,Z2829,Z3879⟩,⟨⟨Z908,(R Z5787 u36 36),Z908,Z908⟩,Z1649,(R (R Z3074 u52 52) u59 59),Z4548⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4798 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1136,(R (R Z7032 u52 52) u116 116),Z1136,Z1136⟩,(R u44 Z2230 44),Z3302⟩,⟨⟨(R u91 Z541 91),Z4944,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1355 u89 89),Z7501,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2589 u116 116),Z3620⟩,⟨⟨Z754,Z5354,Z754,Z754⟩,⟨Z1539,(R (R Z7840 u46 46) u110 110),Z1539,Z1539⟩,Z2858,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z6727 u52 52) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R (R Z1737 u33 33) u38 38),(R u121 Z3143 121),Z4640⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4824 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,(R (R Z7163 u52 52) u116 116),Z1181,Z1181⟩,Z2388,Z3341⟩,⟨⟨(R u74 Z602 74),Z5033,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1402 27),(R (R Z7556 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u37 Z2714 37),Z3754⟩,⟨⟨Z777,Z5395,Z777,Z777⟩,(R u27 Z1565 27),(R u104 Z2901 104),Z4160⟩,⟨⟨(R Z1011 u52 52),(R (R Z6844 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u101 Z1899 101),(R Z3205 u110 110),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4765 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6947,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u104 (R (R Z2059 u72 72) u102 102) 104),Z3265⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1216,Z7360,Z1216,Z1216⟩,Z2434,Z3458⟩,⟨⟨Z671,(R Z5128 u36 36),Z671,Z671⟩,⟨Z1483,(R (R Z7683 u52 52) u116 116),Z1483,Z1483⟩,Z2792,Z3839⟩,⟨⟨(R Z829 u72 72),Z5749,(R Z829 u72 72),(R Z829 u72 72)⟩,Z1628,(R u57 Z2953 57),Z4456⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4785 u8 8) u72 72),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1122 85),(R (R Z6995 u46 46) u110 110),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u74 Z2163 74),Z3281⟩,⟨⟨(R u74 Z500 74),(R (R Z4887 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1251 u72 72),(R (R Z7438 u46 46) u110 110),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2541,Z3572⟩,⟨⟨Z724,Z5181,Z724,Z724⟩,⟨Z1521,(R (R Z7759 u52 52) u116 116),Z1521,Z1521⟩,Z2837,Z3884⟩,⟨⟨Z922,Z5820,Z922,Z922⟩,Z1653,(R (R (R Z3102 u108 108) u116 116) u123 123),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1140,(R (R Z7078 u52 52) u116 116),Z1140,Z1140⟩,(R u44 Z2239 44),Z3307⟩,⟨⟨(R u91 Z550 91),Z4951,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z7509,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2593 u116 116),Z3641⟩,⟨⟨Z761,Z5371,Z761,Z761⟩,⟨Z1544,(R (R Z7845 u52 52) u116 116),Z1544,Z1544⟩,Z2868,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R Z6773 u46 46) u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z1761 u102 102),Z3155,Z4668⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4845 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1186 85),Z7171,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2403,Z3355⟩,⟨⟨(R Z616 u108 108),Z5067,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),(R (R Z7563 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3780⟩,⟨⟨(R Z799 u8 8),Z5417,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u91 Z1580 91),(R u57 Z2923 57),Z4240⟩,⟨⟨Z1018,(R (R (R (R Z6870 u46 46) u52 52) u110 110) u116 116),Z1018,Z1018⟩,(R u37 (R u35 Z1970 35) 37),(R Z3210 u110 110),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4748 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1032,Z6875,Z1032,Z1032⟩,(R u104 (R u101 Z1986 101) 104),Z3239⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4850 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1193,Z7315,Z1193,Z1193⟩,Z2415,Z3376⟩,⟨⟨Z642,Z5090,Z642,Z642⟩,⟨(R u91 Z1428 91),(R (R Z7646 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 (R u85 Z2746 85) 101),Z3811⟩,⟨⟨Z809,Z5487,Z809,Z809⟩,(R u91 Z1591 91),(R u121 Z2939 121),Z4312⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4770 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z6956,Z1095,Z1095⟩,(R u121 Z2093 121),Z3270⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4873 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1227 u8 8),(R (R Z7387 u46 46) u110 110),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u104 Z2469 104),Z3510⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z5151 u36 36),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨Z1501,(R (R (R (R Z7719 u46 46) u52 52) u110 110) u116 116),Z1501,Z1501⟩,(R Z2804 u102 102),Z3861⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5763 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1640,(R u121 Z2976 121),Z4500⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4790 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1127 85),(R (R (R (R Z7023 u46 46) u52 52) u110 110) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R (R Z2219 u108 108) u123 123),Z3294⟩,⟨⟨(R u74 Z508 74),(R (R Z4900 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7474 u46 46) u110 110),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2574,Z3591⟩,⟨⟨Z735,Z5192,Z735,Z735⟩,⟨Z1531,(R (R (R (R Z7833 u46 46) u52 52) u110 110) u116 116),Z1531,Z1531⟩,Z2850,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨Z931,Z5850,Z931,Z931⟩,Z1658,(R u57 Z3117 57),(R Z4588 u36 36)⟩⟩,⟨⟨⟨Z187,(R (R Z4809 u8 8) u72 72),Z187,Z187⟩,⟨Z1167,(R (R Z7114 u52 52) u116 116),Z1167,Z1167⟩,(R u101 Z2313 101),Z3312⟩,⟨⟨Z560,(R Z5014 u36 36),Z560,Z560⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7525 u46 46) u110 110),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R (R Z2644 u99 99) u116 116) u123 123),Z3651⟩,⟨⟨Z770,Z5382,Z770,Z770⟩,Z1551,(R u104 Z2888 104),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z982 91),(R (R Z6800 u46 46) u110 110),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u104 Z1857 104),Z3180,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4757 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1039 u116 116),(R (R Z6895 u46 46) u110 110),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 Z1999 101),Z3257⟩,⟨⟨(R Z322 u8 8),(R (R Z4856 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1202,Z7333,Z1202,Z1202⟩,Z2421,Z3384⟩,⟨⟨Z657,Z5096,Z657,Z657⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7673 u46 46) u110 110),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2768,Z3823⟩,⟨⟨Z816,(R Z5714 u36 36),Z816,Z816⟩,(R u91 Z1598 91),Z2946,Z4364⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4776 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1109,(R (R Z6976 u46 46) u110 110),Z1109,Z1109⟩,(R u121 Z2106 121),Z3274⟩,⟨⟨(R u74 Z489 74),(R (R Z4878 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1234,Z7396,Z1234,Z1234⟩,(R (R Z2484 u108 108) u110 110),Z3546⟩,⟨⟨(R u74 Z702 74),Z5165,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1509,(R (R Z7728 u52 52) u116 116),Z1509,Z1509⟩,Z2813,Z3873⟩,⟨⟨Z896,(R Z5771 u36 36),Z896,Z896⟩,Z1644,(R u121 Z2980 121),Z4532⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4795 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1131 85),(R (R Z7027 u52 52) u116 116),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u44 Z2226 44),Z3299⟩,⟨⟨(R u27 Z518 27),Z4939,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u74 Z1350 74),(R (R Z7483 u52 52) u116 116),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2586,Z3614⟩,⟨⟨Z751,Z5221,Z751,Z751⟩,⟨Z1536,(R (R (R (R Z7837 u46 46) u52 52) u110 110) u116 116),Z1536,Z1536⟩,Z2855,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z935,Z5870,Z935,Z935⟩,Z1712,(R u121 Z3137 121),Z4616⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4814 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1177 85),Z7136,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z2322 101),Z3316⟩,⟨⟨(R u74 Z592 74),Z5022,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z7553 u46 46) u52 52) u110 110) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 Z2703 37),Z3729⟩,⟨⟨Z774,Z5390,Z774,Z774⟩,(R u27 Z1558 27),(R u104 Z2895 104),Z4108⟩,⟨⟨Z995,(R (R Z6825 u52 52) u116 116),Z995,Z995⟩,(R u101 Z1895 101),Z3195,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4761 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1072 85),(R (R Z6940 u46 46) u110 110),(R u85 Z1072 85),(R u85 Z1072 85)⟩,(R u104 Z2045 104),(R Z3262 u123 123)⟩,⟨⟨Z343,(R (R (R Z4862 u8 8) u36 36) u72 72),Z343,Z343⟩,⟨Z1210,(R (R Z7347 u46 46) u110 110),Z1210,Z1210⟩,Z2431,Z3390⟩,⟨⟨(R Z668 u69 69),Z5101,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1476,(R (R Z7678 u52 52) u116 116),Z1476,Z1476⟩,Z2780,Z3830⟩,⟨⟨(R Z825 u72 72),Z5737,(R Z825 u72 72),(R Z825 u72 72)⟩,Z1622,(R u57 Z2950 57),Z4436⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4782 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z6982,Z1113,Z1113⟩,(R u44 Z2119 44),Z3278⟩,⟨⟨(R u74 Z497 74),(R (R Z4883 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1242,(R (R Z7428 u46 46) u110 110),Z1242,Z1242⟩,(R u121 Z2523 121),Z3564⟩,⟨⟨Z711,Z5176,Z711,Z711⟩,⟨Z1516,(R (R Z7756 u46 46) u110 110),Z1516,Z1516⟩,Z2830,Z3880⟩,⟨⟨Z914,Z5789,Z914,Z914⟩,Z1650,(R (R (R Z3099 u108 108) u116 116) u123 123),Z4552⟩⟩,⟨⟨⟨Z141,(R (R Z4799 u8 8) u72 72),Z141,Z141⟩,⟨Z1137,(R (R Z7033 u52 52) u116 116),Z1137,Z1137⟩,(R u44 Z2233 44),Z3303⟩,⟨⟨(R u91 Z544 91),Z4945,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1371 27),Z7502,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R Z2590 u116 116),Z3632⟩,⟨⟨Z755,Z5355,Z755,Z755⟩,⟨Z1540,(R (R Z7841 u46 46) u110 110),Z1540,Z1540⟩,Z2859,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z6730,(R u91 Z964 91),(R u91 Z964 91)⟩,Z1752,(R u121 Z3144 121),Z4652⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4827 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,(R (R Z7167 u52 52) u116 116),Z1182,Z1182⟩,Z2389,Z3351⟩,⟨⟨(R u74 Z603 74),Z5039,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1403 27),(R (R Z7557 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨Z778,Z5400,Z778,Z778⟩,(R u27 Z1566 27),(R u104 Z2905 104),Z4164⟩,⟨⟨(R Z1013 u52 52),Z6846,(R Z1013 u52 52),(R Z1013 u52 52)⟩,(R u101 Z1901 101),(R Z3207 u110 110),Z4728⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4766 u8 8) u72 72),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6948,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u104 (R (R Z2060 u72 72) u102 102) 104),Z3266⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1219,(R (R Z7383 u46 46) u110 110),Z1219,Z1219⟩,Z2435,Z3470⟩,⟨⟨Z673,Z5129,Z673,Z673⟩,⟨(R u85 Z1487 85),(R (R Z7684 u52 52) u116 116),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2794,Z3854⟩,⟨⟨Z830,Z5750,Z830,Z830⟩,Z1629,(R u57 Z2954 57),Z4460⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4786 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1123 85),Z6996,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R (R Z2164 u108 108) u110 110),Z3282⟩,⟨⟨(R u74 Z501 74),(R (R Z4888 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1252 u72 72),(R (R Z7440 u52 52) u116 116),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2558,Z3574⟩,⟨⟨Z726,Z5182,Z726,Z726⟩,⟨Z1527,Z7762,Z1527,Z1527⟩,Z2839,Z3886⟩,⟨⟨Z924,Z5822,Z924,Z924⟩,Z1654,(R (R (R Z3103 u108 108) u116 116) u123 123),(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4804 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1141,Z7081,Z1141,Z1141⟩,(R u44 Z2242 44),Z3308⟩,⟨⟨(R u91 Z554 91),Z4957,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),Z7512,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2594,Z3642⟩,⟨⟨Z764,Z5372,Z764,Z764⟩,⟨Z1546,Z7848,Z1546,Z1546⟩,Z2874,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R Z6775 u52 52) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z1763 u102 102),Z3158,Z4672⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4846 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1187 85),(R (R Z7301 u46 46) u110 110),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2404,Z3359⟩,⟨⟨Z618,Z5072,Z618,Z618⟩,⟨(R u91 Z1424 91),Z7565,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2738 101),Z3784⟩,⟨⟨(R Z801 u8 8),Z5473,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u91 Z1584 91),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4276 u36 36)⟩,⟨⟨Z1021,(R (R Z6871 u46 46) u110 110),Z1021,Z1021⟩,(R u37 (R u35 Z1971 35) 37),Z3211,(R (R Z4742 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4752 u8 8) u72 72),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1036,(R (R Z6879 u52 52) u116 116),Z1036,Z1036⟩,(R u104 (R u101 Z1987 101) 104),Z3245⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4851 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1194,(R (R Z7316 u52 52) u116 116),Z1194,Z1194⟩,Z2416,Z3378⟩,⟨⟨Z647,(R Z5092 u36 36),Z647,Z647⟩,⟨(R u91 Z1429 91),Z7647,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2753,Z3813⟩,⟨⟨Z810,Z5493,Z810,Z810⟩,(R u91 Z1592 91),(R u121 Z2940 121),Z4328⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4773 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,Z6958,Z1106,Z1106⟩,(R u121 Z2096 121),Z3271⟩,⟨⟨(R u65 Z443 65),(R (R Z4874 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1228,(R (R Z7392 u52 52) u116 116),Z1228,Z1228⟩,(R u104 Z2470 104),Z3512⟩,⟨⟨(R u74 Z698 74),(R Z5155 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1502,(R (R Z7721 u46 46) u110 110),Z1502,Z1502⟩,(R Z2805 u102 102),Z3862⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5764 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1641,(R u121 Z2977 121),(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z4791 u8 8) u72 72),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 Z1128 85),(R (R Z7024 u46 46) u110 110),(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R (R (R Z2220 u99 99) u108 108) u123 123),Z3295⟩,⟨⟨(R u74 Z509 74),(R (R Z4901 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1344,(R (R (R (R Z7475 u46 46) u52 52) u110 110) u116 116),Z1344,Z1344⟩,Z2577,Z3596⟩,⟨⟨Z737,Z5199,Z737,Z737⟩,⟨Z1533,(R (R Z7834 u46 46) u110 110),Z1533,Z1533⟩,Z2852,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z932,Z5851,Z932,Z932⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z3118 57),Z4592⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4810 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1170 u21 21),(R (R Z7122 u46 46) u110 110),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u101 Z2316 101),Z3313⟩,⟨⟨Z565,(R Z5018 u36 36),Z565,Z565⟩,⟨Z1394,Z7528,Z1394,Z1394⟩,(R (R (R Z2645 u99 99) u116 116) u123 123),Z3661⟩,⟨⟨Z771,Z5383,Z771,Z771⟩,Z1552,Z2889,Z4088⟩,⟨⟨Z985,(R (R Z6802 u52 52) u116 116),Z985,Z985⟩,(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z3181 u46 46),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u116 116),(R (R Z6897 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 Z2000 101),(R Z3258 u123 123)⟩,⟨⟨(R Z323 u8 8),(R (R Z4857 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1205,(R (R Z7337 u46 46) u110 110),Z1205,Z1205⟩,Z2424,Z3385⟩,⟨⟨Z660,Z5098,Z660,Z660⟩,⟨(R Z1470 u25 25),(R (R (R (R Z7674 u46 46) u52 52) u110 110) u116 116),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2771,Z3824⟩,⟨⟨Z819,Z5734,Z819,Z819⟩,Z1606,(R u57 Z2947 57),Z4408⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4777 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,Z6977,Z1110,Z1110⟩,(R u121 Z2109 121),Z3275⟩,⟨⟨(R u74 Z492 74),(R (R Z4879 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1236,Z7400,Z1236,Z1236⟩,(R u57 Z2490 57),Z3547⟩,⟨⟨(R u74 Z703 74),Z5171,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1510,(R (R Z7729 u52 52) u116 116),Z1510,Z1510⟩,Z2815,Z3874⟩,⟨⟨Z898,(R Z5772 u36 36),Z898,Z898⟩,Z1646,(R u121 Z2981 121),Z4540⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4796 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,Z7030,Z1132,Z1132⟩,(R u44 Z2227 44),Z3300⟩,⟨⟨(R u27 Z522 27),Z4940,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1351,(R (R Z7484 u52 52) u116 116),Z1351,Z1351⟩,Z2587,Z3615⟩,⟨⟨Z752,Z5282,Z752,Z752⟩,⟨Z1537,(R (R (R (R Z7838 u46 46) u52 52) u110 110) u116 116),Z1537,Z1537⟩,Z2856,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z5871,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R Z1734 u33 33) u36 36) u38 38),(R u121 Z3138 121),Z4624⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4815 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1178 85),(R (R (R (R Z7159 u46 46) u52 52) u110 110) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R Z2325 u110 110),Z3321⟩,⟨⟨(R u74 Z593 74),Z5026,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1399 27),(R (R Z7554 u46 46) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u37 Z2708 37),Z3752⟩,⟨⟨Z775,Z5393,Z775,Z775⟩,(R u27 Z1559 27),(R u104 Z2899 104),Z4112⟩,⟨⟨Z1001,(R (R Z6833 u46 46) u110 110),Z1001,Z1001⟩,(R u101 Z1896 101),Z3199,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4762 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1077 85),(R (R Z6942 u52 52) u116 116),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u104 Z2054 104),(R Z3263 u123 123)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1212,(R (R Z7356 u46 46) u110 110),Z1212,Z1212⟩,Z2432,Z3441⟩,⟨⟨(R Z669 u69 69),Z5103,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1481 85),Z7679,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2783,Z3833⟩,⟨⟨(R Z827 u72 72),Z5747,(R Z827 u72 72),(R Z827 u72 72)⟩,Z1626,(R u57 Z2951 57),Z4444⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4783 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z6986 u46 46) u110 110),Z1114,Z1114⟩,(R u44 Z2131 44),Z3279⟩,⟨⟨(R u74 Z498 74),(R (R Z4885 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1248 u72 72),(R (R Z7430 u52 52) u116 116),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u121 Z2529 121),Z3566⟩,⟨⟨(R u74 Z714 74),Z5177,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1519,(R (R Z7757 u46 46) u110 110),Z1519,Z1519⟩,Z2834,Z3881⟩,⟨⟨Z918,Z5793,Z918,Z918⟩,Z1651,(R (R Z3100 u116 116) u123 123),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4801 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1138,(R (R Z7062 u46 46) u110 110),Z1138,Z1138⟩,(R u44 Z2235 44),Z3304⟩,⟨⟨(R u91 Z546 91),Z4948,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7506 u46 46) u110 110),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2591 u116 116),Z3633⟩,⟨⟨Z758,(R Z5363 u36 36),Z758,Z758⟩,⟨Z1541,(R (R Z7843 u52 52) u116 116),Z1541,Z1541⟩,Z2861,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R Z6742 u46 46) u110 110),(R u91 Z967 91),(R u91 Z967 91)⟩,Z1753,(R u121 Z3149 121),Z4660⟩⟩,⟨⟨⟨Z247,(R (R Z4840 u8 8) u72 72),Z247,Z247⟩,⟨Z1183,(R (R Z7168 u52 52) u116 116),Z1183,Z1183⟩,Z2392,Z3352⟩,⟨⟨(R u74 Z605 74),Z5065,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1421 91),Z7558,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2732 101),Z3757⟩,⟨⟨Z783,Z5401,Z783,Z783⟩,(R u27 Z1570 27),(R Z2907 u116 116),Z4168⟩,⟨⟨(R Z1014 u52 52),Z6847,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z3208 u110 110),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4767 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6949,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u104 (R (R Z2061 u72 72) u102 102) 104),Z3267⟩,⟨⟨(R Z352 u69 69),(R (R Z4868 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1224 u8 8),(R (R (R (R Z7384 u46 46) u52 52) u110 110) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u44 Z2441 44),Z3472⟩,⟨⟨Z674,Z5131,Z674,Z674⟩,⟨(R u85 Z1493 85),(R (R Z7691 u46 46) u110 110),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R Z2800 u102 102),Z3858⟩,⟨⟨(R u65 Z859 65),Z5751,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1634,(R u121 Z2973 121),Z4468⟩⟩,⟨⟨⟨Z88,(R (R Z4787 u8 8) u72 72),Z88,Z88⟩,⟨(R u85 Z1124 85),(R (R Z6997 u52 52) u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2170,Z3283⟩,⟨⟨(R u74 Z504 74),(R (R Z4891 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1253 u72 72),(R (R Z7447 u46 46) u110 110),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2560,Z3575⟩,⟨⟨Z728,Z5188,Z728,Z728⟩,⟨Z1528,(R (R Z7763 u52 52) u116 116),Z1528,Z1528⟩,Z2840,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z927,Z5847,Z927,Z927⟩,Z1655,Z3105,(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4805 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1147,(R (R Z7089 u46 46) u110 110),Z1147,Z1147⟩,(R u44 (R Z2245 u36 36) 44),Z3309⟩,⟨⟨(R u91 Z555 91),Z4958,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R (R Z7516 u46 46) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2616 u52 52) u59 59),Z3644⟩,⟨⟨Z765,(R Z5379 u36 36),Z765,Z765⟩,⟨Z1547,(R (R Z7849 u52 52) u116 116),Z1547,Z1547⟩,(R (R Z2880 u40 40) u52 52),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R Z6787 u46 46) u110 110),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R u35 (R Z1787 u33 33) 35) u36 36),Z3160,Z4676⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4847 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1188 85),Z7308,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2411,Z3372⟩,⟨⟨Z621,Z5082,Z621,Z621⟩,⟨(R u91 Z1425 91),Z7633,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2740 101),Z3786⟩,⟨⟨(R Z802 u8 8),Z5478,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u91 Z1585 91),(R u121 Z2931 121),Z4288⟩,⟨⟨Z1026,(R (R Z6872 u46 46) u110 110),Z1026,Z1026⟩,(R u37 Z1972 37),Z3219,(R (R Z4743 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20508 ok20508)
