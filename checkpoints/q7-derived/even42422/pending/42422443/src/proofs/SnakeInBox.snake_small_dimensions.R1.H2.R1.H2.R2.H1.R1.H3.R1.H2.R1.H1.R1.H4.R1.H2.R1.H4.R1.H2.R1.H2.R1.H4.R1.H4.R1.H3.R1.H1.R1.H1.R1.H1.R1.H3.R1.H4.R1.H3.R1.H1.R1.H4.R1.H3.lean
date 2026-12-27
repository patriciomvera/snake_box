import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s10321 : Store4 := (node (node (node (node (node (lf 57349) (lf 2072764) (lf 7305631313796454940698) (lf 57349)) (node (lf 120407194837147) (lf 3244383) (lf 120407194837147) (lf 120407194837147)) (node (lf 59927477723149) (lf 135799215882254) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181903) (lf 999873891315466248) (lf 5302181903) (lf 5302181903))) (node (node (lf 9597689991) (lf 3195149) (lf 87968312492064) (lf 9597689991)) (node (lf 103914654638235) (lf 3187075) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466531) (lf 12013535280) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 720652909414711308) (lf 16846151899) (lf 16846151899))) (node (node (lf 1206988891270258692) (lf 3277089) (lf 122053173428260) (lf 1206988891270258692)) (node (lf 8191210140627843104918) (lf 1425454) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 630578723212591112) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967038111) (lf 8191246158425383026700) (lf 14967038111) (lf 14967038111))) (node (node (lf 98966516727954) (lf 3211591) (lf 999902478617788476) (lf 98966516727954)) (node (lf 1342130966965354530) (lf 891811141637423112) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 70922862567457) (lf 8191075019440519381000) (lf 70922862567457) (lf 70922862567457)) (node (lf 2056371) (lf 78068547092494) (lf 2056371) (lf 2056371)))) (node (node (node (lf 286727) (lf 1148555360443547838) (lf 999883785980215322) (lf 286727)) (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1433647) (lf 999897533902471194) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 74775381508104) (lf 1761367) (lf 1761367))) (node (node (lf 11208351879) (lf 3162383) (lf 87968312590368) (lf 11208351879)) (node (lf 12684861581) (lf 3309953) (lf 12684861581) (lf 12684861581)) (node (lf 1564857) (lf 135802974486598) (lf 1564857) (lf 1564857)) (node (lf 8389353501) (lf 76969035464716) (lf 8389353501) (lf 8389353501))) (node (node (lf 1171471) (lf 3326251) (lf 103361341259824) (lf 1171471)) (node (lf 1297071879269629980) (lf 2064508) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 139100906021021) (lf 639585921125171208) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 76973196804108) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 3162443) (lf 108859034009670) (lf 1253401)) (node (lf 3288702989) (lf 806229005090111500) (lf 3288702989) (lf 3288702989)) (node (lf 106115490054304) (lf 74770012209160) (lf 106115490054304) (lf 106115490054304)) (node (lf 16980599019) (lf 78072573722638) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10872832134) (lf 3162371) (lf 846761399723458586) (lf 10872832134)) (node (lf 33537319477275) (lf 3309933) (lf 33537319477275) (lf 33537319477275)) (node (lf 7449468943) (lf 135800424333344) (lf 7449468943) (lf 7449468943)) (node (lf 712729) (lf 639588120148426764) (lf 712729) (lf 712729))) (node (node (lf 1188963496369373188) (lf 3326223) (lf 87969521057824) (lf 1188963496369373188)) (node (lf 52229017165839) (lf 94568603549726) (lf 52229017165839) (lf 52229017165839)) (node (lf 1466519) (lf 12013535342) (lf 1466519) (lf 1466519)) (node (lf 191323345469468) (lf 76973196214284) (lf 191323345469468) (lf 191323345469468))) (node (node (lf 1216014783430770703) (lf 3359031) (lf 122053039210544) (lf 1216014783430770703)) (node (lf 6644080675) (lf 138548935098396) (lf 6644080675) (lf 6644080675)) (node (lf 12953575583) (lf 693629112627183624) (lf 12953575583) (lf 12953575583)) (node (lf 2048235) (lf 693632411162066958) (lf 2048235) (lf 2048235))) (node (node (lf 88520954929289) (lf 3342667) (lf 8590835820) (lf 88520954929289)) (node (lf 7315234829) (lf 999897532962947084) (lf 7315234829) (lf 7315234829)) (node (lf 1630342) (lf 999873890375565320) (lf 1630342) (lf 1630342)) (node (lf 17114816699) (lf 846754802653691918) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 84670986174490) (lf 1006706695)) (node (lf 2214830093) (lf 3285391) (lf 2214830093) (lf 2214830093)) (node (lf 104465350049934) (lf 135804584968240) (lf 104465350049934) (lf 104465350049934)) (node (lf 745555) (lf 693631311650439180) (lf 745555) (lf 745555))) (node (node (lf 1155085) (lf 3293467) (lf 8590327844) (lf 1155085)) (node (lf 122606352326799) (lf 95669054717996) (lf 122606352326799) (lf 122606352326799)) (node (lf 9076653869361316282518) (lf 7305541231908302716936) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913148743045081579550) (lf 76973062094860) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 11678236815) (lf 3375425) (lf 8590819376) (lf 11678236815)) (node (lf 3959808045) (lf 806229004821676040) (lf 3959808045) (lf 3959808045)) (node (lf 17114325167) (lf 693629117995892744) (lf 17114325167) (lf 17114325167)) (node (lf 1639378441399517228) (lf 6936696425724523053070) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 828750302635278472) (lf 3277149) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 59926672416781) (lf 98415686975500) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925339) (lf 846751503984590856) (lf 1925339) (lf 1925339)) (node (lf 8658067517) (lf 78072708431886) (lf 8658067517) (lf 8658067517))))) (node (node (node (node (lf 155653) (lf 70927023726687) (lf 720660610022637594) (lf 155653)) (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1540269) (lf 98415821045774) (lf 1540269) (lf 1540269)) (node (lf 7449862223) (lf 999873891449683976) (lf 7449862223) (lf 7449862223))) (node (node (lf 11208302727) (lf 3260685) (lf 891800691847594016) (lf 11208302727)) (node (lf 10537361549) (lf 3219847) (lf 10537361549) (lf 10537361549)) (node (lf 1466515) (lf 16576938032) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 720652913441243148) (lf 14967070875) (lf 14967070875))) (node (node (lf 11544002701) (lf 3162411) (lf 122054381387812) (lf 11544002701)) (node (lf 8191210140627843104910) (lf 139649654702126) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001394393243) (lf 5903597689503081414664) (lf 138001394393243) (lf 138001394393243)) (node (lf 1144036915530088606) (lf 891789699281633292) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 2080563219) (lf 3227975) (lf 103361475870780) (lf 2080563219)) (node (lf 1417261) (lf 999897532694511624) (lf 1417261) (lf 1417261)) (node (lf 70922862469153) (lf 720650714417987592) (lf 70922862469153) (lf 70922862469153)) (node (lf 16779231410) (lf 78072573624334) (lf 16779231410) (lf 16779231410)))) (node (node (node (lf 286739) (lf 140204243140798) (lf 84669643489306) (lf 286739)) (node (lf 981886983952621714) (lf 3178861) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3288719375) (lf 98416626352154) (lf 3288719375) (lf 3288719375)) (node (lf 6376054855) (lf 74775381524488) (lf 6376054855) (lf 6376054855))) (node (node (lf 13355835527) (lf 3211535) (lf 87969520549920) (lf 13355835527)) (node (lf 1302559) (lf 1245208) (lf 1302559) (lf 1302559)) (node (lf 1515687) (lf 122057804054622) (lf 1515687) (lf 1515687)) (node (lf 23354900570) (lf 891789696731217932) (lf 23354900570) (lf 23354900570))) (node (node (lf 1215997190170861574) (lf 3178801) (lf 103362683437104) (lf 1215997190170861574)) (node (lf 1297071879269613592) (lf 2080894) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 106115557073053) (lf 639585921259388936) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449976939) (lf 76974404763660) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143619768329) (lf 3195211) (lf 108860241985606) (lf 18143619768329)) (node (lf 7315267629) (lf 1112473779751305228) (lf 7315267629) (lf 7315267629)) (node (lf 1468220762757849094) (lf 999873890375467016) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16980599003) (lf 78072707940366) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 872488965) (lf 3318163) (lf 891797395997245466) (lf 872488965)) (node (lf 2214830107) (lf 3342701) (lf 2214830107) (lf 2214830107)) (node (lf 12752117926) (lf 12012879908) (lf 12752117926) (lf 12752117926)) (node (lf 23086153752) (lf 639588120282644492) (lf 23086153752) (lf 23086153752))) (node (node (lf 10201669766) (lf 3162395) (lf 122052099309604) (lf 10201669766)) (node (lf 52228882915343) (lf 95668115193886) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564839) (lf 5682227753418909384712) (lf 1564839) (lf 1564839)) (node (lf 23354900508) (lf 76974404173836) (lf 23354900508) (lf 23354900508))) (node (node (lf 9961593105864873598982) (lf 3424567) (lf 122053173428272) (lf 9961593105864873598982)) (node (lf 11745419427) (lf 9297942734051098345516) (lf 11745419427) (lf 11745419427)) (node (lf 12819325103) (lf 6936669400828223897608) (lf 12819325103) (lf 12819325103)) (node (lf 200119438647402) (lf 693632415322816526) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 10805780617) (lf 3277145) (lf 10805780617) (lf 10805780617)) (node (lf 26941055082509) (lf 98415686811660) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 74774038839304) (lf 745551) (lf 745551)) (node (lf 8389615725) (lf 846754803861651470) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 87964151742496) (lf 1543577607)) (node (lf 4093911069) (lf 3391859) (lf 4093911069) (lf 4093911069)) (node (lf 4362477613) (lf 12013371440) (lf 4362477613) (lf 4362477613)) (node (lf 1007707) (lf 693631315676971020) (lf 1007707) (lf 1007707))) (node (node (lf 147336437276676) (lf 3326235) (lf 103361341259812) (lf 147336437276676)) (node (lf 122606218076303) (lf 138550008840236) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526453) (lf 8190984947447971807240) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357382577569822) (lf 76973196312588) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 95668115988614) (lf 3408193) (lf 8590835760) (lf 95668115988614)) (node (lf 7181033517) (lf 806232303356608520) (lf 7181033517) (lf 7181033517)) (node (lf 1581121) (lf 720650710391455752) (lf 1581121) (lf 1581121)) (node (lf 200119438647340) (lf 720654012952870926) (lf 200119438647340) (lf 200119438647340))) (node (node (lf 10404368998033204142098) (lf 3293533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538124849165) (lf 806232303759261710) (lf 33538124849165) (lf 33538124849165)) (node (lf 1917146) (lf 846751504118808584) (lf 1917146) (lf 1917146)) (node (lf 8389566573) (lf 78073916407822) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 286725) (lf 140204511772894) (lf 720660610156855322) (lf 286725)) (node (lf 981871590655615122) (lf 3293535) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1417356) (lf 135799216390158) (lf 1417356) (lf 1417356)) (node (lf 6375989263) (lf 999873892657643528) (lf 6375989263) (lf 6375989263))) (node (node (lf 13355786375) (lf 3293453) (lf 999887084515098656) (lf 13355786375)) (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (node (lf 170428463464470) (lf 108863664521286) (lf 170428463464470) (lf 170428463464470)) (node (lf 16846119067) (lf 720652913575460876) (lf 16846119067) (lf 16846119067))) (node (node (lf 1278093) (lf 3195179) (lf 7382859812) (lf 1278093)) (node (lf 1318945) (lf 138551351017536) (lf 1318945) (lf 1318945)) (node (lf 95509714830349899919622172) (lf 639585917098639368) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1826977) (lf 999876090338721804) (lf 1826977) (lf 1826977))) (node (node (lf 10671562903) (lf 3260743) (lf 103362683846716) (lf 10671562903)) (node (lf 3288703013) (lf 98415418376200) (lf 3288703013) (lf 3288703013)) (node (lf 11806492703664705601584) (lf 720650714552205320) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 2089207) (lf 78073915801614) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1161947396767268868) (lf 8658083965) (lf 84669777707034) (lf 1161947396767268868)) (node (lf 1286173) (lf 3195245) (lf 1286173) (lf 1286173)) (node (lf 7449485359) (lf 135800423841824) (lf 7449485359) (lf 7449485359)) (node (lf 135254830145686) (lf 639588115316588556) (lf 135254830145686) (lf 135254830145686))) (node (node (lf 13355901063) (lf 3244303) (lf 846764698124124192) (lf 13355901063)) (node (lf 18144022454287) (lf 86871887822876) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564851) (lf 12013387884) (lf 1564851) (lf 1564851)) (node (lf 23354621980) (lf 999876089398722572) (lf 23354621980) (lf 23354621980))) (node (node (lf 1216014782356905990) (lf 3309873) (lf 108858899480624) (lf 1216014782356905990)) (node (lf 864779649745649816) (lf 139652339056726) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472861) (lf 5903651732698609958920) (lf 139101174472861) (lf 139101174472861)) (node (lf 893035) (lf 76974404780044) (lf 893035) (lf 893035))) (node (node (lf 2214797321) (lf 3244363) (lf 122053173543006) (lf 2214797321)) (node (lf 3020201997) (lf 98415686320140) (lf 3020201997) (lf 3020201997)) (node (lf 1753287) (lf 74774038741000) (lf 1753287) (lf 1753287)) (node (lf 17114816747) (lf 78073915899918) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 999883787054333978) (lf 2483101701)) (node (lf 1946378253) (lf 3162479) (lf 1946378253) (lf 1946378253)) (node (lf 11745411214) (lf 16576282660) (lf 11745411214) (lf 11745411214)) (node (lf 1794139) (lf 639588121490604044) (lf 1794139) (lf 1794139))) (node (node (lf 1122438) (lf 3195163) (lf 7248150564) (lf 1122438)) (node (lf 88521357615247) (lf 102265185058846) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564823) (lf 5903588682303826657288) (lf 1564823) (lf 1564823)) (node (lf 1826911) (lf 891789696731316236) (lf 1826911) (lf 1826911))) (node (node (lf 10604372102) (lf 3277117) (lf 122054381387824) (lf 10604372102)) (node (lf 11745419399) (lf 806222407751811080) (lf 11745419399) (lf 11745419399)) (node (lf 17114325179) (lf 693629116653715464) (lf 17114325179) (lf 17114325179)) (node (lf 200118431989804) (lf 720654008121032718) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 12416458905) (lf 3178845) (lf 12416458905) (lf 12416458905)) (node (lf 59926672416805) (lf 135799082156044) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 74774173057032) (lf 876635) (lf 876635)) (node (lf 8658067565) (lf 891790800135438350) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 846764694902702112) (lf 4764803079)) (node (lf 4093878285) (lf 3252619) (lf 4093878285) (lf 4093878285)) (node (lf 1369129474381430828) (lf 12013387824) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 745499) (lf 693631315811188748) (lf 745499) (lf 745499))) (node (node (lf 147337511018500) (lf 3178785) (lf 103362683437092) (lf 147337511018500)) (node (lf 7010483411371519295630) (lf 139649520484396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1531963) (lf 630578721870413832) (lf 1531963) (lf 1531963)) (node (lf 12913288357382309134366) (lf 76974404272140) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1269907) (lf 3440961) (lf 891816087560699964) (lf 1269907)) (node (lf 1342130966160048162) (lf 98415417884680) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 35738221944865) (lf 6936696422425988169736) (lf 35738221944865) (lf 35738221944865)) (node (lf 13503584176538449985582) (lf 720654013087088654) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10404369013426501156891) (lf 3342685) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 59927477723173) (lf 1112477078420455438) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 846751505326768136) (lf 6375989319) (lf 6375989319)) (node (lf 8389500989) (lf 720660605190799386) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 155655) (lf 140204511772862) (lf 84665616859162) (lf 155655)) (node (lf 981886983952629915) (lf 3318163) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12617883788) (lf 78073915924494) (lf 12617883788) (lf 12617883788)) (node (lf 7449731087) (lf 74774173548552) (lf 7449731087) (lf 7449731087))) (node (node (lf 10134610055) (lf 3326221) (lf 87968178372640) (lf 10134610055)) (node (lf 10805813389) (lf 3383707) (lf 10805813389) (lf 10805813389)) (node (lf 1515699) (lf 108863664537670) (lf 1515699) (lf 1515699)) (node (lf 137453853434010) (lf 720652914783420428) (lf 137453853434010) (lf 137453853434010))) (node (node (lf 1409165) (lf 3309867) (lf 8590819364) (lf 1409165)) (node (lf 1297054836638056472) (lf 1753174) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 106115557187741) (lf 6936615357632695353352) (lf 106115557187741) (lf 106115557187741)) (node (lf 1818784) (lf 999876091680899084) (lf 1818784) (lf 1818784))) (node (node (lf 14429708439) (lf 3342663) (lf 999907976310145094) (lf 14429708439)) (node (lf 4094042157) (lf 98415418392584) (lf 4094042157) (lf 4094042157)) (node (lf 106115624304800) (lf 720650715760164872) (lf 106115624304800) (lf 106115624304800)) (node (lf 2023639) (lf 891790796242944014) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1204359) (lf 1729453183866994752) (lf 84670985666586) (lf 1204359)) (node (lf 18143888236557) (lf 3260781) (lf 18143888236557) (lf 18143888236557)) (node (lf 61026184060943) (lf 98417028988960) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553853078) (lf 639588116121894924) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 1122313) (lf 3260687) (lf 87968313081888) (lf 1122313)) (node (lf 52229017165851) (lf 95667980976156) (lf 52229017165851) (lf 52229017165851)) (node (lf 1466535) (lf 12013535340) (lf 1466535) (lf 1466535)) (node (lf 191323345469468) (lf 76973061996556) (lf 191323345469468) (lf 191323345469468))) (node (node (lf 1216014783430647814) (lf 3326257) (lf 108860241657904) (lf 1216014783430647814)) (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 693629111821877256) (lf 4362592287) (lf 4362592287)) (node (lf 909419) (lf 5903651735997144842254) (lf 909419) (lf 909419))) (node (node (lf 10268893321) (lf 3260747) (lf 122054381518942) (lf 10268893321)) (node (lf 7315234853) (lf 891811141905858572) (lf 7315234853) (lf 7315234853)) (node (lf 14362927238) (lf 74775380918280) (lf 14362927238) (lf 14362927238)) (node (lf 17114816731) (lf 846754802519474190) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 84669778198554) (lf 2483134469)) (node (lf 4093878299) (lf 3211631) (lf 4093878299) (lf 4093878299)) (node (lf 12752117902) (lf 12013371428) (lf 12752117902) (lf 12752117902)) (node (lf 778331) (lf 5903651734897633214476) (lf 778331) (lf 778331))) (node (node (lf 1245321) (lf 3277083) (lf 7382368292) (lf 1245321)) (node (lf 105014166282395) (lf 105563719991326) (lf 105014166282395) (lf 105014166282395)) (node (lf 1368215) (lf 630578717843881992) (lf 1368215) (lf 1368215)) (node (lf 12913288357382577635406) (lf 999876089398820876) (lf 12913288357382577635406) (lf 12913288357382577635406))) (node (node (lf 11678113926) (lf 3350935) (lf 7382859824) (lf 11678113926)) (node (lf 3288637449) (lf 1112467182413004808) (lf 3288637449) (lf 3288637449)) (node (lf 12819226783) (lf 693629116787933192) (lf 12819226783) (lf 12819226783)) (node (lf 1639378441399517228) (lf 720654008926339086) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 101715631349897) (lf 3195229) (lf 101715631349897) (lf 101715631349897)) (node (lf 59927477755949) (lf 98415686828044) (lf 59927477755949) (lf 59927477755949)) (node (lf 181426532859982) (lf 74775381016584) (lf 181426532859982) (lf 181426532859982)) (node (lf 70926889492541) (lf 999877191192526862) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 87968178274336) (lf 4764852231)) (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (node (lf 1532083) (lf 16576790576) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 720652908609404940) (lf 6376087579) (lf 6376087579))) (node (node (lf 147337511141389) (lf 3211553) (lf 108860241657892) (lf 147337511141389)) (node (lf 8191075032088930599054) (lf 105564793733166) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094124059) (lf 630578722004631560) (lf 4094124059) (lf 4094124059)) (node (lf 14967070879) (lf 846753703007846412) (lf 14967070879) (lf 14967070879))) (node (node (lf 1286297) (lf 3162439) (lf 891816087694917692) (lf 1286297)) (node (lf 1342130966965370924) (lf 135798813229064) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 70922862567473) (lf 7305631303900850290696) (lf 70922862567473) (lf 70922862567473)) (node (lf 13651140117477859147826) (lf 720654014295048206) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10404369013426366930962) (lf 3211615) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 59926403915789) (lf 98415820537870) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 891787500392595464) (lf 7449731143) (lf 7449731143)) (node (lf 2072826) (lf 720660605996105754) (lf 2072826) (lf 2072826))))))
set_option maxRecDepth 524288 in
private def p10321 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32a108c1cb02fe08420afc1cb02fe094a0a2c15f0289075e0e581d68a670914273450980061422044c0a5011114c60e680ef0981054e0a98112893f024424f44fb8522120227bc0f7090912060758480835b06740d640cb819609440d941f7839613da0a2c0f703ee05140eb41ad812606b20dcc0af033e06e20c6c1a30319124614c849109f509ae135828a8a5f067404a81ae8117016c007808a8a5b0264264452b81760152294c1a503c507760c181dc8a1704042854237812608da119c09304650a9e04a82a688ff03a423f429d83020a72293c163023914960fa81cb02ed10f60508141016e020a1d5c02107550fce01283aa86fb10f41f9837c8897028c253443d8896035c21e4523844a0a440ea4521803a13420b9c0b1030a065c0b9418d80ba022a026c185009900b6016818c89bb065c26e446581e601021f9c51f08ca112c1f9810f022a0b0228fc0210069147602e808289a305f4268406580ca02f228dc0ef0745082e0ac820a8a1f024c02542a7833a143c153803e82e705cc0dc428984620a22125c24b0239083e0af81f9041d146604c803e842b033c2414171805605c200dc01b042914060c285008a2f02a4022451581460112289c15d0136127206fc1cf01bd01ce0398036896f00940b84173851208c40264051802e12da025c0ad019208fc11e823508f201440258173000e01ea288c0a5094d143e04a807a8a1b09e401f450b83fa072c0f54509833a024c03d410981560422283c0f90079131e0d784c704f913f627e80408a0b0264281c4fd007d04d6015816e825304d4094807888ef006400984768a0302cc23e40fb81f60102114c0190452013a0c6c18d02d900b6016817089ff03e40eb429f853e01ea27ec279035912460ab81128377080c0dd41eb89220102069c0b500a90046008812101a604e20f4c1e903d605ea06fc10d01bd13ee015805689f3065c0d744f784220a2c0eb44af8346028c25744f5802613ce04c803a89e302540ce81ac82ef05dc277c2470355138e264819709c50426084805889db004c0ea84eb88e600f2125c4790495139608681cd04e208ec12484e4899b05fc26644e589ca01ea274c01f03020132134c26304d1136603684d889cf073406e44e580160372244c187091107c60fa81b282ab07c40aa820684db09b4132416982d20592271c24702ed135626484d5046209f2102c4b308ea081226cc01909b11386033818e89bf072c0ea44dd8306084210bc29b003a05f40c5821689b7009c014813884670674056807b0466031a11bc19d015a08dc03d44d98162135426bc0c7093208ba26ac18501620132269c01f030202b4047847b809a11ec01d403180da00c2268c18b02d512ce0e780cf0965133e07481cf092a089c13844cd839e094a151c1850545132e074803c896f03b401e44a9895200f2152c0ed092a087c23c82a4852b089410f821308f20a5223fc017019e010423f8482854b061c1524077830e12da038c07700e113260cb81ac898f089c01d44c5804a00ca11bc237045e0132261c1f503b5130606780dc897f07d40eb44bd821612f4115804e897b07341294217842e097c0b544bb84220a2a25cc0dd049209c225bc019091112d604f84ae8967044406e407d833a01f2258c175035d00c600c8030895f0174042429d83160a7223ec01900990aa607c8494854b0064088804e8547006402742a1821e081214fc00700990a7600f816a853300ac02a4295809e002406e428782160812139c10b009d095e0728132824b0a7c092424984ae092211dc257047508c612b823084a70a8c12940e1854a0382137c287055109b614c827284c70a74131421185420842006c2a1001909ae150829482ef09bc0bb426984da05da129c26b02ed08461348176824b094c092400d84220032102c18108f907960f28204840f0794103420b83ca082a0c6c1e70319063e0f3818e85070a6414144ad831605dc0b5826b054609820eec20303b912ae0fe81ae8537007414d42418246076211ac2a30469087610e824084ef06bc065825184a209da253c1a30176129a254c21904430a8c11042c582c607d416244a7810a003c02a429b80da00c2127c1fd0589077e12b824e81c30a6c0ef407f80fe002c070421d85320872252c06d018d128e1118499019508ce11982a1047912860108056893f0574064449d80da032a24dc1d704860a2a1d5c0730065095606b83aa828b0a3c0a2829904a9089e12b822689330a641204497854609da24ac013007908de14c82368927124401e4123852209ea090c12302420042248c47303ad0936143824c85230a1c148420983ca0822247c04d045300c411482a1042d123604a83a088ef00f411082a3043200c2138c27102ed086e14e821a851b0a8c14642a788ee087a061c137017902fe05f813501850946151823e842b08541288124826703b407783b8822f10d407883a8822b0454099811682d30494153825882cf05a40948166814f029c022448b80be0112121c2a1048509e61118247853209e2109c213048d091615182448913043c0274487809e11d623a8244890b07f40ec4483839e043406e425f8542097a240c1cd03a90a9e153825088ff090c150821e88fb007c027447b843e11e6150822880e301c409c4477854208ca23ac2a3045511ce14882870449) (ReplayFast.packedGroup 6 0x46203fc1cf033a04fc03f8120837f0274255409f813e14720dac0b3030a025423d4003803e060411b800309a506c60cb84ac81cf0264246802081bf03f40d2407581ce037a030c07500c103060e080c0835706040044193802608a20c7c26d0325033606681b081bb14ec25f405b89b6016a004c0f9021600240e680050002037423a8272822f045c0f68257075d05de1a7835502ee07d41ac4177802e0d5407881db06a905b60f3816c82df065c0fa81aa8287065c0c18176810b068c042413b83ea03340e44131822203bc102412f81f2137c145829308f2089c24480010a0d03b6076820a804300841ff80eb080500861fe8021080504b60cb84c303ea13bc1474021804204bc1a64021825a0e5c0988021079d04c6098840102860ffa098c12f096e0d32097c0d707fd04b6202801702760ffa093c0ff092901c60748259099500d60fe84c6804700d401180708243073c0bf827081cb03fc281400b80160c4c00581210635002e00580eb0016039418b412181de002a040c0130925002e10e81e1025a002c1968081040e0cbc0b881c5064a04c4195818f023f080c0c582cc8103002c119808105e604b4098812f024e05bc10e832f02c60484172811380da06d205cc1dd04d6075a005c21d025a04bc08980810922016405580b9023e067404a821d025a04bc08984a1039a08cc005824b05cd002e11980130552124c11282a703ea084c00584830661047e17b82ef02fe06740fb81f505f102e610e8233010204b409781130942016405c81e1023e06fc17b82e9021a063410482f10586080c17c41bf839a047c09c82e705b20b6c0c6823b04ca0b8a09cc4d1055102e6097812d024e04c405c80b506120c2c16c8139034f060c0cb84ce810307840e8817b043a04b4097811300b2011404081e1037e069a125c2e102fe1392119c24b04660bb418d831d008a0234003826983ea075c09181b28497073c18e4233843a04bc096823302261282119c2dd09da0c6a10ec12d025e046410e82c0820b041415c421d84d20c7408882fe8287042c0a18286842f0ef40fa83b8842b042c287411781d6045a076c0f101d9082e28d839e83db03a408b41d9830e072c14a4055820207f414d4029805201520d2c0d509ee0df20acc179038605641034033834a09f2010c0210065074e0fa852e839307d427c41b589ea026425141a983da079209bc29900aa009c0c7412b892e0a340ec410382fa074a003c00701f7145c08180468077024c11980ad0006031c10e8030800f0ef4003845506420c8c01d844f01f60fb40c0843908b2005c07f81e3034207a40bd81050392033c22d81150966044410984b905a608940d440fb889e001c22a851f038a0ddc21c845901f610aa01dc03b02e20fb201dc3bd08b2001c22a8321064610e400b80ff03c606840bd81c90a72116a003c1b5038e001c22783f3014e0ddc1de80130256103c04a84c904fa089c01d412b813e1164095837d040202740fe82d082570c8419180518112078a003c051077a029c2158051077a05f428a8517081e001c1be405180a210ac09b812b06ed04de00982168257147c25483ec80a30144290812b06ed0146130822100a210e2099c0ef096504ae1f9844f038a0eac22a829d07d9045e099811680f304ac09b807882e7039410a410783da05ea06ac0d506f2112406b843a81ab0354071804709fe0efa06ac0d5096e117206ac51f07de03541df801f020e11840c581730a55041e224851f07de118c08781c5085a0df40b1824b05410356224851f07de00e408380d5038a11841be8463021e080c15c820b0579035621d80170892147c1f780d500820894109850302ea042c260452b814e10b227fc0f101d2112225dc1cb0976137a230c37d08c213de10081f5059113760b1837c89ab072c27f44d189f60892140c0ff03960a02258c16309390a56078829480f7027403d44a98a5a026426a827d0002069611384f281130694044400981f2042c004448f8a5602ec0c6802902a60162188c1cb09ed0c3e07c82eb8a3208941118291048e12fc0ba8536853700fc11282230522091c0ecc4b103b10a0e299822a850307d4249405780ae055c02a403b812a00ea124c019015a08dc001848e809b0064026423b81d2146203fc23b049201fa12cc0050905006e00d825884d304340858302828711d4298412180420482044c05d028602220cfc09b033d099626e821e84c705fc0c585210406099414181b6831b02ec0c641af833a024c0d741d3832e06f6134852081f7005407d41b983ea074a0cfc1fd036503ee14d80ff095102be00084d0812305fc101818b037900ce022805f006501ee00b80fa800f062c05781b9033e024413f8281046a098c003807a82730bac174813882df0c3c188813881ab027404c842c804b00940b74007800e1342008c01101aa04e21ecc099013a0f62275c1f909f103b6076841e8377061c0cf80b30375075e0fa81d683b713ac0ed41d38396074a247c019091d14ee0ba81aa835306a40204539830e0a56088803d852a00f2004c03d044a087c10984790012013a285c09d0a1514de04c81af83ea06ba273c08f018d04ee26f8293044e141a004c00909cd037e09f80de819b048c0ed406180aa003c030813b019901c603880368a6b07f404b81ae84a7072c26e40cb83fa)) (q (ReplayFast.packedGroup 6 0x1264252402581f20092018c27f052e02440848030806f048c0f84019818a08040b38157058a006201ac1a1020d00c60e581dc804b00fc23984d48047072c0808484803f027401a4019849e0df200ac099024100260b38201059d000e0c882c68003005400181c5000200241e4801f070e0064236802308d214841308267044208c415180b701b61252011c001001211b41e4801f070e004c00c832d088a11c40da807b082e00b406a4009800607140118001001200dc01882a9043e11e412f8025015600e400180010a02148420983270652050201cc0d7088100de000816d006203e41548225043e0a4423c8037098611ba01bc0030002140402680ab025a0cc40a08418806300042298437000e049c13c816e8013008c00f8001070606140048374804b000402684e908cd008e00f8001067e0eec06b83b0803f01cc0014015814e000a002c1f501b9000e0018001000a03ec1d24005800600042178421085203d400b8507044a0a4426184308007000400a80030046007c0ae8005004a085420b40258136000407b804306ae00942894005802a000c0028023003e000402284b7011a00c420b804f08d100c6022808d007a01a401b401f8002104406a801f00720dea00fc19d000212dc00f845e804b014c11f40238a2a0012001c517010a00540018025004600c40ce803a804700040244003800200540428023098a0094001804980f2105a001c001033a000c234803b81f21412012c00107920e7405680550799007e0c0801f0979008e0428015009200940948065000202940118417073a00ec1ab402580ee01bc02f8024804702b404680690046056c0a3814b00960ad406c82b080470adc0b183cd00461062012c085002a000401280a5814a02b404982ac814b105c1ce8079861e1062012c085002a000402480c3017a054408582af057e01e40b183cd0356009203bc001010a01dc02480bf002a012408a810b056502160528045000b0054024810b000900960e0802508d501e61e4808f082d01de05680b10829015604981af04a205da029c1fd0255013e056819d035206040ed4043839a09440d4403d82ba032a01dc0f903c9005607d8014807301b401d4015802a00041dd4015802a000422b4031800200c41c34015802a000420680e7086e0674072403180da008a00ac00b00020c7c04c8014805b05b40284023815a03bc11f811a800303ec01680fb000201240878005822a045c08240018002028c002837306d214541a8819d019d00060028001066e0ee41d48131096e0ed2000c023022e14140ce80010815008e04c81170a3214141118195048e05ec0d981d10112079a00ac05500a50016018807704560a3400a80050046035c20f83110a2e1072018c023000a109c0f7841a802b00b4002c039002a01dc115822d045e091410d8499006200140218482802b01b40c38249037e01b40c3809b09b203b40558161002a021201cc02f0092008c0368039021e0aac160812900f2046201cc03900320ea40f683b8807300e40368187007900060c3811103b203c40028001009d00e601c802c802b005401880fd043103b626b847c8047029c01140cf830e033a05cc017050102de0be81b0810f07a40ff403d8222064a016c023005a04bc01e801700160c342138007039603fc0fa81eb0a16039c029c051034900b6011839f074e0e8c0e581f501da126c0994023838a008c01e81c50046002c0168053054a081a029c43306d20c540cb8019002606d42038051086a02dc0d2402d896e001c0298087005a07e4226402d832e001c101802c810f005c18c8451039603fc0fa850b03d6069404a80510811014e21981f9086900b60c3818b0409008e1048023005a043c02980d7067a0d040e580f50171014e06b833a805b0edc1048023066e0ee40e58103005a0ed2011c4b70286082c01183c1078603d40964023821e061c00f81cf032e062c1018053036e09fc142849704de05bc10782f305ea0e6c06a80230a52021a0e7c10f078a06e41458243039d082e0c383cb078e03d40cb84ba82870edc1dc82170396050a104c3ad032e061c1d785250765081e00b83730502001a091c123037108160db84cd04fd07e60dc812302dd07be00c81ed830e07b2097c41b025e107a0f6c111090e04ca051c48b006d021620580a30109079e0d281f9000d046e05684e68087038c08d8043011a1272027c283009d063e290818b031d073e29883ac837f145c0d240ef844208d428484f2819f072c08880ef019e12e20a0c529096902de08080b680e3005c232403d821e061c0e780e900e200f41158140837b05f40de41418002122209bc4e1026d02de04e850d037d021e05b8141010d07960368476816703d405941bb832e14120d4c0ad093d02ce26f80a18516090c0b94097835207940f7817a80eb084c03a407b80f609e404b4053830e02cc0dd828900a5021e050808681cf00e407341e18592083416541db847e08f411a8479053d075e0ce809509f9027e05a809e82ef058c064405b812a05da008c01100b507360ce8534812f02742754085810a102a03fc09700fd072605183d282c30724203415782ae001c0b081a481fb03f40fe809b025507262578432810b01740428450833f07f4120819e82af057426e4121812a0082038c221048a01c2061c1570186) (ReplayFast.packedGroup 5 0xcfc00c833b067a05c419c815f00620d02007c00f0132016c04e802500ae030c02580510189003e0088019001e0e04264827d044e01c41b6400f802203e400780170082088c12384c901f2072c0f581f500320e1200bc00f0032005c1b581cb0306138a007c01100320e1c077838301f206ec012800f099209d413e825f044e05c402080af06fd003e07780fb001e0cfa008c01906e20dcc1ba81cb030600a406e800b01f60cdc16f8021011a026404e802500ba069406980b5087a009c0308010805300641b8818306e6072c07d833700b6008600c84e306e100660e28021008a03ec19b805500520d0400c8059094e00ac19f405981f6011419b8029038a008402a8059058a052419f818d0055016601481f501f6011419b814b029a03ac15d402b81f601140e28021068200a402a8333035e067413a821100560ce2022c02901e207140108029008a01641ba809904d101660e28021061e00a2022c1c50042001c1c5809908fe0dba014c0f7038a00842478044801f023402d80b501a60164014800f02a6020a02bc0b500b200a40a9809e808f01bc023851f0709011e22180d7000d0116022836d06e603dc1c48163008e03ec19e403582f2056401a81c2808f023c00b80f301120102015c02b053204d402b8067018101161aa835906a20c3c0fa8333008e0114071808d0a2e0d4c0cf8175019900960e3802186ca008401283348043011405f844b00fe02ac28b802106ba04fc046836500fa08e403a835a80ff02fc225802105320d7c02380e30a2e0d9403f835c804b0d8c1b38091004a0d6a048c36106b603a40cb818303ea07da012c1cb017e0094253818d0a22023409e814506b900960fa8015004902261128223049a126408e81090191013e04980b30126013c0e580a101b6002c02781e30112001c04880ce8143069406f819e8127013c06580eb021a120414981df0a4e0132027c04f014e02da027c0a3014e02fc06b804e8123024c01b405580aa02940588091039602b407a80a1097d00ce019852c800300040e440fd80020f6207bc001069103be000834a81db00041f440e580020f6a06ec0010689036e000830081b300041f840d580020f4a067c00107a1032e00083e0818b00041a340c380020b5a05fc001068502f600083de816f00041eb40b180020e4a056c00107290296000838e812300041c8408580020faa03cc00107f501de00083dc80df00041fb406980020f9a032c00107e9017e00083f880ab00041c6405380020f8a027c00107a9013600083e48097000416a404980020c12021c00105f900fe0008306807b0004181403b80020bea01cc4f50446))) (q (q (ReplayFast.packedGroup 4 0x3940008073001d0006017800080130004002800d03ea01cc01d80b7008603a4261828f048e00240d9400d800a001c05e80f9038a0fcc0238065032e05f425d8078801303f40288014800b00240028519044a084c006805302e6017a006c4d10a31002600280ed01320a6c0fa8006800b03c407480ec800300340268005001201540788001000a07d40e5800f0012020402a400d80020014004805501720044002800f001201540098001003e13cc1128291007e008c007800900aa004400b801f000a044c02a801f013200340a78038801b004c27982230932026400c801b02ca097412d8125018e018c00681f30336131a006c4f3043e026407f850501fe066400680d101c207ec14d401f80de071405e401b8036059200cc06b02d1005e00080050396002402a800f055203e42914011800200440048055034e003a008c001032e00140e5800900aa003c009800b037a007c03481a5019603fc01681d7019d0026000804f000b003c07680d700a50006002805500be012401e800f014e021403b806d0002002402884fb01aa09ec0d6400980ee021402f80d903fa057404d80088003029c03b808500be023400080a9033a03640fe815d04ed0016042800f00f2017c15480f9044a088c14882470009003e07d800f00320cec0cb80fb00aa) (ReplayFast.packedGroup 3 0x1c08f83ba80230ec41d6811f0765003612a83b4801703ec002800f00060e7c06b83a0800b147c00040038002001400581c5012e021c0b881370006078406b8047031e10fa005c00b000a035c20f400b8272001600580010852004c20d842701fe072c0b8800703aa108c1458293051a00740bf825f044e00c40b58041084a062400280e6801700040e2800b08ae11440038171032e098c226400b838a002c006831f08a610dc00380ff00f604ec0d2809500a21032006c007000207140dc828b051e091c0e9825300ae1022004c0130065001600081a302f602ec0e1803502aa022a000c00101f60152000c0050012)) (q (ReplayFast.packedGroup 2 0x407d8003086e0eec07f82ea8003000c002800f0016004c2798225052206e40008003000a003c00984f30446091c04c8009036613c422881e70a22102a005c001000603ec1dc81b9051e091c0d78399006e05bc04684a7076d000e00580a70002002c0e28097000a003c0018171026e003400880d7076e) (q (ReplayFast.packedGroup 1 0x140078007002602642798223093212c406b8447000a003c00381390001001e0008005001e035c07d83b301f60ebc0fa808705910006003800108ae) (ReplayFast.packedGroup 0 0x10006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10321 : (runProg 5 (evenMask 217) (s10321,get4 s10321 0) p10321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h72 h74 h85 h98 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u104 (R u98 Z1856 98) 104) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u104 (R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103) 104)
  have u120 := (R u104 (R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103) 104)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2904 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4009 u8 8) u36 36) u72 72) u100 100)
  have u69 := (R (R (R (R Z4010 u8 8) u36 36) u72 72) u100 100)
  have u33 := (R (R (R (R Z4011 u8 8) u36 36) u72 72) u100 100)
  have u97 := (R (R (R (R Z4012 u8 8) u36 36) u72 72) u100 100)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u105 := (R u106 (R u98 (R u74 Z2152 74) 98) 106)
  have u122 := (R u106 (R u98 (R u74 Z2163 74) 98) 106)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u116 (R u114 (R u98 Z2570 98) 114) 116)
  have u82 := (R u116 (R u114 (R u98 Z2583 98) 114) 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u20 := (R (R (R (R (R Z4789 u8 8) u36 36) u72 72) u84 84) u100 100)
  have u51 := (R (R (R (R (R Z4863 u8 8) u36 36) u72 72) u100 100) u115 115)
  have u60 := (R (R (R (R (R Z4865 u8 8) u36 36) u72 72) u100 100) u124 124)
  have u19 := (R u51 (R u27 (R u20 Z945 20) 27) 51)
  have u28 := (R u60 (R u27 (R u20 Z1403 20) 27) 60)
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s10321 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z3210 u110 110) u118 118) u122 122) u128 128),Z7298,(R u1 Z3 1)⟩,⟨Z648,Z3753,Z648,Z648⟩,⟨Z1115,(R Z6124 u88 88),Z1115,Z1115⟩,⟨(R u37 Z1971 37),(R Z6875 u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u65 Z115 65),Z3373,(R (R Z7409 u82 82) u119 119),(R u65 Z115 65)⟩,⟨Z700,Z3866,Z700,Z700⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6490 u88 88) u128 128),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6934 u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3472,(R (R Z7559 u82 82) u119 119),(R (R Z272 u5 5) u38 38)⟩,⟨Z773,(R (R (R (R Z4816 u8 8) u36 36) u72 72) u100 100),Z773,Z773⟩,⟨Z1476,(R Z6730 u128 128),Z1476,Z1476⟩,⟨(R u112 Z2415 112),Z7004,(R u112 Z2415 112),(R u112 Z2415 112)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3644,(R Z7724 u118 118),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5994,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1622,Z6788,Z1622,Z1622⟩,⟨(R u121 Z2941 121),(R (R Z7083 u82 82) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R Z3260 u128 128),(R Z7338 u88 88),(R u1 Z10 1)⟩,⟨(R Z669 u69 69),Z3757,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1148,Z6274,Z1148,Z1148⟩,⟨Z2170,(R (R Z6882 u118 118) u128 128),Z2170,Z2170⟩⟩,⟨⟨(R u65 Z126 65),Z3382,(R (R Z7432 u88 88) u119 119),(R u65 Z126 65)⟩,⟨(R u74 Z714 74),Z3891,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1379 91),(R Z6596 u119 119),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2339 46),(R (R Z6947 u82 82) u88 88),(R u46 Z2339 46),(R u46 Z2339 46)⟩⟩,⟨⟨Z300,Z3525,(R (R Z7640 u88 88) u118 118),Z300⟩,⟨(R (R Z801 u8 8) u48 48),(R (R (R (R Z4866 u8 8) u36 36) u72 72) u100 100),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1536,(R Z6745 u118 118),Z1536,Z1536⟩,⟨Z2700,(R (R Z7034 u118 118) u119 119),Z2700,Z2700⟩⟩,⟨⟨Z565,Z3661,(R (R Z7794 u118 118) u119 119),Z565⟩,⟨(R u21 Z1098 21),Z6038,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z1658 u88 88) u128 128),(R (R Z6794 u82 82) u88 88),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z3136 121),(R (R Z7115 u88 88) u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3317,(R Z7351 u119 119),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z674,Z3816,Z674,Z674⟩,⟨(R u21 Z1164 21),(R Z6340 u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u60 (R u44 Z2233 44) 60),(R Z6898 u118 118),(R u60 (R u44 Z2233 44) 60),(R u60 (R u44 Z2233 44) 60)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3390,(R (R Z7488 u119 119) u128 128),(R (R Z163 u8 8) u36 36)⟩,⟨Z733,(R (R Z4769 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1385 91),(R (R Z6710 u119 119) u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 (R (R Z2354 u38 38) u42 42) 46),(R (R Z6957 u82 82) u119 119),(R u46 (R (R Z2354 u38 38) u42 42) 46),(R u46 (R (R Z2354 u38 38) u42 42) 46)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3572,(R (R Z7679 u88 88) u118 118),(R (R Z324 u5 5) u8 8)⟩,⟨(R u1 Z840 1),(R (R Z5155 u36 36) u100 100),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1585 91),(R Z6767 u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R (R Z2748 u85 85) u113 113) u118 118) u119 119),(R Z7056 u88 88),(R (R (R (R Z2748 u85 85) u113 113) u118 118) u119 119),(R (R (R (R Z2748 u85 85) u113 113) u118 118) u119 119)⟩⟩,⟨⟨Z596,Z3670,(R (R (R Z7852 u118 118) u119 119) u128 128),Z596⟩,⟨(R u21 Z1105 21),Z6082,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R (R Z1814 u97 97) u100 100) u103 103) u115 115),(R Z6824 u88 88),(R (R (R (R Z1814 u97 97) u100 100) u103 103) u115 115),(R (R (R (R Z1814 u97 97) u100 100) u103 103) u115 115)⟩,⟨(R u121 Z3144 121),(R Z7126 u119 119),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R (R Z7397 u119 119) u128 128),(R u1 Z89 1)⟩,⟨(R u46 Z686 46),Z3823,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R (R Z1199 u88 88) u119 119),(R Z6476 u88 88),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6920 u88 88),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩⟩,⟨⟨Z247,Z3447,(R (R (R Z7511 u82 82) u88 88) u128 128),Z247⟩,⟨Z759,(R (R Z4799 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1393 91),Z6722,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2404 u48 48),(R (R Z6979 u88 88) u118 118),(R Z2404 u48 48),(R Z2404 u48 48)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3614,(R (R (R Z7686 u88 88) u118 118) u128 128),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u21 Z1044 21),Z5966,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u91 Z1597 91),(R Z6778 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2778 u38 38) u50 50),Z7071,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨(R Z616 u108 108),Z3746,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1111,(R Z6098 u128 128),Z1111,Z1111⟩,⟨(R u101 Z1901 101),(R Z6836 u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u46 Z3174 46),(R (R Z7170 u118 118) u119 119),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z3219,(R Z7304 u118 118),(R u1 Z5 1)⟩,⟨(R Z665 u69 69),Z3754,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R (R (R Z1143 u82 82) u85 85) u88 88) u118 118),(R Z6162 u119 119),(R (R (R (R Z1143 u82 82) u85 85) u88 88) u118 118),(R (R (R (R Z1143 u82 82) u85 85) u88 88) u118 118)⟩,⟨(R u37 Z1972 37),(R Z6876 u119 119),(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u65 Z117 65),Z3376,(R Z7425 u88 88),(R u65 Z117 65)⟩,⟨(R u74 Z702 74),Z3868,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6492 u88 88) u128 128),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6943 u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3517,(R (R Z7560 u82 82) u128 128),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z774,(R (R Z4825 u8 8) u72 72),Z774,Z774⟩,⟨Z1483,Z6733,Z1483,Z1483⟩,⟨(R Z2434 u103 103),(R Z7006 u118 118),(R Z2434 u103 103),(R Z2434 u103 103)⟩⟩,⟨⟨(R u27 Z524 27),Z3645,(R (R Z7730 u118 118) u119 119),(R u27 Z524 27)⟩,⟨Z1095,Z6010,Z1095,Z1095⟩,⟨Z1626,(R Z6790 u118 118),Z1626,Z1626⟩,⟨(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122),(R (R Z7092 u82 82) u118 118),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122),(R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R Z3262 u119 119) u128 128),(R (R Z7340 u88 88) u118 118),(R u1 Z15 1)⟩,⟨(R Z670 u69 69),Z3810,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u21 Z1151 21),(R Z6286 u119 119),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2175 44),(R (R Z6883 u119 119) u128 128),(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩,⟨⟨(R u65 Z127 65),Z3384,(R (R Z7433 u88 88) u128 128),(R u65 Z127 65)⟩,⟨Z724,(R (R (R (R Z4741 u8 8) u36 36) u72 72) u100 100),Z724,Z724⟩,⟨(R u91 Z1380 91),(R Z6678 u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u46 (R (R Z2350 u38 38) u42 42) 46) u48 48),(R Z6950 u82 82),(R (R u46 (R (R Z2350 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2350 u38 38) u42 42) 46) u48 48)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3545,(R (R Z7642 u88 88) u128 128),(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z803 u8 8) u48 48),(R (R (R (R Z4867 u8 8) u36 36) u72 72) u100 100),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1540,(R Z6746 u119 119),Z1540,Z1540⟩,⟨(R u37 Z2703 37),(R (R Z7035 u118 118) u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z570,Z3663,(R (R Z7796 u119 119) u128 128),Z570⟩,⟨(R u21 Z1099 21),Z6040,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6801 u82 82),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 Z3137 121),(R (R Z7116 u88 88) u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R Z7368 u119 119),(R u1 Z36 1)⟩,⟨(R u46 Z675 46),Z3817,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R Z6354 u82 82) u88 88),(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u48 48),(R Z6899 u119 119),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u48 48)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u72 72) u100 100),Z3441,(R (R Z7507 u82 82) u88 88),(R (R (R Z189 u66 66) u72 72) u100 100)⟩,⟨Z739,(R (R Z4770 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1387 91),Z6715,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u46 (R (R Z2355 u38 38) u42 42) 46) u48 48),(R (R Z6958 u82 82) u128 128),(R (R u46 (R (R Z2355 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2355 u38 38) u42 42) 46) u48 48)⟩⟩,⟨⟨(R Z326 u5 5),Z3575,(R (R Z7680 u88 88) u119 119),(R Z326 u5 5)⟩,⟨(R u91 Z973 91),Z5429,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1590 91),Z6768,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2774 u38 38) u50 50) u56 56),(R Z7066 u119 119),(R (R (R Z2774 u38 38) u50 50) u56 56),(R (R (R Z2774 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R u74 Z602 74),Z3729,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1107,(R Z6090 u118 118),Z1107,Z1107⟩,⟨(R u37 Z1879 37),(R (R Z6826 u88 88) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u46 Z3166 46),(R Z7127 u128 128),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R (R Z7399 u82 82) u88 88),(R u1 Z90 1)⟩,⟨(R u46 Z687 46),Z3835,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u20 Z1212 20),(R (R Z6482 u88 88) u118 118),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6929 u118 118),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3449,(R (R Z7519 u82 82) u118 118),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z765,(R (R Z4811 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1421 91),Z6726,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2406 u48 48),(R (R Z6980 u88 88) u119 119),(R Z2406 u48 48),(R Z2406 u48 48)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3615,(R (R (R Z7687 u88 88) u119 119) u128 128),(R (R Z352 u69 69) u103 103)⟩,⟨(R u21 Z1046 21),Z5970,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1606,(R Z6781 u88 88),Z1606,Z1606⟩,⟨(R (R (R Z2779 u38 38) u50 50) u56 56),(R Z7079 u118 118),(R (R (R Z2779 u38 38) u50 50) u56 56),(R (R (R Z2779 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3747,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1112,Z6110,Z1112,Z1112⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6837 u119 119),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u46 Z3175 46),(R (R Z7172 u119 119) u128 128),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3258 u119 119) u128 128),(R Z7305 u119 119),(R u1 Z6 1)⟩,⟨(R Z666 u69 69),Z3755,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R (R (R Z1144 u82 82) u85 85) u88 88) u118 118),(R Z6164 u119 119),(R (R (R (R Z1144 u82 82) u85 85) u88 88) u118 118),(R (R (R (R Z1144 u82 82) u85 85) u88 88) u118 118)⟩,⟨(R u37 Z1973 37),(R Z6877 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u65 Z118 65),Z3378,(R Z7429 u88 88),(R u65 Z118 65)⟩,⟨(R u74 Z703 74),Z3875,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R u27 (R Z1377 u19 19) 27) u28 28) u59 59),(R Z6590 u118 118),(R (R (R u27 (R Z1377 u19 19) 27) u28 28) u59 59),(R (R (R u27 (R Z1377 u19 19) 27) u28 28) u59 59)⟩,⟨(R u101 Z2322 101),(R Z6944 u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),Z3519,(R (R (R Z7564 u82 82) u118 118) u119 119),(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102)⟩,⟨Z777,(R (R Z4857 u8 8) u72 72),Z777,Z777⟩,⟨Z1524,(R Z6736 u88 88),Z1524,Z1524⟩,⟨(R u112 (R u104 Z2470 104) 112),(R Z7028 u118 118),(R u112 (R u104 Z2470 104) 112),(R u112 (R u104 Z2470 104) 112)⟩⟩,⟨⟨(R u91 Z544 91),Z3647,(R (R Z7732 u119 119) u128 128),(R u91 Z544 91)⟩,⟨(R u21 Z1096 21),(R Z6018 u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1628 u28 28),(R Z6791 u119 119),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7094 u82 82) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u60 Z3265 60),(R (R Z7341 u88 88) u119 119),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z671,Z3811,Z671,Z671⟩,⟨(R u21 Z1152 21),(R Z6304 u88 88),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2219 u105 105) u108 108),(R Z6887 u82 82),(R (R Z2219 u105 105) u108 108),(R (R Z2219 u105 105) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3385,(R Z7441 u118 118),(R u65 Z129 65)⟩,⟨Z726,(R (R Z4751 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1383 91),(R (R Z6702 u118 118) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u46 (R (R Z2351 u38 38) u42 42) 46) u48 48),(R Z6954 u82 82),(R (R u46 (R (R Z2351 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2351 u38 38) u42 42) 46) u48 48)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3550,(R (R Z7657 u88 88) u118 118),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z824 u72 72),(R (R Z4882 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1542,Z6764,Z1542,Z1542⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7036 u119 119) u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u44 Z583 44),Z3665,(R (R Z7846 u118 118) u119 119),(R u44 Z583 44)⟩,⟨(R u21 Z1101 21),(R Z6054 u88 88),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R (R Z1812 u97 97) u100 100) u103 103) u115 115),(R (R Z6803 u82 82) u118 118),(R (R (R (R Z1812 u97 97) u100 100) u103 103) u115 115),(R (R (R (R Z1812 u97 97) u100 100) u103 103) u115 115)⟩,⟨(R u121 Z3142 121),(R (R Z7117 u88 88) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,(R Z7390 u119 119),(R u1 Z38 1)⟩,⟨(R u46 Z680 46),Z3818,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R Z6356 u82 82) u88 88),(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨Z2276,(R Z6900 u128 128),Z2276,Z2276⟩⟩,⟨⟨(R (R (R (R Z190 u66 66) u72 72) u84 84) u100 100),Z3443,(R (R (R Z7509 u82 82) u88 88) u118 118),(R (R (R (R Z190 u66 66) u72 72) u84 84) u100 100)⟩,⟨Z752,(R (R Z4772 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1388 91),Z6716,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2382,(R Z6973 u88 88),Z2382,Z2382⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3602,(R (R Z7681 u88 88) u128 128),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z979 91),Z5958,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1592 91),(R Z6776 u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2776 u38 38) u50 50) u56 56),(R Z7068 u82 82),(R (R (R Z2776 u38 38) u50 50) u56 56),(R (R (R Z2776 u38 38) u50 50) u56 56)⟩⟩,⟨⟨(R u74 Z603 74),Z3742,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1108,(R Z6092 u118 118),Z1108,Z1108⟩,⟨(R u37 Z1885 37),(R (R Z6827 u88 88) u119 119),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u46 Z3172 46),(R Z7144 u128 128),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R Z7400 u82 82),(R u1 Z92 1)⟩,⟨(R u46 Z691 46),Z3854,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6486 u88 88) u119 119),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6930 u119 119),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3469,(R (R Z7521 u82 82) u128 128),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z771,(R (R Z4812 u8 8) u72 72),Z771,Z771⟩,⟨Z1447,(R Z6728 u118 118),Z1447,Z1447⟩,⟨(R Z2407 u48 48),(R (R Z6981 u88 88) u128 128),(R Z2407 u48 48),(R Z2407 u48 48)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3616,(R Z7702 u118 118),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5982 u88 88),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1620,Z6782,Z1620,Z1620⟩,⟨(R Z2830 u56 56),(R Z7080 u119 119),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z642 u5 5),Z3749,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1113,Z6112,Z1113,Z1113⟩,⟨(R u37 Z1969 37),(R Z6838 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u46 Z3178 46),(R Z7293 u82 82),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3259 u119 119) u128 128),(R (R Z7308 u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R Z668 u69 69),Z3756,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R Z1147 u82 82) u88 88) u118 118),(R Z6165 u128 128),(R (R (R Z1147 u82 82) u88 88) u118 118),(R (R (R Z1147 u82 82) u88 88) u118 118)⟩,⟨(R u37 Z1974 37),(R (R Z6881 u118 118) u119 119),(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u65 Z125 65),Z3380,(R (R Z7431 u88 88) u118 118),(R u65 Z125 65)⟩,⟨(R u74 Z708 74),Z3881,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1378 91),(R Z6594 u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2325 u105 105) u110 110),(R Z6945 u128 128),(R (R Z2325 u105 105) u110 110),(R (R Z2325 u105 105) u110 110)⟩⟩,⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102),Z3524,(R (R (R Z7565 u82 82) u118 118) u128 128),(R (R (R (R Z296 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R (R Z799 u8 8) u48 48),(R (R (R (R Z4860 u8 8) u36 36) u72 72) u100 100),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1529,Z6737,Z1529,Z1529⟩,⟨(R (R u112 (R (R Z2484 u108 108) u110 110) 112) u128 128),(R Z7030 u128 128),(R (R u112 (R (R Z2484 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2484 u108 108) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u91 Z557 91),Z3651,(R Z7789 u119 119),(R u91 Z557 91)⟩,⟨(R u21 Z1097 21),(R Z6022 u119 119),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6792 u128 128),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7109 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3288 u48 48) u56 56),(R (R Z7342 u88 88) u128 128),(R u65 Z25 65)⟩,⟨Z673,Z3814,Z673,Z673⟩,⟨Z1158,(R Z6338 u118 118),Z1158,Z1158⟩,⟨(R Z2221 u108 108),(R Z6889 u88 88),(R Z2221 u108 108),(R Z2221 u108 108)⟩⟩,⟨⟨Z141,Z3386,(R (R Z7486 u118 118) u119 119),Z141⟩,⟨Z728,(R (R Z4754 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1384 91),(R (R Z6706 u118 118) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R Z6956 u82 82) u118 118),(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3551,(R (R Z7659 u88 88) u128 128),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5146,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1559 27),(R Z6765 u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7053,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u74 Z593 74),Z3666,(R (R Z7848 u119 119) u128 128),(R u74 Z593 74)⟩,⟨(R u21 Z1102 21),Z6066,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z6805 u82 82) u128 128),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u121 Z3143 121),(R Z7125 u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R (R Z7395 u118 118) u119 119),(R u1 Z41 1)⟩,⟨(R u46 Z681 46),Z3820,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R Z6390 u82 82) u118 118),(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6917,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩⟩,⟨⟨(R (R (R (R Z193 u66 66) u72 72) u84 84) u100 100),Z3446,(R (R (R Z7510 u82 82) u88 88) u119 119),(R (R (R (R Z193 u66 66) u72 72) u84 84) u100 100)⟩,⟨Z753,(R (R Z4773 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1390 91),(R Z6719 u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2403 u48 48),(R Z6977 u88 88),(R Z2403 u48 48),(R Z2403 u48 48)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3613,(R (R (R Z7685 u88 88) u118 118) u119 119),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u20 Z1001 20),Z5960,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u91 Z1596 91),(R Z6777 u119 119),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7070 u88 88),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z608,Z3743,Z608,Z608⟩,⟨Z1110,(R Z6094 u119 119),Z1110,Z1110⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6828 u88 88) u128 128),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z3173,(R Z7166 u128 128),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,(R (R Z7408 u82 82) u118 118),(R u1 Z101 1)⟩,⟨(R u74 Z698 74),Z3861,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6488 u88 88) u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6932 u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3470,(R (R Z7538 u82 82) u128 128),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z772,(R (R Z4815 u8 8) u72 72),Z772,Z772⟩,⟨(R u21 Z1455 21),(R Z6729 u119 119),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u112 Z2412 112),(R Z6989 u118 118),(R u112 Z2412 112),(R u112 Z2412 112)⟩⟩,⟨⟨(R u106 (R u74 Z498 74) 106),Z3642,(R Z7703 u119 119),(R u106 (R u74 Z498 74) 106)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5984 u88 88),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1621,Z6784,Z1621,Z1621⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7081 u128 128),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R Z643 u5 5),Z3752,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1114,(R Z6122 u88 88),Z1114,Z1114⟩,⟨(R u37 Z1970 37),(R Z6854 u119 119),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R (R Z3205 u110 110) u118 118) u122 122) u128 128),(R Z7295 u88 88),(R (R (R (R Z3205 u110 110) u118 118) u122 122) u128 128),(R (R (R (R Z3205 u110 110) u118 118) u122 122) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10321 ok10321)
