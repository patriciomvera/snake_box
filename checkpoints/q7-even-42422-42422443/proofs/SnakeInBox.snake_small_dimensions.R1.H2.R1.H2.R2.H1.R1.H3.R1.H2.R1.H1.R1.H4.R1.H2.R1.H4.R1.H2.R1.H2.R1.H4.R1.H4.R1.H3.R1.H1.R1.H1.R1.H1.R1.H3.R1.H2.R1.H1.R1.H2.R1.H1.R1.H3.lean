import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31721 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107214464221236) (lf 90119) (lf 90119)) (node (lf 59927477755949) (lf 9297969755648862617644) (lf 59927477755949) (lf 59927477755949)) (node (lf 14765695186) (lf 6936669400828223897608) (lf 14765695186) (lf 14765695186)) (node (lf 2056439) (lf 103365099356196) (lf 2056439) (lf 2056439))) (node (node (lf 1879154698) (lf 125354795368476) (lf 1879154698) (lf 1879154698)) (node (lf 1466519) (lf 14228717680) (lf 1466519) (lf 1466519)) (node (lf 53332690001951) (lf 8781289767206029213708) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889361469) (lf 127558247841886) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8043618172539877081226) (lf 1736904) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399665325) (lf 1112473779751305228) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 8781641047976964751372) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 8781650092559614853200) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 55528894308389) (lf 7084387479601361141788) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 120958292295728) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 558507933760831532) (lf 8560226076996030562318) (lf 558507933760831532) (lf 558507933760831532)) (lf 13087604776))) (node (node (node (lf 1335443) (lf 1116999922857476160) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 864786793483468846) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798001593970114710) (lf 114358336749576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 8707709969688055742500) (lf 16980582645) (lf 16980582645))) (node (node (lf 95667109314694) (lf 123156577386536) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639529) (lf 1008923978503028822) (lf 8120639529) (lf 8120639529)) (node (lf 1144037465621446814) (lf 7305649320498383061004) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527037) (lf 1153030364848504880) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730843) (lf 14362214486) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 1112516660705427468) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870067985174806694) (lf 7674539167076483022862) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 9445804943405474496604) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 9298167905236374257692) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679555) (lf 1062958375723958342) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 738675004505620506) (lf 1957999) (lf 1957999)) (lf 15033983072))) (node (node (node (lf 13355786375) (lf 1144031966183538774) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 1135006070466281524) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853147) (lf 8191246156226359771144) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 13959299120) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 11543642156) (lf 10268893331) (lf 10268893331)) (node (lf 138001528627387) (lf 1026938370301657174) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490641) (lf 130851279847436) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887615) (lf 8560181066288524214332) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819095695) (lf 8412471985918548705304) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 1112511164086730778) (lf 17114341567) (lf 17114341567)) (node (lf 128108608659657) (lf 9529851918) (lf 128108608659657) (lf 128108608659657)) (lf 3440961)) (node (node (lf 15503515811) (lf 774711502401011752) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1062971569863491678) (lf 5436465223) (lf 5436465223)) (node (lf 139654017663150) (lf 1044919782925008922) (lf 139654017663150) (lf 139654017663150)) (lf 810733704162213916))) (node (node (node (lf 92919001325701) (lf 139651063988336) (lf 92919001325701) (lf 92919001325701)) (node (lf 134702859460773) (lf 1117009268706312256) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103322218715) (lf 9445732839631948070920) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849851) (lf 122059079008326) (lf 8523849851) (lf 8523849851))) (node (node (lf 32437673631771) (lf 105565599039546) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 639585917299965960) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971941) (lf 7674737324360576057356) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023808609) (lf 9445723866517553774662) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15101075613) (lf 954855490448588828) (lf 15101075613) (lf 15101075613)) (node (lf 17248559293) (lf 12617932860) (lf 17248559293) (lf 17248559293)) (node (lf 7449960547) (lf 1071934784022118414) (lf 7449960547) (lf 7449960547)) (lf 3449251)) (node (node (lf 128104447402149) (lf 963886879764824104) (lf 128104447402149) (lf 128104447402149)) (node (lf 7516979281) (lf 8781280757807751200776) (lf 7516979281) (lf 7516979281)) (node (lf 70926084186161) (lf 8560226083593100328986) (lf 70926084186161) (lf 70926084186161)) (lf 107213658914856)))) (node (node (node (node (lf 1106053) (lf 878307492936286266) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 900825490133614636) (lf 59926403915789) (lf 59926403915789)) (node (lf 16376365269) (lf 90169080578056) (lf 16376365269) (lf 16376365269)) (node (lf 2056371) (lf 122056797306916) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368215) (lf 1135030264822464608) (lf 1368215) (lf 1368215)) (node (lf 3542202753600629358622) (lf 6936669403027247153164) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 141304224768237) (lf 129757942218856) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6241361947) (lf 1638512) (lf 6241361947) (lf 6241361947)) (node (lf 139100906021037) (lf 16577036300) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 8781650055176219508748) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 8781713142954398154832) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 450388552992489509) (lf 864776897878818844) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 128107132035209) (lf 127555362160688) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307900350637) (lf 8560280120191559106574) (lf 130307900350637) (lf 130307900350637)) (lf 12080734260))) (node (node (node (lf 9463472261) (lf 14228717707) (lf 9463472261) (lf 9463472261)) (node (lf 130854635823270) (lf 1144009971320356910) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967193) (lf 129751499767816) (lf 8120967193) (lf 8120967193)) (node (lf 16980549861) (lf 8191291207615796346916) (lf 16980549861) (lf 16980549861))) (node (node (lf 221203) (lf 136350717116456) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 1117015867118256224) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 8560027917512914272268) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345000124) (lf 1071971067906097200) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730829) (lf 138553498501216) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 1112519959240359948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 57731273498665) (lf 8781343811501069385742) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457321) (lf 8781713156148537688168) (lf 3457321) (lf 3457321))) (node (node (lf 6641602578041397330052) (lf 1116978477548830748) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 1112516665268830288) (lf 1794243) (lf 1794243)) (node (lf 69826572574823) (lf 103364428267546) (lf 69826572574823) (lf 69826572574823)) (lf 1138800))) (node (node (node (lf 13355901063) (lf 1117015862219309152) (lf 13355901063) (lf 13355901063)) (node (lf 434227) (lf 9298023806540972556346) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 8117504215927661133832) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 15838576688) (lf 8658034793) (lf 8658034793))) (node (node (lf 10671546515) (lf 105564793733166) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261234) (lf 9298276029010826690656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 17248821469) (lf 990868890009862156) (lf 17248821469) (lf 17248821469)) (node (lf 140203773386943) (lf 8560280145480326545468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122606218076303) (lf 963886878691082264) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 90163376422948) (lf 12819226783) (lf 12819226783)) (node (lf 128108608430249) (lf 120955809267726) (lf 128108608430249) (lf 128108608430249)) (lf 3457381)) (node (node (lf 8486285992611741450374) (lf 900822191330246696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6375989319) (lf 1153057310131617900) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946257) (lf 7305757414586021543962) (lf 62129856946257) (lf 62129856946257)) (lf 116561320050716))) (node (node (node (lf 900803497552822404) (lf 1144052853146370172) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1098979476296319140) (lf 9150593972437638709312) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218701) (lf 9445795890026731372552) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599019) (lf 140750776959046) (lf 16980599019) (lf 16980599019))) (node (node (lf 87421711769747) (lf 125356808634426) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738221977629) (lf 12013600776) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307766132963) (lf 8707754992490189996044) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023611969) (lf 9445732873716808532038) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1008911880251736216) (lf 6641602571436743295004) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1728707) (lf 16577593424) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 8560136005003482988558) (lf 16846266603) (lf 16846266603)) (lf 3391869)) (node (node (lf 128104447385737) (lf 1117009267095699496) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027423944) (lf 639585917098639368) (lf 14027423944) (lf 14027423944)) (node (lf 62129454063665) (lf 8191345245313766752282) (lf 62129454063665) (lf 62129454063665)) (lf 1008900883859898412)))) (node (node (node (node (lf 1597573) (lf 116561118584896) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 116561655726124) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631495) (lf 8117306057544056471560) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 891802890870849572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828892453707914) (lf 136350046027806) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1515577) (lf 1135032463845720164) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 8191048000041778364428) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 140753327095916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4093878285) (lf 14363033686) (lf 4093878285) (lf 4093878285)) (node (lf 106115557073053) (lf 1112497969007476748) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777063) (lf 9445777877827245113356) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224555201) (lf 8707863122861712195676) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 99517413499043) (lf 1117002669220626460) (lf 99517413499043) (lf 99517413499043)) (node (lf 127556839325832) (lf 891816092325429308) (lf 127556839325832) (lf 127556839325832)) (node (lf 130307497500845) (lf 8707863079980758712334) (lf 130307497500845) (lf 130307497500845)) (lf 12886040640))) (node (node (node (lf 1006706695) (lf 123159530987616) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365801) (lf 837768494254080052) (lf 26941189365801) (lf 26941189365801)) (node (lf 8053850136) (lf 990866690986606600) (lf 8053850136) (lf 8053850136)) (node (lf 16443547829) (lf 8707854084876131860516) (lf 16443547829) (lf 16443547829))) (node (node (lf 945853788618670227) (lf 98967589650476) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711688377) (lf 1135032464651026532) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 9395634188) (lf 70925010329681) (lf 70925010329681)) (node (lf 2089087) (lf 1071977664975962160) (lf 2089087) (lf 2089087))) (node (node (lf 52228882882575) (lf 15435956326) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 16577052686) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642341) (lf 6936714440123032567822) (lf 66528037642341) (lf 66528037642341)) (lf 3522869)) (node (node (lf 8412526040113556504708) (lf 116561655611422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 1112519963803762768) (lf 1925259) (lf 1925259)) (node (lf 69826438291503) (lf 127553684439066) (lf 69826438291503) (lf 69826438291503)) (lf 16912572540))) (node (node (node (lf 21991843241990) (lf 125357412712548) (lf 21991843241990) (lf 21991843241990)) (node (lf 1532083) (lf 1135009369001164858) (lf 1532083) (lf 1532083)) (node (lf 68725718605853) (lf 9445669789237164769288) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 114361826410556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 11677859886) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1117018059967430756) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 1071933684510490636) (lf 7181492323) (lf 7181492323)) (node (lf 9445881518900173848766) (lf 8560226107782356140102) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10671595673) (lf 1135023664531472408) (lf 10671595673) (lf 10671595673)) (node (lf 1581121) (lf 891811143516471332) (lf 1581121) (lf 1581121)) (node (lf 136904835670185) (lf 130851414065166) (lf 136904835670185) (lf 136904835670185)) (lf 3441009)) (node (node (lf 57727112224777) (lf 116561655693352) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989263) (lf 630578717843881992) (lf 6375989263) (lf 6375989263)) (node (lf 62129856913457) (lf 7674737332057157451802) (lf 62129856913457) (lf 62129856913457)) (lf 1134992877333479452))) (node (node (node (lf 900812294652502148) (lf 92369446043676) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 93696104730989123072213014) (lf 1116998268758130752) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811344076) (lf 639588116121894924) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816731) (lf 129756331606096) (lf 17114816731) (lf 17114816731))) (node (node (lf 120407060603027) (lf 139650460008506) (lf 120407060603027) (lf 120407060603027)) (node (lf 68723839311901) (lf 990890333439754248) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307766132901) (lf 8191291194421656813580) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889525345) (lf 8781713137456840015942) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 47284235067398) (lf 15839158380) (lf 47284235067398) (lf 47284235067398)) (node (lf 1941613) (lf 8117459183229922230286) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 1044928033423917192) (lf 9150611973642008690728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430150867) (lf 8117206978352254140424) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279994892218925104) (lf 9445723842328297963546) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 1135014320024813612)))) (node (node (node (node (lf 1597575) (lf 1035935129564659776) (lf 1597575) (lf 1597575)) (node (lf 129753983254668) (lf 1144024268058640428) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951430) (lf 9445471630853560107016) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 1062939679261065252) (lf 8121131061) (lf 8121131061))) (node (node (lf 351306060709052422) (lf 95668786282536) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 4362543145) (lf 136352864600176) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 9445426597056309575692) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653533) (lf 990900775847247920) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361549) (lf 1736816) (lf 10537361549) (lf 10537361549)) (node (lf 139100905971885) (lf 1112510063635562508) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394310) (lf 6051225688587089690638) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506747171569856) (lf 8781695135152958406748) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 95119098552453) (lf 1117009266290393116) (lf 95119098552453) (lf 95119098552453)) (node (lf 876623) (lf 990900781685899334) (lf 876623) (lf 876623)) (node (lf 1067481769849749676) (lf 9445777878926756741134) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1736843))) (node (node (node (lf 4765048839) (lf 138552693317756) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446959) (lf 9298023803242437673012) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376087579) (lf 8117414143935113560072) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 9445732855025110859812) (lf 1040503) (lf 1040503))) (node (node (lf 3489890322) (lf 14228488236) (lf 3489890322) (lf 3489890322)) (node (lf 9150449853405299277976) (lf 138552693194864) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838161) (lf 120955675049996) (lf 8657838161) (lf 8657838161)) (node (lf 141304358985967) (lf 1062977062656868400) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12819095707) (lf 17046683760) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 1153019920428040206) (lf 8523341855) (lf 8523341855)) (node (lf 504460889471877160) (lf 8560027918612425900046) (lf 504460889471877160) (lf 504460889471877160)) (lf 3359035)) (node (node (lf 6912598055) (lf 7084324435803647606824) (lf 6912598055) (lf 6912598055)) (node (lf 14027432077) (lf 1062970470351863900) (lf 14027432077) (lf 14027432077)) (node (lf 131407411994799) (lf 891797393312710682) (lf 131407411994799) (lf 131407411994799)) (lf 116561320017944))) (node (node (node (lf 2684551177) (lf 1144040762276560998) (lf 2684551177) (lf 2684551177)) (node (lf 4094074917) (lf 109964048597056) (lf 4094074917) (lf 4094074917)) (node (lf 558499136593936412) (lf 8781641045777941495816) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 1153058410315284664) (lf 130854501072956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893321) (lf 14228553780) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 1144050653250650224) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772442787) (lf 8191201122429109239820) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841393) (lf 8191345269503022563398) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15100797081) (lf 1143997876692451352) (lf 15100797081) (lf 15100797081)) (node (lf 11806492703664705568816) (lf 1071955128611618852) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1117020816129196200) (lf 990869989521489934) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539315)) (node (node (lf 89464347826474012186542088) (lf 109962437984296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6443114574) (lf 8117197971152999383048) (lf 6443114574) (lf 6443114574)) (node (lf 70926084186217) (lf 8707755000186771390490) (lf 70926084186217) (lf 70926084186217)) (lf 878300894658461736))) (node (node (node (lf 1155211) (lf 105563585773596) (lf 1155211) (lf 1155211)) (node (lf 1515671) (lf 9372062987713613070400) (lf 1515671) (lf 1515671)) (node (lf 9298154428528259072156) (lf 8117206980551277395980) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9372081034554964132026) (lf 127558113624156) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6862900449933387776138) (lf 12885819456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570745373) (lf 1071955126732570632) (lf 68723570745373) (lf 68723570745373)) (node (lf 1062977070778040484) (lf 9445669791436188024844) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926621089857) (lf 8707854109065387671632) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1017911383462019235) (lf 7084360458003596869660) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023044231) (lf 103366105989168) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722662957) (lf 8781541969884674048014) (lf 62129722662957) (lf 62129722662957)) (lf 10470121500)) (node (node (lf 33538393350181) (lf 1116985074618597416) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 9445372551661757775880) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8707908122574102265882) (lf 2056437) (lf 2056437)) (lf 878307492533633076))))) (node (node (node (node (node (lf 155655) (lf 1116999922052169780) (lf 155655) (lf 155655)) (node (lf 59926672416781) (lf 7084387488397454164012) (lf 59926672416781) (lf 59926672416781)) (node (lf 134155184283858) (lf 8191047997842755108872) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023635) (lf 108862657576996) (lf 2023635) (lf 2023635))) (node (node (lf 2952896522) (lf 10469900316) (lf 2952896522) (lf 2952896522)) (node (lf 1564839) (lf 136353670561912) (lf 1564839) (lf 1564839)) (node (lf 69825498701855) (lf 9445372553860781031436) (lf 69825498701855) (lf 69825498701855)) (node (lf 68726792364093) (lf 129757271130206) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 15034024032) (lf 1286173) (lf 1286173)) (node (lf 103916399665309) (lf 9395658764) (lf 103916399665309) (lf 103916399665309)) (node (lf 61029942616135) (lf 9445723834631716569100) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002337) (lf 9445732879214366670928) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528894341157) (lf 900822190524940316) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 120954265763888) (lf 128107132035271) (lf 128107132035271)) (node (lf 558506284292014124) (lf 8781587005880947834894) (lf 558506284292014124) (lf 558506284292014124)) (lf 11543863340))) (node (node (node (lf 1597587) (lf 1135012668542779456) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 116561655742510) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967255) (lf 120955406614536) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 7674737337554715590692) (lf 16712114405) (lf 16712114405))) (node (node (lf 95668115988618) (lf 125355600674856) (lf 95668115988618) (lf 95668115988618)) (node (lf 8120639513) (lf 1117010369560117334) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088606) (lf 7674584201973245181964) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104127525053) (lf 990906273405468720) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12684861581) (lf 139652339056726) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697948) (lf 1062947927746248716) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1908841) (lf 8117261024846317568014) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 8781695136252470034526) (lf 3375401) (lf 3375401))) (node (node (lf 125906229502117) (lf 9371954881531346681884) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794253) (lf 1112518863621029958) (lf 1794253) (lf 1794253)) (node (lf 62129856929895) (lf 7674584209669826576410) (lf 62129856929895) (lf 62129856929895)) (lf 15301959780))) (node (node (node (lf 10134610055) (lf 1026943873429831776) (lf 10134610055) (lf 10134610055)) (node (lf 504430099387744296) (lf 1144013269855240244) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 14967070931) (lf 8707754990291166740488) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 14764703792) (lf 2023639) (lf 2023639))) (node (node (lf 10671562903) (lf 136350985551916) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 1117015860944175200) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101321425) (lf 140746884644876) (lf 15101321425) (lf 15101321425)) (node (lf 141304358756543) (lf 8707755018878469062716) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966579343) (lf 8486258962213521129496) (lf 14966579343) (lf 14966579343)) (node (lf 12819325103) (lf 1062947928685772826) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659625) (lf 103363622961166) (lf 128108608659625) (lf 128108608659625)) (lf 3522881)) (node (node (lf 11745419399) (lf 9297933724652820332584) (lf 11745419399) (lf 11745419399)) (node (lf 6376005711) (lf 1153057309192093790) (lf 6376005711) (lf 6376005711)) (node (lf 139654017630382) (lf 1062934181702926362) (lf 139654017630382) (lf 139654017630382)) (lf 837755301926486044))) (node (node (node (lf 110511187370117) (lf 1135043454868357240) (lf 110511187370117) (lf 110511187370117)) (node (lf 846777897163571364) (lf 1135023667215827008) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103053766813) (lf 8781695088973470040072) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615675) (lf 127556637229126) (lf 8389615675) (lf 8389615675))) (node (node (lf 50029859676187) (lf 13423296570) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860077) (lf 639585921863368712) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 8117459182130410602508) (lf 7047258149) (lf 7047258149)) (node (lf 70927023808577) (lf 8560289158177139441734) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15101075609) (lf 8412471988117571960860) (lf 15101075609) (lf 15101075609)) (node (lf 17248559289) (lf 13289021510) (lf 17248559289) (lf 17248559289)) (node (lf 8255299691) (lf 7305757407988951777294) (lf 8255299691) (lf 8255299691)) (lf 3473785)) (node (node (lf 128104447402121) (lf 1008922876038610984) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085556937) (lf 9445363544462503018504) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 8707800036183045177370) (lf 62129722499121) (lf 62129722499121)) (lf 1144021519011135528)))) (node (node (node (node (lf 1138821) (lf 1135009370007896122) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 864785693971841068) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 738665108900970504) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 127554355527716) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 117658348077086) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2023591) (lf 1035953272043389028) (lf 2023591) (lf 2023591)) (node (lf 4649011904371877330974) (lf 7305604284502109274124) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 141304224768221) (lf 130857453863016) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 33537051025421) (lf 16644636792) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138605) (lf 98415686320140) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777123) (lf 9445732841830971326476) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358772929) (lf 9445795929609149972560) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 95119098552483) (lf 9298023790048298139676) (lf 95119098552483) (lf 95119098552483)) (node (lf 127557309112518) (lf 135805256138800) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104127639725) (lf 8707854072781503954958) (lf 139104127639725) (lf 139104127639725)) (lf 13087703092))) (node (node (node (lf 11074084997) (lf 14228717763) (lf 11074084997) (lf 11074084997)) (node (lf 130853629116558) (lf 7084387492795500675124) (lf 130853629116558) (lf 130853629116558)) (node (lf 8053850198) (lf 130851011411976) (lf 8053850198) (lf 8053850198)) (node (lf 16980549845) (lf 8781587017975575740452) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 1135030265627770976) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 8707601870102859120652) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513899808129212) (lf 999920069864292400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873420) (lf 139653010145376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592315) (lf 1153019920293822476) (lf 4362592315) (lf 4362592315)) (node (lf 66528037642343) (lf 9445426598155821203470) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391797) (lf 9445795942803289505896) (lf 3391797) (lf 3391797))) (node (node (lf 8412526040113757855906) (lf 1144000075715706908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 1062963873282097232) (lf 1925315) (lf 1925315)) (node (lf 62129856897071) (lf 114359544709146) (lf 62129856897071) (lf 62129856897071)) (lf 1597552))) (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 483379) (lf 1135017069743407162) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 8191291192222633558024) (lf 16846119067) (lf 16846119067)) (node (lf 8121032761) (lf 15972810800) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642899) (lf 13423198254) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 9372063005305799114848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821457) (lf 999876089398820876) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099734106334) (lf 8781695117560772362300) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218043535) (lf 1008922874964869144) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 98417296932900) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899593) (lf 122055320911886) (lf 136904835899593) (lf 136904835899593)) (lf 3539301)) (node (node (lf 1384489) (lf 954865386858692648) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 5239505895649074839560) (lf 7449731143) (lf 7449731143)) (node (lf 62129856946225) (lf 8117414153830718210074) (lf 62129856946225) (lf 62129856946225)) (lf 85771236016156))) (node (node (node (lf 900812293645844612) (lf 13423018008) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1098981675319574692) (lf 9298167925027583557696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103322218653) (lf 9445804897225986129928) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 120960238452816) (lf 16980599003) (lf 16980599003))) (node (node (lf 102815008792731) (lf 12483166266) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 98415417884680) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108474425509) (lf 8781541968785162420236) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889590897) (lf 8707908146763358076998) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 123158188507292) (lf 6862963500321660567580) (lf 123158188507292) (lf 123158188507292)) (node (lf 1859779) (lf 14765416540) (lf 1859779) (lf 1859779)) (node (lf 16040943843) (lf 8707709957593427836942) (lf 16040943843) (lf 16040943843)) (lf 3416479)) (node (node (lf 128105521160329) (lf 1008898683024703528) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034097868) (lf 6936615357632695353352) (lf 15034097868) (lf 15034097868)) (node (lf 70926083956785) (lf 8560280126788628873242) (lf 70926083956785) (lf 70926083956785)) (lf 1008913530458210348)))) (node (node (node (node (lf 1138823) (lf 963877535526600768) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 1035937877001551916) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976631447) (lf 8191093033839028895752) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 936838887815643172) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980775231620) (lf 138549069316126) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362543157) (lf 1144039663100477540) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 8559982881516640485388) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 140753461313646) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6241361933) (lf 15034122336) (lf 6241361933) (lf 6241361933)) (node (lf 139101174472877) (lf 936847138179645452) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108608413863) (lf 8781713105571002810380) (lf 128108608413863) (lf 128108608413863)) (node (lf 141303956119745) (lf 8781650099156684619868) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 125905692565667) (lf 1135017067730141212) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249747592) (lf 1044938479656304700) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 8781650056275731136526) (lf 139104127393965) (lf 139104127393965)) (lf 13087801408))) (node (node (node (lf 4764803079) (lf 14228217968) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688749) (lf 9297996781644673400884) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794139) (lf 999873890375565320) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 9445723847825856102436) (lf 16443416757) (lf 16443416757))) (node (node (lf 3557007385) (lf 102266124582956) (lf 3557007385) (lf 3557007385)) (node (lf 12416524441) (lf 1144039663905783908) (lf 12416524441) (lf 12416524441)) (node (lf 6510321745) (lf 103363488743436) (lf 6510321745) (lf 6510321745)) (node (lf 70927023726687) (lf 1044957166320730160) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52231030431759) (lf 136354877866086) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341883) (lf 98415820537870) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227497) (lf 7305649321597894688782) (lf 62129454227497) (lf 62129454227497)) (lf 3359031)) (node (node (lf 8412526040113757855876) (lf 1117009266424610846) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1053962173263921290) (lf 1153035865829670992) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 4132570630350539702318) (lf 129752707727386) (lf 4132570630350539702318) (lf 4132570630350539702318)) (lf 16913031292))) (node (node (node (lf 1610686470) (lf 1135032463510175844) (lf 1610686470) (lf 1610686470)) (node (lf 1466531) (lf 116561655889984) (lf 1466531) (lf 1466531)) (node (lf 68725987057693) (lf 8191345235418162102280) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185273) (lf 120958896275516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7895918115861830975622) (lf 102266661453876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 1135032458745348196) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 1152998479011119116) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8707800060372300988486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953313437) (lf 8486529178191163850776) (lf 12953313437) (lf 12953313437)) (node (lf 70922862567473) (lf 936847139790258212) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117020816129425608) (lf 140747018862606) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457393)) (node (node (lf 57727649128457) (lf 1008916278968844328) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731087) (lf 6936606350433440595976) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202577) (lf 8117459189826991996954) (lf 70926084202577) (lf 70926084202577)) (lf 1135014318951071772))) (node (node (node (lf 106507) (lf 94568469331996) (lf 106507) (lf 106507)) (node (lf 1515699) (lf 1135012667536048192) (lf 1515699) (lf 1515699)) (node (lf 8265136760400524181660) (lf 6936615359831718608908) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816699) (lf 130855843250256) (lf 17114816699) (lf 17114816699))) (node (node (lf 120409073885339) (lf 13423345728) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661785629) (lf 999897532694511624) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644005) (lf 8560226075896518934540) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889525313) (lf 9445795924111591833670) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 11208532131) (lf 9297933718055750565916) (lf 11208532131) (lf 11208532131)) (node (lf 56080328089606) (lf 16577822828) (lf 56080328089606) (lf 56080328089606)) (node (lf 68727060930667) (lf 8191246159524894654478) (lf 68727060930667) (lf 68727060930667)) (lf 3383707)) (node (node (lf 1044936279962468488) (lf 9298185926231953539112) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698586323) (lf 8190993954647226564616) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 8560289133987883630618) (lf 1007715) (lf 1007715)) (lf 116559910625326)))) (node (node (node (node (lf 1204363) (lf 105562445316160) (lf 1204363) (lf 1204363)) (node (lf 129754989961356) (lf 1008900882047959084) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108007568553951382) (lf 9127198728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 1071946878650023972) (lf 8389566565) (lf 8389566565))) (node (node (lf 351306061715726346) (lf 105564391079976) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 4362543129) (lf 138551887888496) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621479638) (lf 90169349013516) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224653501) (lf 999907975236206640) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684861595) (lf 16644735096) (lf 12684861595) (lf 12684861595)) (node (lf 139100905971869) (lf 999897532962947084) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870068535266394278) (lf 84671925010446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564759124213952) (lf 9445777921807710224476) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125905692598437) (lf 1135023664799907868) (lf 125905692598437) (lf 125905692598437)) (node (lf 647179) (lf 1112510067527876678) (lf 647179) (lf 647179)) (node (lf 1135037413930401964) (lf 8781713106670514438158) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1736899))) (node (node (node (lf 9597689991) (lf 138552693776508) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605737) (lf 116561655791668) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967087323) (lf 8560136001704948105224) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 9445795905419894161444) (lf 974951) (lf 974951))) (node (node (lf 3489890328) (lf 123156845821996) (lf 3489890328) (lf 3489890328)) (node (lf 11585104751533025091634) (lf 139652204839024) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025212113) (lf 122055186694156) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985951) (lf 1071984262045827120) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 98416625844250) (lf 12953575611) (lf 12953575611)) (node (lf 540489686490841128) (lf 8707601871202370748430) (lf 540489686490841128) (lf 540489686490841128)) (lf 3522875)) (node (node (lf 11745435815) (lf 900814494748737576) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 1112518865097424988) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 936833390257504282) (lf 140203773452463) (lf 140203773452463)) (lf 107212585173016))) (node (node (node (lf 92919001325703) (lf 136348770959472) (lf 92919001325703) (lf 92919001325703)) (node (lf 93091568025198314593337380) (lf 1117002671636545600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68175962783772) (lf 9445723832432693313544) (lf 68175962783772) (lf 68175962783772)) (node (lf 1121531563521933496) (lf 140750105870396) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416393353) (lf 123157382692916) (lf 12416393353) (lf 12416393353)) (node (lf 33539064504365) (lf 1144052852273938544) (lf 33539064504365) (lf 33539064504365)) (node (lf 8634112179769926238370) (lf 8560136003903971360780) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841377) (lf 8560280150977884684358) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15101075615) (lf 6346436651858344083484) (lf 15101075615) (lf 15101075615)) (node (lf 12953575613) (lf 1153019921904435236) (lf 12953575613) (lf 12953575613)) (node (lf 1117020815994978472) (lf 999877188910448654) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375481)) (node (node (lf 89464347826477860678582280) (lf 1117002670025932840) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7516856398) (lf 8190984947447971807240) (lf 7516856398) (lf 7516856398)) (node (lf 62129722695761) (lf 9445624763136495632410) (lf 62129722695761) (lf 62129722695761)) (lf 116559507161099))) (node (node (node (lf 1171595) (lf 13423050780) (lf 1171595) (lf 1171595)) (node (lf 2023609) (lf 123159531028576) (lf 2023609) (lf 2023609)) (node (lf 9298167940976408625308) (lf 8190993956846249820172) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 129757136912476) (lf 2072701) (lf 2072701))) (node (node (lf 8043492070650799079562) (lf 136352327729216) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557187765) (lf 1153019920025387016) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099005867797004452) (lf 8191345237617185357836) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926620958785) (lf 8781641085360360095824) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1351717) (lf 900818891990007836) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 108863664209968) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68727060930605) (lf 9445624756539425865742) (lf 68727060930605) (lf 68727060930605)) (lf 13087506460)) (node (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 6051225685288554807304) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8781713113267584204826) (lf 2007267) (lf 2007267)) (lf 116561320247348))))) (node (node (node (node (node (lf 286727) (lf 1144021519816441908) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 900822191598682156) (lf 33538124849165) (lf 33538124849165)) (node (lf 16376307922) (lf 8707556831907562078216) (lf 16376307922) (lf 16376307922)) (node (lf 2056419) (lf 114360215797796) (lf 2056419) (lf 2056419))) (node (node (lf 24191134965770) (lf 136349911810076) (lf 24191134965770) (lf 24191134965770)) (node (lf 1564823) (lf 139652205445246) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 84671790792716) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658419772) (lf 130856782774366) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378253) (lf 15302459492) (lf 1946378253) (lf 1946378253)) (node (lf 139100906021045) (lf 12013633548) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029942616103) (lf 8560289126291302236172) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304359002305) (lf 8781695128555888640080) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 450384154677518370) (lf 9297996768450533867548) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 114912455614601) (lf 135804450734128) (lf 114912455614601) (lf 114912455614601)) (node (lf 558507933760782380) (lf 9445669792535699652622) (lf 558507933760782380) (lf 558507933760782380)) (lf 13087637548))) (node (node (node (lf 1597603) (lf 1135014321366990912) (lf 1597603) (lf 1597603)) (node (lf 131404458745999) (lf 1008922876441264174) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272537) (lf 122054918258696) (lf 6510272537) (lf 6510272537)) (node (lf 16712114389) (lf 8117459195324550135844) (lf 16712114389) (lf 16712114389))) (node (node (lf 783713206178758790) (lf 126455112319016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526453) (lf 1026943874570682464) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8117306059743079727116) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 999913472794427440) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14832345229) (lf 15033303136) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401632412) (lf 1112518859728715788) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 62129454243941) (lf 8191048001141289992206) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408169) (lf 9445777922907221852254) (lf 3408169) (lf 3408169))) (node (node (lf 125905692565637) (lf 1026906484464451612) (lf 125905692565637) (lf 125905692565637)) (node (lf 1925325) (lf 990906279244038224) (lf 1925325) (lf 1925325)) (node (lf 69826572574827) (lf 8191093043734633545754) (lf 69826572574827) (lf 69826572574827)) (lf 15302418532))) (node (node (node (lf 11208351879) (lf 123154631360608) (lf 11208351879) (lf 11208351879)) (node (lf 504438345926295596) (lf 8265006138411358617658) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 16846151899) (lf 8781541966586139164680) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 14898937904) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 138550008840236) (lf 10268893319) (lf 10268893319)) (node (lf 138001528610971) (lf 1135030259722092640) (lf 138001528610971) (lf 138001528610971)) (node (lf 17248821471) (lf 891789696731316236) (lf 17248821471) (lf 17248821471)) (node (lf 140204578824415) (lf 8781541995173441486908) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14966841503) (lf 756688307798474776) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 1112518860668239898) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915977) (lf 108861181181966) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)) (node (node (lf 15503581351) (lf 900818892795314216) (lf 15503581351) (lf 15503581351)) (node (lf 7449747535) (lf 1112519965414375528) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983726) (lf 1071941381091885082) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 864776899690758172))) (node (node (node (lf 110512261243017) (lf 1135043458626453624) (lf 110512261243017) (lf 110512261243017)) (node (lf 9002857885867424759972) (lf 1144030866470584384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218709) (lf 9445777875628221857800) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 129755660517446) (lf 8523833403) (lf 8523833403))) (node (node (lf 3320549056651515281418) (lf 14228602938) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 68723570860061) (lf 738665109102297096) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 8191246158425383026700) (lf 7315693605) (lf 7315693605)) (node (lf 70927023743073) (lf 8707863110767084290118) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 105563720745112) (lf 756690506821730332) (lf 105563720745112) (lf 105563720745112)) (node (lf 1153027620231151800) (lf 16577511494) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 8117414147233648443406) (lf 16040960235) (lf 16040960235)) (lf 3539321)) (node (node (lf 101716168319113) (lf 1026937274548125736) (lf 101716168319113) (lf 101716168319113)) (node (lf 123159329734856) (lf 6051171642093026263048) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926084153425) (lf 8781587012478017601562) (lf 70926084153425) (lf 70926084153425)) (lf 878300894926897196)))) (node (node (node (node (lf 1204357) (lf 1144021520219095098) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 9150449846254446313516) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376054867) (lf 6936714436824497684488) (lf 6376054867) (lf 6376054867)) (node (lf 1859763) (lf 129753378816036) (lf 1859763) (lf 1859763))) (node (node (lf 918820095354028164) (lf 123155906297886) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2023575) (lf 125357748256868) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 7674539165976971395084) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768189) (lf 140753058660456) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 51129237069837) (lf 16913072252) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557138589) (lf 135799081664524) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108608643271) (lf 8707908114877520871436) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751841) (lf 9445804936808404729936) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 99517145063587) (lf 116561655595036) (lf 99517145063587) (lf 99517145063587)) (node (lf 114362699792520) (lf 130853897093168) (lf 114362699792520) (lf 114362699792520)) (node (lf 139104127590605) (lf 8781641049076476379150) (lf 139104127590605) (lf 139104127590605)) (lf 12483387450))) (node (node (node (lf 11074117765) (lf 13422911600) (lf 11074117765) (lf 11074117765)) (node (lf 130854635823246) (lf 900822192135553076) (lf 130854635823246) (lf 130854635823246)) (node (lf 6443155480) (lf 140746616209416) (lf 6443155480) (lf 6443155480)) (node (lf 16980549813) (lf 9445669804630327558180) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 125358553563236) (lf 12953526441) (lf 12953526441)) (node (lf 6510338129) (lf 8781388846397831544844) (lf 6510338129) (lf 6510338129)) (node (lf 9335178535360133824700) (lf 1044956066809086000) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 15301738596) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1153057303689166860) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243881) (lf 90169483231246) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424565) (lf 9445804950002544263272) (lf 3424565) (lf 3424565))) (node (node (lf 8412490009117514285188) (lf 9298275991627431346204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 1112518864292118608) (lf 1925339) (lf 1925339)) (node (lf 69826572574767) (lf 120956614574106) (lf 69826572574767) (lf 69826572574767)) (lf 16644137080))) (node (node (node (lf 7305658333200028598407) (lf 1144037463741677664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 417827) (lf 1117009268303659066) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 8560226073697495678984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 17180917808) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671546503) (lf 14228504622) (lf 10671546503) (lf 10671546503)) (node (lf 1126003273486450842) (lf 1035953266137808996) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564942032) (lf 1044912086343614476) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 8117504250012521594950) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365592719) (lf 116558434009112) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 90167939825700) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899561) (lf 127552879132686) (lf 136904835899561) (lf 136904835899561)) (lf 3408231)) (node (node (lf 26940786647049) (lf 8412580081105698816040) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302181903) (lf 6051162634893771505672) (lf 5302181903) (lf 5302181903)) (node (lf 70926084202601) (lf 8560136011600552755226) (lf 70926084202601) (lf 70926084202601)) (lf 1116978478823964700))) (node (node (node (lf 7379454317793297612932) (lf 14228324376) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 466983) (lf 9371954901322555981888) (lf 466983) (lf 466983)) (node (lf 139103053717661) (lf 6051171644292049518604) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 122059750096976) (lf 16980598971) (lf 16980598971))) (node (node (lf 120407194837147) (lf 136351925076026) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738221912093) (lf 891811141637423112) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497681061) (lf 9445624755439914237964) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590881) (lf 8781695123058330501190) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123158188507288) (lf 7084324429206577840156) (lf 123158188507288) (lf 123158188507288)) (node (lf 1630279) (lf 14899634270) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 8781496933888400261134) (lf 16846282987) (lf 16846282987)) (lf 3473789)) (node (node (lf 828755251310133384) (lf 8486529186987256873000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15034097864) (lf 7305550239107557474312) (lf 15034097864) (lf 15034097864)) (node (lf 111225898279995991999184944) (lf 8707854079378573721626) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 1026927928967725100)))) (node (node (node (node (lf 1204359) (lf 1008911878976176192) (lf 1204359) (lf 1204359)) (node (lf 103365704188044) (lf 109962706419756) (lf 103365704188044) (lf 103365704188044)) (node (lf 118211661586583) (lf 8707601867903835865096) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 990882084149395492) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 139648580960286) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 126457259884646) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 8707556834106585333772) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719069) (lf 1062952873400696880) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241624093) (lf 15302557796) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472861) (lf 1112503466565697548) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143526599) (lf 9445795892225754628108) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410592) (lf 9445732885811436437596) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229436579) (lf 1008922875233304604) (lf 125906229436579) (lf 125906229436579)) (node (lf 127557309112456) (lf 936857586157355078) (lf 127557309112456) (lf 127557309112456)) (node (lf 1135037413930598604) (lf 8707908115977032499214) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 1638539))) (node (node (node (lf 4764852231) (lf 14228676720) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 8265006135112823734324) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376104027) (lf 1062924286098276360) (lf 6376104027) (lf 6376104027)) (node (lf 9298276040562678857908) (lf 8707863092075386617892) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1879244818) (lf 105564659515436) (lf 1879244818) (lf 1879244818)) (node (lf 16711622825) (lf 126458065191014) (lf 16711622825) (lf 16711622825)) (node (lf 8657838173) (lf 108861046964236) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 1062971565098647600) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10671579287) (lf 16643981424) (lf 10671579287) (lf 10671579287)) (node (lf 4228243487) (lf 846775145766289422) (lf 4228243487) (lf 4228243487)) (node (lf 66527500738601) (lf 7674584203072756809742) (lf 66527500738601) (lf 66527500738601)) (lf 3408183)) (node (node (lf 3154452519) (lf 6641602578033813061672) (lf 3154452519) (lf 3154452519)) (node (lf 14832771277) (lf 1044956071842349148) (lf 14832771277) (lf 14832771277)) (node (lf 4649083970763082022958) (lf 130852219371546) (lf 4649083970763082022958) (lf 4649083970763082022958)) (lf 17047249022))) (node (node (node (lf 2684428294) (lf 1144039662764933220) (lf 2684428294) (lf 2684428294)) (node (lf 1466515) (lf 1008916280579457088) (lf 1466515) (lf 1466515)) (node (lf 68176164135002) (lf 8560280116893024223240) (lf 68176164135002) (lf 68176164135002)) (node (lf 1153058410315284712) (lf 122058407919676) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 1117019159479058534) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772475619) (lf 7305757406889440149516) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 8781587036667273412678) (lf 2105473) (lf 2105473))) (node (node (lf 15100797085) (lf 1026904285441196056) (lf 15100797085) (lf 15100797085)) (node (lf 96718788228421268288241712) (lf 1112503468176310308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117020816129425576) (lf 891790796242944014) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3482023)) (node (node (lf 89464347826477860678582308) (lf 1026930677478359080) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1712209) (lf 7305541231908302716936) (lf 1712209) (lf 1712209)) (node (lf 70926084202545) (lf 8191246166121964421146) (lf 70926084202545) (lf 70926084202545)) (lf 1144021518340046878))) (node (node (node (lf 122891) (lf 98966515908636) (lf 122891) (lf 122891)) (node (lf 1564857) (lf 1144019866925006912) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344028) (lf 7305550241306580729868) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846250171) (lf 140751448047696) (lf 16846250171) (lf 16846250171))) (node (node (lf 102815008776339) (lf 123158187999296) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810925) (lf 1044933528968298504) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 8707800028486463782924) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889394241) (lf 8191345275000580702288) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 15235063971) (lf 954858788983521308) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 15973376110) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712109) (lf 8560181040999756775438) (lf 62129722712109) (lf 62129722712109)) (lf 3441023)) (node (node (lf 1044936279962452104) (lf 1035920280788975656) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14295916691) (lf 8559928836122088685576) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 8707863086577828479002) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 837768496066019380)))) (node (node (node (node (lf 1335435) (lf 107215269527616) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 1135001672419770412) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108003719927611542) (lf 103363220307976) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 7305757420083579682852) (lf 8389566517) (lf 8389566517))) (node (node (lf 2877899257575230226438) (lf 13423149096) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 8120705081) (lf 139651399532656) (lf 8120705081) (lf 8120705081)) (node (lf 1008928926708973726) (lf 738667307924226060) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224522429) (lf 1044943972181000240) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832345243) (lf 16913170556) (lf 14832345243) (lf 14832345243)) (node (lf 139100905906333) (lf 1112511163147206668) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076843046387410583718) (lf 693632411162066958) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564758855778496) (lf 8781713149551467921500) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125906229469349) (lf 1008892085954936860) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 1112511167039520838) (lf 876635) (lf 876635)) (node (lf 9298226494919463764140) (lf 9445795893325266255886) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 14362894422))) (node (node (node (lf 10134560903) (lf 139652204945534) (lf 10134560903) (lf 10134560903)) (node (lf 62125695672361) (lf 1135017069340753972) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832853203) (lf 8781496930589865377800) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 12616958000) (lf 2040055) (lf 2040055))) (node (node (lf 2080579607) (lf 125355869110316) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 1144050659022061688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490653) (lf 127552744914956) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985919) (lf 1071986461069115440) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10671546511) (lf 139654620758136) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 936847139119169562) (lf 12953575599) (lf 12953575599)) (node (lf 540493534982864936) (lf 8781388847497343172622) (lf 540493534982864936) (lf 540493534982864936)) (lf 3375425)) (node (node (lf 15503532199) (lf 954857690277183528) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 1112519964609069148) (lf 14832738445) (lf 14832738445)) (node (lf 139654017663206) (lf 990876586591256602) (lf 139654017663206) (lf 139654017663206)) (lf 756690508633669660))) (node (node (node (lf 110511187370119) (lf 136352529055856) (lf 110511187370119) (lf 110511187370119)) (node (lf 103916265447589) (lf 1144024269400817728) (lf 103916265447589) (lf 103916265447589)) (node (lf 68176164134940) (lf 8707863076682223829000) (lf 68176164134940) (lf 68176164134940)) (node (lf 1153058410315186360) (lf 114362497499206) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165338640520) (lf 12080513076) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504349) (lf 630578718045208584) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 8707709956493916209164) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 8707854103567829532742) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12953297049) (lf 6420223628153316507676) (lf 12953297049) (lf 12953297049)) (node (lf 17248559295) (lf 1466416) (lf 17248559295) (lf 17248559295)) (node (lf 1925227) (lf 1044913185855242254) (lf 1925227) (lf 1925227)) (lf 3408249)) (node (node (lf 89464347826477860678565896) (lf 1135017068535447592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61579094270030) (lf 8559919828922833928200) (lf 61579094270030) (lf 61579094270030)) (node (lf 62129722695729) (lf 8117504225823265783834) (lf 62129722695729) (lf 62129722695729)) (lf 1026927928699289640))) (node (node (node (lf 1269899) (lf 14228357148) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 125358554284132) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 8559928838321111941132) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 130856648556636) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618172539944263818) (lf 138551351017536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187757) (lf 806222408020246540) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260004) (lf 8560280119092047478796) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926084087873) (lf 9445723872015111913552) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 29140078370853) (lf 810733702350274588) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 135802974158896) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792429613) (lf 8117504219226196017166) (lf 68726792429613) (lf 68726792429613)) (lf 13087522846)) (node (node (lf 59926672416805) (lf 7084360466799689891884) (lf 59926672416805) (lf 59926672416805)) (node (lf 8043744303020015894674) (lf 84671522357256) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 9445795899922336022554) (lf 2007251) (lf 2007251)) (lf 1026927929504596020))))) (node (node (node (node (node (lf 18692905713670) (lf 864793392365174842) (lf 18692905713670) (lf 18692905713670)) (node (lf 59927477723173) (lf 9297996777246626889772) (lf 59927477723173) (lf 59927477723173)) (node (lf 134155184283858) (lf 9445426594857286320136) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 120957285662756) (lf 2056403) (lf 2056403))) (node (node (lf 24191134965770) (lf 138548935098396) (lf 24191134965770) (lf 24191134965770)) (node (lf 2023615) (lf 123158725001312) (lf 2023615) (lf 2023615)) (node (lf 4649011904371877396558) (lf 693631311650439180) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 114852675792889672658288700) (lf 140752387571806) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878299) (lf 15436677222) (lf 4093878299) (lf 4093878299)) (node (lf 103916399599773) (lf 9396215820) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029808136231) (lf 8707863078881247084556) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358969569) (lf 9445777915210640457808) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 450388552724029474) (lf 900825489059872796) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 128106595147913) (lf 122057803939888) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639781) (lf 8191345238716696985614) (lf 139104127639781) (lf 139104127639781)) (lf 13087653934))) (node (node (node (lf 7158066364012550996100) (lf 1144019867797536832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104465350049934) (lf 1144030865262624814) (lf 104465350049934) (lf 104465350049934)) (node (lf 8120885273) (lf 127552476479496) (lf 8120885273) (lf 8120885273)) (node (lf 16712114357) (lf 8117504231320823922724) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 11275206696) (lf 1204243) (lf 1204243)) (node (lf 12416622761) (lf 123159530307680) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 8191093036038052151308) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131196) (lf 1044949469739221040) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832607389) (lf 136354475212896) (lf 14832607389) (lf 14832607389)) (node (lf 9298010295745849426076) (lf 1071955127001006092) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500755045) (lf 8707556835206096961550) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424553) (lf 8781713150650979549278) (lf 3424553) (lf 3424553))) (node (node (lf 125906229436549) (lf 9150611967044938924060) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679499) (lf 1044949474772582480) (lf 1679499) (lf 1679499)) (node (lf 62129856929839) (lf 10335158298) (lf 62129856929839) (lf 62129856929839)) (lf 15436636262))) (node (node (node (lf 13355835527) (lf 123158389456992) (lf 13355835527) (lf 13355835527)) (node (lf 504438345926279208) (lf 864793390553235514) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 14967070875) (lf 9445624753240890982408) (lf 14967070875) (lf 14967070875)) (node (lf 8121131113) (lf 15570108464) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429659287) (lf 139649520484396) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221082) (lf 1144037459111051360) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305041) (lf 936825693676109836) (lf 15101305041) (lf 15101305041)) (node (lf 140204578824383) (lf 8191345264005464424508) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105014032031887) (lf 116561655562264) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 12013830180) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915945) (lf 114358739402766) (lf 136904835915945) (lf 136904835915945)) (lf 3391845)) (node (node (lf 15503515783) (lf 810740299420041256) (lf 15503515783) (lf 15503515783)) (node (lf 5436465167) (lf 1153057309863182440) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946281) (lf 1153006175592513562) (lf 62129856946281) (lf 62129856946281)) (lf 116558702665756))) (node (node (node (lf 756688309476966532) (lf 1144050654123114616) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098981675520925874) (lf 1008911877164236864) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890928797) (lf 8781713103371979554824) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114833147) (lf 130855172161606) (lf 17114833147) (lf 17114833147))) (node (node (lf 3320675157441081655306) (lf 123157785346106) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 35738221977645) (lf 738665113665699848) (lf 35738221977645) (lf 35738221977645)) (node (lf 107598678076773038304280612) (lf 8560181039900245147660) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023743041) (lf 8781650087062056714310) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 123155906789528) (lf 9150341751067296202780) (lf 123155906789528) (lf 123155906789528)) (node (lf 1630403) (lf 13960110160) (lf 1630403) (lf 1630403)) (node (lf 15906726115) (lf 8191201123528620867598) (lf 15906726115) (lf 15906726115)) (lf 3375485)) (node (node (lf 128105521160357) (lf 116559507750952) (lf 128105521160357) (lf 128105521160357)) (node (lf 123159329734856) (lf 78074452492296) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926084153393) (lf 9445669799132769419290) (lf 70926084153393) (lf 70926084153393)) (lf 109962706640940)))) (node (node (node (node (lf 1335429) (lf 109964048818240) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 9298023798844391161900) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054855) (lf 7305649318299359805448) (lf 6376054855) (lf 6376054855)) (node (lf 1728691) (lf 846766893926055972) (lf 1728691) (lf 1728691))) (node (node (lf 918828891447050372) (lf 125354929586206) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361316282518) (lf 1117018065336205412) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195679) (lf 8117261023746805940236) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180253) (lf 130857722298476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569883) (lf 17047289982) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472885) (lf 891811141905858572) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407277777095) (lf 8781695091172493295628) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751809) (lf 8560289170271767347292) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125905424130211) (lf 109961632677916) (lf 125905424130211) (lf 125905424130211)) (node (lf 1044949476249747592) (lf 140749501890608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127590573) (lf 9445723835731228196878) (lf 139104127590573) (lf 139104127590573)) (lf 13087752250))) (node (node (node (lf 1105927) (lf 136352864755832) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 8264979113515059462196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8053768216) (lf 936823494652854280) (lf 8053768216) (lf 8053768216)) (node (lf 16443547861) (lf 8191345250811324891172) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161240211) (lf 95669054717996) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 1117018066141511780) (lf 12953526425) (lf 12953526425)) (node (lf 8657838175) (lf 9445471633052583362572) (lf 8657838175) (lf 8657838175)) (node (lf 9445872510601273245884) (lf 1062970465587003440) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915343) (lf 136354743648356) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 12013649934) (lf 8523358271) (lf 8523358271)) (node (lf 66527500754985) (lf 738668407435853838) (lf 66527500754985) (lf 66527500754985)) (lf 3473717)) (node (node (lf 8412526037914533249156) (lf 954855490582806558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 1071971072536854608) (lf 1794187) (lf 1794187)) (node (lf 69826438324327) (lf 122056126218266) (lf 69826438324327) (lf 69826438324327)) (lf 16644595832))) (node (node (node (lf 1122313) (lf 1035953271707844708) (lf 1122313) (lf 1122313)) (node (lf 1482931) (lf 9298167921729048674362) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 8707800026287440527368) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 108864268189756) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429708439) (lf 123156980039726) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 9150621013826612281444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 1062926485121531916) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 8191291226307494019142) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 1117009266021957656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588751483038) (lf 135800692277284) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108474212521) (lf 129751902421006) (lf 128108474212521) (lf 128108474212521)) (lf 3424615)) (node (node (lf 57727649128485) (lf 864783494948585512) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449862223) (lf 76974940848136) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913489) (lf 8781496940485470027802) (lf 62129856913489) (lf 62129856913489)) (lf 1116999920441557020))) (node (node (node (lf 900812294652502150) (lf 10201464856) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 516135) (lf 1026926275673751616) (lf 516135) (lf 516135)) (node (lf 139103053652125) (lf 78074720927756) (lf 139103053652125) (lf 139103053652125)) (node (lf 17114816747) (lf 127557308317776) (lf 17114816747) (lf 17114816747))) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723839311917) (lf 1112497968739041288) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081112293) (lf 8117504218126684389388) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590849) (lf 9445777909713082318918) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 123158188490904) (lf 774704905331245084) (lf 123158188490904) (lf 123158188490904)) (node (lf 56080865017927) (lf 15570722920) (lf 56080865017927) (lf 56080865017927)) (node (lf 1126030764565946594) (lf 9445579720543152078862) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3539325)) (node (node (lf 1044936279962468516) (lf 1026913081534218280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 49483795292178) (lf 7674485120582419595272) (lf 49483795292178) (lf 49483795292178)) (node (lf 111225898279995991730552880) (lf 8781641055673546145818) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 107213927350316)))) (node (node (node (node (lf 1335431) (lf 1026927930309902400) (lf 1335431) (lf 1335431)) (node (lf 129754989961380) (lf 1117002670294368300) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976533143) (lf 8781388844198808289288) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 999889283538354212) (lf 8121131109) (lf 8121131109))) (node (node (lf 351297264616030214) (lf 94569274638376) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 8120639541) (lf 1117019164847833190) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099679) (lf 8781343810401557757964) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719037) (lf 936857579513495600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569869) (lf 15436775526) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 990890333708189708) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407143297191) (lf 9445804899425009385484) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124410560) (lf 8707908158857985982556) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 99517413531813) (lf 1026937273742819356) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 1112503470458011718) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 8781695092272004923406) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1638595))) (node (node (node (lf 4764917767) (lf 136353670062200) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688745) (lf 864790092018352180) (lf 62125695688745) (lf 62125695688745)) (node (lf 6241869851) (lf 1071931485487235080) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8781650068370359042084) (lf 991351) (lf 991351))) (node (node (lf 3489857554) (lf 13423181868) (lf 3489857554) (lf 3489857554)) (node (lf 16711622809) (lf 136353669906544) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 114358605185036) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711701987074490430) (lf 1071978764487606320) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10671579279) (lf 16912449648) (lf 10671579279) (lf 10671579279)) (node (lf 8523341871) (lf 1112518859862933518) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642281) (lf 8117306060842591354894) (lf 66528037642281) (lf 66528037642281)) (lf 3522871)) (node (node (lf 6912548903) (lf 6862963506918730334248) (lf 6912548903) (lf 6912548903)) (node (lf 15906513101) (lf 1112516666074136668) (lf 15906513101) (lf 15906513101)) (node (lf 4649083970762813587502) (lf 140747824168986) (lf 4649083970762813587502) (lf 4649083970762813587502)) (lf 878307490654584856))) (node (node (node (lf 21991843241990) (lf 126456924340326) (lf 21991843241990) (lf 21991843241990)) (node (lf 1482805) (lf 1026930679088971840) (lf 1482805) (lf 1482805)) (node (lf 52782799994908) (lf 8707854069482969071624) (lf 52782799994908) (lf 52782799994908)) (node (lf 9445854497302812360888) (lf 129754989428796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 204809) (lf 13423247412) (lf 204809) (lf 204809)) (node (lf 35738222026781) (lf 1135043453861691504) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 8117414146134136815628) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 9445669823322025230406) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12953313433) (lf 1035911484695953432) (lf 12953313433) (lf 12953313433)) (node (lf 11806492703664705601592) (lf 1044933530847346724) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1049465172316979368) (lf 936826793187737614) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391859)) (node (node (lf 89464347790445215167578120) (lf 1035937876733116456) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 61579094270030) (lf 7674476113383164837896) (lf 61579094270030) (lf 61579094270030)) (node (lf 62129856716849) (lf 8560181047596826542106) (lf 62129856716849) (lf 62129856716849)) (lf 878296496611885096))) (node (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 1515687) (lf 9298276011418640646208) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811278492) (lf 7674485122781442850828) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846119099) (lf 122060555403356) (lf 16846119099) (lf 16846119099))) (node (node (lf 120407194820755) (lf 126456722931776) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570810909) (lf 1112516660436992008) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611234) (lf 8781587004781436207116) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926621089889) (lf 8560280156475442823248) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15235080355) (lf 6862999529118679597084) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520135) (lf 17181335680) (lf 127007083520135) (lf 127007083520135)) (node (lf 68727060930661) (lf 8707754993589701623822) (lf 68727060930661) (lf 68727060930661)) (lf 13087473688)) (node (node (lf 1417261) (lf 9150620980841263448104) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 8707502788712033533960) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 8781650062872800903194) (lf 2023669) (lf 2023669)) (lf 878304193998700596)))) (node (node (node (node (lf 1597579) (lf 1116998270033264704) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1144008871808729132) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 108860778528776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564533) (lf 8117414159328276348964) (lf 7852564533) (lf 7852564533))) (node (node (lf 86871016292486) (lf 14228455464) (lf 86871016292486) (lf 86871016292486)) (node (lf 3825541145) (lf 1144050658216755320) (lf 3825541145) (lf 3825541145)) (node (lf 1144037465621479582) (lf 6936714439023520940044) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139104664527069) (lf 1062958370958917680) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 123159664394326) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084401006900703232156) (lf 1044933529236733964) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870068535266164902) (lf 6936669404126758780942) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157563659344150720) (lf 9445795936206219739228) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 125905424130181) (lf 9150593952646429409308) (lf 125905424130181) (lf 125905424130181)) (node (lf 58280156708874) (lf 1112516664597741638) (lf 58280156708874) (lf 58280156708874)) (node (lf 1135037413527748780) (lf 9445804900524521013262) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 15033524320))) (node (node (node (lf 11208302727) (lf 117660831318102) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446957) (lf 9298167918430513791028) (lf 62126769446957) (lf 62126769446957)) (node (lf 16846135515) (lf 8117459179931387346952) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 13288128560) (lf 2089207) (lf 2089207))) (node (node (lf 5838675991) (lf 126455380754476) (lf 5838675991) (lf 5838675991)) (node (lf 105016045559963) (lf 1144052858045317244) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321437) (lf 129751768203276) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887647) (lf 8117459208518689669180) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 990890334647713818) (lf 12953575583) (lf 12953575583)) (node (lf 136904835916005) (lf 9445471634152094990350) (lf 136904835916005) (lf 136904835916005)) (lf 3408193)) (node (node (lf 11745419427) (lf 8412490009113151242280) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 1153057309057876060) (lf 15906480269) (lf 15906480269)) (node (lf 131407344877742) (lf 999883785980215322) (lf 131407344877742) (lf 131407344877742)) (lf 774704907143184412))) (node (node (node (lf 110512261111943) (lf 138551552344176) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702591025317) (lf 116561118363712) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890978005) (lf 8781650052977196253192) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056315) (lf 120959567364166) (lf 2056315) (lf 2056315))) (node (node (lf 17044376608787) (lf 138550545711156) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723570860085) (lf 630578722608611336) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 8781496932788888633356) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808625) (lf 8781641079862801956934) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15100780697) (lf 900812294920142876) (lf 15100780697) (lf 15100780697)) (node (lf 12953559225) (lf 2023472) (lf 12953559225) (lf 12953559225)) (node (lf 7449976939) (lf 1062927584633159694) (lf 7449976939) (lf 7449976939)) (lf 3424633)) (node (node (lf 92919941079177) (lf 1144024267790204968) (lf 92919941079177) (lf 92919941079177)) (node (lf 61579094270030) (lf 8707493781512778776584) (lf 61579094270030) (lf 61579094270030)) (node (lf 70926084186193) (lf 8191291202118238208026) (lf 70926084186193) (lf 70926084186193)) (lf 1035935127954047016))) (node (node (node (lf 1155085) (lf 123155772080156) (lf 1155085) (lf 1155085)) (node (lf 1466535) (lf 126458065911910) (lf 1466535) (lf 1466535)) (node (lf 69825498701911) (lf 8707502790911056789516) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492541) (lf 140752253354076) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8043618171440365453450) (lf 139650862661696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 806229005090111500) (lf 139101174472891) (lf 139101174472891)) (node (lf 1099008067021611172) (lf 8707854071681992327180) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 4759827492747350900800) (lf 8560289163674697580624) (lf 4759827492747350900800) (lf 4759827492747350900800))) (node (node (lf 55528357437477) (lf 9297969746852769595420) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 120952453488688) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 504463088763568172) (lf 8191291195521168441358) (lf 504463088763568172) (lf 504463088763568172)) (lf 11275427880)) (node (node (lf 33538393350157) (lf 900818893063749676) (lf 33538393350157) (lf 33538393350157)) (node (lf 134155184283858) (lf 693629112627183624) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007219) (lf 11006246948) (lf 2007219) (lf 2007219)) (lf 98965375549492))))))
set_option maxRecDepth 524288 in
private def p31721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42061008e70a0ff0f041e58f09040241f67ac8cf6a0f70fc4308507983a63d5283bc683200541d61e083990b021a0c7355073802e06b2838c017035141be3418580a0db0f041e68d46a0d719fc2c05069879239b2833cf5919e1415e1008f58a01f1afc1d183a50d2e410c2de813f038a3fe25ccce4f201e2e6472f86831cc92e665cc84c720ae2e627e9d0110d7e126c3218fd2a0cb190c830c0cf0839417e25d9057876a0faa829c1bb045140ae06b8058859309441644b9997323972812c3bd00f204948154b99a04a403c1e383c50786417c829906120ae01e433d81430146027c022804317321a0c5d18ba11de241947794b9982862e645cd8edf1dc241967fc8225098a1afc38c816d20c70adc14750619db21a0c772505f87860f1c8128079201e19ec1de81251fca35cc815d02b200d3f9621d8fe4a0bb0ecc82dc56d0ad6184282cc1430d2d415e33f86811db9415603d80a2a0a735dc3418d70a05f3fe414786530e3d4096812902ea0a33b9c76a83cf1d9d3b9e1e283c31dcd413e25a8aaaa09b12d422a504b876a131c1f34697898a1a5a824c6c9093d411e01580db03ca01c2822c5fb0c0a1ab2821c6bf0b81410635f9011207f1c6c24f871d0cd61884356503d8cda0b2281dc36b0c2140e6014808ca06b046481a808ca06f12ac22c5035874603ea819c4cb07d540c60e98bd4a05f086c460502d811a40ae048802d042d40a626083eaa04f0e6c0425025840207fc674502380763dc2807d00f0732160473250218942407e221901d8c86107280dcf59196940667ac8ceca02f01ec8038009013d405621d849ea027091410f80a2a02310ec35f84bd093d403e72782011cc91a9e31586a6a01301e4804500d80f64022805c4b907c1402601d809ea00f0ef403d9005824a0232801c2010b0140062f583e09fff0e8c7fec6430c7e126a328c6510c211a5e35f849e8d1b1a3434b86109ff7080c7ac4ff986ba0d8c1474ff787420e9c7fac25504a6009a7f9c14309393fc61ec839708ad3fbe7f78ff1095a12cc78a4ff19fde3bf42538f029fdf12bc25c84b51de93fb679e837e9fd704f40a0828e9fd30eb424e4fab8196106a434c63f068e3eaa367c63f0d9d218e15a81f28b5b198431c86d90b5a1ad2413c24f0552099a163c251058d208e431886910461b5c41348698dc61bbc4344fe784f209d40a74fbd9f7a1eb27f2c4bf08ed0b1e1a282c69fc70d041b246598c7a19627f0ccc9020a36f27bec63d1ef9197631e865c9f7f089c0e285bc8ee33efc3b84f538c7a3d4a15ec2b71ea5092e12580e105793f7e12582bc9fbb1cf43b9c7730ee13f6e31e82b50cad3f6621c812f01c93f5e35184769fab0d2c1134f7d8aa23df27e9c0cf07e210723a1c7430e8a1dba396c7610e591ce63b987389fa306ec113827503dd3f3e1a482269f9b06f428e4fcb867a216a7e4c4e90c213e9e31e82b51f4d3f1e31e854d0cad3f1631e8fa690b706ec113481f8c0e1aa2399c34b0b7d1c8e391884510b61bec40d4723903e1c8c37b88148e471be437d884483ab075413887330e451cc608a8c8e8e431c84398483d8c7e199c3654811907a1b8c4084fc38f8a1be43e54fc1849e0c3c152862d04cd3efe3b9875a9f7b1ec437787908e531d54394475f8ec21d7a7ddc6290d5109ae127826a9f731ca43aa87629f6f093c15282669f6b1cac3ae4fb38c5a1aa27d8c7210e853ebe31e86270556195a7d6c4d30a391cae3b5872a9f5719cc3674fa98e821c9e3b087269f4f188432b47538eaa1d4a7d2c609051d21263188268903f207c37e88489f47034c1474fa184a218fc339861084cb093c1324269849e09a2433ce49041232c2431c86310ce1b7440f42bb841638f2116c66304960aea115c22b050608b27cfc2b31f353e7606080dc9f37031c06e41c982e607227ccc00304b202da7cbc3f108093e5622080fa8d5f04e409a80ff04a20b24300828e84c7093c13146ab8d5e17e43554f9384a219b41664f918c86031c1f8841a9f1f18f4311894e9f1b094416349e38c7a278a27fc6410382135c28d44f989f217ec27f4ad794e22b5c36e8ad89f170acc0f94f89805a3d027c3c07904220efc016808e9f0b0ab40f98f8385060d927c0c2b10cb90dfe1b3837e9eff18f47bec2b50cb93dd67ba82850da1102615682b302d9100620085fd08113dee2fc860707fd3de612a80c91e793dde159825501823cf27bac63f0836181c36541f5837a147a0f8c1f104ee07d24a7c2b50cb5252e4a5894e9ee70adc32e49e3856e196a4f0c9e913c6108c4f0494b9296252621189489ee301ec0504f6f8c4619527b6c0cf09320d3420d86070d9d3dae0fd8f589e8301e47a04f6989be15fa7b3c1d100a93d961db8025003a3d8e2b283b29ec3110c3084f5f8aca16627aec2211ea13d6e22383b29eb301cc0414f57839a3d5601980549ea7188432c4f5180ea02627a7c2b503d93d3615981ee8eaf1dac3ab4f4b8b9615fa399c7730e653d2601a80989e8f07a40354f45876e0fa279fc34d0cce3cfa7a1c0d9051d3d061dc808e9e7f18fc24987030d9d3cf632081bd051d0b2e1a3867305953cee0c7819f004d3ce631f85bb15ab071429049f79e722b5429989f69e73149429489f89e6f06f428d4f358a4a133c2734f33818e106a798c4cf0a113cbe0c58199004d) (ReplayFast.packedGroup 6 0x392853c13901fe0b243a286070bf2101423c50a5824a0ef404850a38cfa17842c250a18c1613f284fc50f06f542762538456a137010401350998cfa17842c050978012027a84ac75700cd424e0188f5ca1030eb42de4ff382ea3fca834c6072039415e0b98026a0a3111c34b503f8d7e1c6a81ec437073d40e6089808681cf10dc05480e6a04f140c1b95025881e3dd2802c50f0b7d3ffe01880969fe713ac28584da9fb300c47a84fcd808e02927e3c673068e0b227d6c2210b591da609787690006025a7d5c50f06fd3dd601a83709e63011c04f4ee788160dc2357c07d0d5d252630090808ed70f041ed476980ee3f623aac63f1ee91ade21489488c9b18ec79845098c76142231bc6370c9918e631c86b68d6b18e435a40e780ee039a072c07701c9026e03a809a84b7092412d409d80ea027204bc075012d021e03980868e8b094481e439b87360f04773473b8e8a1cea3a4c7550e911d663b587688e8f1dac3a345f58eb217d27a4c119011a0e8c07d45ad879a01d47a442bd8c7a0af219bc3370b593e563208fcc9f1f0fe47d54f81856a3f1a7b9c6411f593dbe03e8f949edb18fc7b64f378c7a3dca799c63d1edd3c2e31e8f80929f18f44a741f58c8207d207ec07d01f903e603e80f881ff01f407f410180fa04021c0c36707010dee1b3837a814b01ec05246cb8c7e1b2a167c251059d0b3612882cc8da718fc36946cd8c7e1b3207dc07d01f50ff61b483fc812301e4048409380f2024a045c0790115196e31e865a8caf18f432b46558c7a1952368c63f0da102c612a80b084cf093c133451d8c82147256ac64115a9148632085208a33190428c4f098c823cda28dc6410a35147e320851e86fb0d9c1be44db86d6136a0bcc25302f1027e03d809e811f01e4047408d80f2023276ac6431e65106632184188843190c210441b8c86106a20fc643083d3b4e2a68f8e9d8f01cc08280869d87192429e4761887e1d82639c649126902fe21d84bf1fe5026601a807500a6015404b809906e202fc19a81d5836a07525d8c2091eb12e6603a8053012e2cd606a812d02cd1d5e01e8756810301cc0404757807e0a3a39ac079077a401214fc0d502cd075602a8053053e0752356c43b097e1272042c079077a049481c407181ae014a037c06f001201c2041c083010a3942138c2710bea1d5c39a4085810a0f042f18ec28367079c14741ab8366003c0d540a180f6011411180a081470fcc22640838106021405190690d591d8621e861080a3001402846ad810a020c0518e5c873741441e483cb1e01028e1e083c30bc63b92041c085173201ec0a1809f0086011405180850ec2020c78584c5010a2cd41e58baf1e122ec47fc85dd1e0a40fc2628ff902da1b0c35d828f205e102415b86ad0bf618a456a85548107050c1cd9011202e2cd41e58f0919ee08040414761810a0f043b08b3497332e641e08c729adf416c2de4d6b83d60a3a6b3c011076534c612c80b88e6f09c43a2873699b3156c2ac84d30a4131ce73a85e11ce12eb601581e903652e665cc8ed30bd63bca5ccc5e10bc63b5a59acb351da60f147784b358b96178c76a408587322e641e483cd010a409466c8d671ad62eb46b28b3518e60ee469890291add2cd65cc83cd204a33645d68d65166a35ac1e48d67079635b4042839904063ffc6b7cd6f0cfa16025d6cb99079a409466c83c9175a359a698c1f703fa3e246984cd9a04a02145cc83c9204e040c82b902d19b2422c0898ec6a0af409c0819057010942461018cb2a04f40945cc83c91caa0214813908f877241be26183eaa0cf066c0f8504186d20eca813d025196640948138e56a04b02145cc83cd079240948338d9104020f241e6908b20de361a807c115020e348a7ffc4c320523ffc8079040859709441655083a10633ec0878c90a107042c08b8de8a0af130c0a1900d02ce05ac1f582af09860e8c7cd849ca04b02145cc83c920ce3a0c1e490250732080482b83b92066420a846c6710d9d415e1e4902504020f2482b906f19f54096741902504023d6465d508b876a131c1f55067810a130c8099066a1131a0482750678436422483388c0a1130804460508783fe3d62842cf591a2d420e2c0867f0d063c52830c6c1044a1702816c3b900f240b2820c6bf208218f438e50418d7e410438d871d0c421ab4303844520c2126a837c39920dd4206302856d0a3a171220ec6430bfa1072836c8ff11ea1b8447d506783fe32fa813c203204d40d633d8580a0270ee41f54bada0be02165cc83c1010a39423b0c1431e1502165cc906d17320f241e0906717320f241e08e6d17320f041e58e73010a2e641e0908100f6404a042c07b010a027c0048015206a028c1128b99078242041a9876117593c2e03d809f0086131435f902120b11d867c683990ec216025d6c07b013e010c5d68f0b098a1afc82c84a10886107283fc6530e391d8616c88ea8e9f1d843a7408597320f241e0808520cf050c7364085973241fc1e483c1010a419c835c111022a33ba833d067022233c2833d083202241ac8335083822233d2835d081073241aa83ac16b02ce0abc1b25067822233e2042cb99078242041cd9083173202141e0908120e902161e090810792419c1e0907f21020e6c8089083078242041cc8581078242041cd867f010a33e2841c08519e9)) (q (ReplayFast.packedGroup 6 0xc47b3522980660dca913c103010148961f89223819e106a910c4f10b2d487e09b8f30a43b050c798521b8d36165a8acc43b097a456290cc3b9221d4476024911ca42f17941f043df89720f7a90ac03100e1484e1b383b29fff0f1c7ff5211808e0df2907c0c7203948361c68900a41700248915209878a481e2eb83daa23303fc88c80faa40b00840d75203a246019a900c2d511a947fe1e68f74a3fb04bc7ff51fb822208140434d39a3f634e426f8d3aa3f7138c2728d94a3f3106c4a551f791ba23e416988eaa3d30bb417982e1145525ae4b58a9712d20b4c4b64a9792d60b5c16e89fc93af2a5c4ed852b13ad280e1e191ac93f7143c2df8227008e106c1c0496b92d627ec1748a02a3cf094412791e8993f47dc8f38c9ea3ef47d415d8cb0a3eb337466751c5a38a3312105ca07041632fc1028e0c8417281c103820b1935281e8fa8a0f14020b4c50351f5a3ea280c16f89fca3eb0b6417589faa3e708040fe8e00a3e3030c0a751ef818a030401351ed878e3f628f5c1270d3a11d28f4c12706c21a7419151e7840633723b4c3d10ed147962748760a3c700c401a8bd4a3c306bc2fd82669d2b14541c04e218c6609a2707c20b0412383a66eccdd1d2a081470c4cdd83fe07ec7104c9f993e33748efc1f9195532a665484e51a19477634a862f08e93ea61968235036a3ea204ec035079a0272525c2f705ba292a8edc4ad23b30f0c1ef4c9f840607f41008c9ea3af0eb41d18594a28b18648a251d58e421dba3a8c75f0ea11d9e39c8766952f14dc2968a96a3a70eb48e8c6410c7e16f28e7c0a91a6147360188054a39701241bf51c982220202551c1071ca1252e4a586b715432a8c2128aa88d6f1adc2138aa0a38f15047b94a8f8eae01b2546d1c7151e2a3429a8a98951f14cc29b8a8ea38f27644ed853113a947162078ccaa38717a43b551c18abe0f141cf51bf825a12728dec02900d111ee01a8372817b02f47ac447588ea0e8c23d51bb869208a28dcc3b9011946de1dc83e89e9b01a403581bb1e9946d6006808ca36704747b751b1888e04ec24e40e781ce02e416f845aa35f1a0c22d50ab886e42aa853c137013d0cd609b900c83ab429c07d40bd80623f6404b805500a60cd405e823103a946b625683d8a35712cc1ec51a9821a02027d4c2991f51167e36886cb04ea17e432c45978b2e0e942cf51a7838a146a8d2c44701f9468e0138ff5037e0a3a7d4c1db1f520d628d0c6690cd60eca8cfc009002e06c28cec225028241528cdc38700823eaa8ccc3bd024a11ca8cbc4e10afd46560238f70a327198435a51918bee180c202518f8636209a8c6c62d104d2a2e54589db13ae149c4ea4a8ba31a14d42978a8aa31b2a5c2948a8ea3170e641ed51898bc61daa8c3c3c707b546162b2859aa307199c3675181876e0f9281bc435206d45fe21d83b2a2fb0f142e783daa2f70d343695179896e174c1eb51778aca1652394c7290e5d45d621d849ca2e70eb42cc47259e6a1d1c3925171897a126a8b7c40b093545b622080fea2d704348b4c43708ad459e31e8554a1f3167c2cc866921f143ce22390f2a2cb0414040516386e2109405a51618286027a8afc699099211dc1d68594a2bb182c2b7515b878e0f628acc69908e1455e0a1849ea2ab12f423b505d86ce41728a9c5650b814536318914c800b061400280549e9707f47a5414b8296027a8a8c035079a025a8a7c40f091145360d18264a2971afc2de511581fe445407d514983d206ba89ec02922793d761e98f5ca28f0ef489e5145852e18da8a1c289045144b68968f6ea27f44fc05a514188ee11cc31586690c2144fe0018052868f19cc1a386cca27b047c046513b8eb21a1289cc033204d44de0e084d702f13d2e2728f4aa26b033c20f4f4b8abe3d2a6b5c1e31ad544ce1e7839ea263052c0a6828ea25f0fe480e512d828e0ecc07f8675059144ae20983fca25310441fe5127832a009a892c043008a0a3a891c017035d448620a83fca23f0d9c7b1511d80960a3a88dc9bb0a6e285a88cc3450591445e2b28f5b80fa3d6a88ac3450e89444e0e88f54a22312ac22a510f80520232886c50f0aad442e1df8211005a024a884c6991ea5438631390e0a16300ac85851078c4e099a882c40f21f9026e1e8812f0135440e0a1900ca20302847f5900ca1ff132423b50fd8796140c1b750fb8ad243e62b38610a1ef166c1d9867b0866116a87ac63104d543ce09d80faa1e306a40d684f504cd43be01080a70352095e12b80b6a1db0dcc10f85010b7d43ae2078370a1d31d8430885690765439e03d90d98aca13c486c50278796409a872c565200943461e890d0a1c705d428684daa1c30aac32c50df83e2227286ec0210359436e1558266a1b33fcc86a50d7889218423a6c74d0e8e139a86ac3bb0b2a410634f868f0ec2410430850a9820a42a2869c113010143460978096a19f1a4c30850cd8776432e34c8594a193073406b8056a18f14041b950c5868e19cc3694fc989de3f22861c4d30a35430638086a8a17f027c021828ea17b00a4047509387a6424a85dc1d300a9039621c80e4a17318cc41350b7886a115a7a1c0db1e8542d620b80d2a16710d484e50b183d2019a857c401123942b61fa80b08d2f1a5c35f908089371afc24d50ab8152042407240cd8192033401350a98152) (ReplayFast.packedGroup 6 0x1afc8405391806601c29c7d1ab1d314206840849aa2df10cc8b7538d8cea0b329c5c37d0702143c1ca53898a2e0e029c1c103270540ae0e6902aa70f0f048d5538581ae10b29c1c0d7227d4e061e19362a6ff12cc1f05155887645529bec6c50cf11d3601081b08a1314a4267874d0a114d762f1935ca6f739cc7a58e04a6f305cc0d75377825a42aa8e0c077086e47029bac55f2691450e1429142a6e701a4858838aa6b713949ad53718156009a9b7c24f04a606ba9b6c55f1c953bc61e283c11de14dae1c58908a6d3093c12985ff0c1a13dc0d75367a02234529b2c1e503be0a3a9b1c55f26454d86061828ea6bf178c1ed535d89ca07f48c5857ea6b7157c2bf5359839e14e29abc5db0b923aea794c5d70bd23ca29aac5e923b54d4e01081a8a6a305341128fcca50305249408100a69f08940a680a4836707840d9534d815604020e4c51103914d2e22080fca64701dc991534989ca07f42bf51bb9e6246ec8ca52ff877a4bfa9a3c07b007600ac7fa53458076011c1c85127834e449a86ec00d21b94d0e127825303614d0656a83830a354cfe1028e048297010c0a5533d886e043422c533b8c7e190c0a184a2a6730d9c1c78796a66f0e8c1d6859aa66b1904321804707014cce09b80fc87bf0f142e983dea6630444043532f878a0f0c789532d9daa183c7a1532b895212dc63053298c820e02993c38b00d543a61dd90e8a64b1594821532388720e7a990c3c507823b7a98fc437086a377a98ec25504a203fa7b7c11d026e4a047b7531b83ca019a86bc44b21ad4c661d183ad0b3910c63248430a62f18b41335315872a0dfa989c14320a94c46008802503514c3e12e81aa84cb18c4132530d82360b3a985c5f90c0a13ea85fcfeb217d4c261c08390a60f190c067828ea2cf1a6c8c1424d8c82459a124c5d30ed5061e1268249030d4c161dd86a3024e3f9295ac6b3127147a6266816aa07b01dc81e51978c364ad21abc6ef06ad2a5e8f48a96a2bf0eec8af4fb58412465a14bc2971f694c0e1dc9032a55717a48c348079e66201a93ec4c524f942d637592aaa04b0f348124e0f8406383a15dc20305751ade06a86b68093012485a52d9877e4b620dcc525037148f6015923c88f70f3423d51eb899247aa828c13b20a149c61de9270a5130c3494452a7861e4a9a980c70d057938861548e20a31f18b48c74ff38ad63fca7c7c6431f1d3e063118f80927f24f447f86ef127d4a1e1dd9286a5ff110490952fd83ee3d6297dc3831e894be61c48f44a5ef0f1c7ba52f589864b32979c38507d14bc6220811d08ed4bbe19e822ea5db17f432c52df8d464b7a975c1e900dd4ba621a8488a5cf0e147a247338e6616f2972c38520954b8e26985431e114b862ed83daa4530f0491452df8882048423c43dd878a173c1ee52dd82360afc09c80f8a5b704ec223811b01f54b66109808ea5af15942df52d58a0616ca854c43921514b4e80691bb20454b461e391aaa59f100443e52cd876e0faa5ccc0311731118623083b2a5970f0c25483d8a0770da481d512d801a004489652c984221672963c39707b14b163128654a5870f142e483daa58310d41e4839ea57f124c36752bd806643aa95dcf5100aa08dc1ed52b987e21062899c43522654ade2ed876aa55307ec0434fb5a5523ed48a25097a12e46e282bc3670096415a875c3c921d530e6089811118711a1e33186868c9b186c33185770d0906e60dc85ab0c994ad6177857d0d093f7630b85350e730a8431b414f819e053a31ccfdd0c7108b639c822ca5673d4c2ca52b184824abe37c8e4ca55b0d0c11352ab8c2a14dc31b4357853a185416c866306ae1d0c34252a98c32096a953c2a5254b18b413252a38e1e0ac47a952a18c92343294fc12725294a763108654a5370d2c368529986860b3a405c3430b81201e00e800b21c23dfc0d747f5900e1fd4175880aa52f1ef429b87cca52b1a7423b5293854e18c40ce8268a5230e0c7d5528d8c4e4a32947c5e907b54a36155865aa5170aac3138264a1db0f348764fc39f861f32944c6331f6d463603e807902be463409552878d46166a7ebc1271fad46361d783a70552049c133918d0c6611c2942c36706d2483a941c7a10f3e009a7f1c2b10e123f8a7a4c1371e924a0600a809ea4ff18944f1527d8d86051424f527b8802244a93ccf371efe01ba93bc2b3051d1bfe1a986810dfd49d609b9008a29f10d48a7527380524902938c12924c949be25983dca4db078428981c8a4d7011c013526993c605ba8fec3d123f949960169264a4cf00b4106808ea4cb08340495263808e3cc41be812d08161222930c4c307cd497e0a19016a4bb0aa4131525b808201aa92cc3ab004d41ce0049072a4af005c27f837ea4ab00d48135253870a4946020837ea49f134c28c524d81aa0162925c0d5094a05b2924c0d502c9491e0148f40a27b0ef489e5245815604d407d5243854e098a920c123011548fe0238faaa47b077c0b981a8a47713d427686108b6b3dc410f85b4a473055479851d9895247628b9c3a322e545e61e29178a46f0aa406e5235808e14541bf4097879a025a919c3c507b548c62b283bb22fe42341d9522f89e20efc1088f5ea1db00d48768f50a45b06b40d5817504c21842915c3bf042602427bac4b907b1025e01a8f75012e46fe20591be9ecf))) (q (q (ReplayFast.packedGroup 6 0x37e68ed8e8296e700ec98d8b7298870144881839526c617a4621907f20a23c5c8d48df8a6c7050c9bf935b008e3f341bf85bb1cf612fc80a535b8ed639929a5c03b26364402991cf5900a13da62af85c71ed14c8608e934aa4eb0d8408d816885ff0cec17f8744a493047422093328ee314d44d2451f838a147a35ac7710d6947060938474a14b4824747502b9ed63832803c2a5051d3d261048dfe96bf2d745af910096e72dc45b991009e8f48241ed83c31e4d310e2f585e91e5526c60158f468b4b07ec706420d805a08321b9c04706fe020e8ca81c5237501460288083188636ac03bc3731e9101468158c4300ee002401680290106027c09690ab1cd642940fb8e411842035c70284e500a101de62180770106401c81591c11e624c8492485a5086e4dec4d85249a00e39ac72084372012308492492751ca1492604f802f014246740918b6916ce381485f81cd06be492402b53218106310c106902b200e3944735843724eb043c8d751c18106310c0969007215639aa815c0831ce13bce1e793229d43035c6e3c1090169194625f843b209113ce2878ff3097e10ec20b8411093e1b1430884f30ca1310e0418cb693633aa49cd8e968b4b389c77d8f4b1d4515ce25581ea885f0f3c9b141858b96157c83b40e38b761552041c42f01061694779818501c60024016837322c247042568573214a310c8ed85c9270115ce0fb85731b8a36842e4935a8ae74db42b940b984b2041c05c457387864c8a071c5a51de606147a4900724ea401c7a485a51de606140278143243a0e346e3804f071a3ac46de93210abe038a0c2c1850012458472284ad009e4e14205840f271638fa0c2cf4913623a841e184ad030a10d48ed84550ae64c8c6d34185a00e013c9c2840b081e061474c4ea1a00e3d2475593b91b7d26c68038f49009e48741c689b11b8f12cc2008a7b098a3a841eb85df03d6371a750c3970782115433e8ea09363401c72140e380ee100406b80a913620e7c07180b49de716947798009005a45849ae85e323b63822779c5a50bc64dfc2d285e323b64ed48038e768b4b013c779902b00120dcc8b08dc31d6a035c03b83c3095a10e4216839f0816103c8ed8e9f1e624e2c0968ebd0b4a122a815cf49200e370c9dc8eae9de73bcc004802d22c2280c8158e349de7280c77953b7878a46aa779d0071e924edc7798df5277312cc0848ff09de7013c90e838d23560f04259937f120617ac2628ef2a76f3c449dad161275f00bc038538183d637128e0ce171d6e36fc27285c90abe15fc8e081f7214a3aaa9bac4a903d52d0e10b90a486e7002485341eb886e042422b4083885e07ac1b98b43010630dc2e49375001245848ed8c32a6eb3d248038bff238230c2041c1eb06e62d0c2f18083001200b48b091db26e9020e0418372a69340742514b43a20600a40428f49168649d6621927523b6172472552759b7e470475b4c439d5636f49c08eb0968700a47a48b430bc6440c8ed8daf23823a125a1cbc9010a440c73b437383d630a47248085220639ec7418e8f0bae47620f5c1eb1686306c050919d007600a4804813d1886476c2ed8b5f16ba0dcc7234c43a20639125a1cc35010a402493a8eaf025a42ac6e141eb83d6178c5a18083001245848ed8c2481072d0c62180470106178c93793ae8107178c1cc83c12692020a9d7d0071845310e2f191db013e04b48b090071e92300c8558c5296872d0c5e4c3c30bc612b41eb4b43a20602148048e77025a49d48558dae86e73d0c6b5806683d707ac1b9800922c2027c62e812d026e0f0c2568c0508722d0c244437383d60dcc62e8bc9005e011c8758c42979307ac8038c571e9230149bb809e9687102c9c5840f18850dce8038c570966050c90e9161188600bc1e0837307ae14042f5869718d107ae050919d007600a4042900924ea04b409e8b4303d64ebc2f585e9276a2f240338b731ad52f267a1815902ae18f431f871d17914ed693a9009025a42ac6fc53af83d647648818e8283d700ec88180a1233a2eec7888f43051e019c0f593af1e2d4ece27c892ca4833ab474c85031d61020e0418c0f041b0834920537598264dd462f53b18c8618fc2504bb984021a0c2c24b43968642ac5dc53af8bd2476473d539f86fe3cc42898141027a4d9e6b58f4300dd44fe2ef900a885f10bc658507f82864042801cfc1035d10be9cf936707820f141e1907f0bc610bc9bf8cb8885f4e7c9b383c507820f0c83f85e307324ebc68480bf0816402c9ae85e300e2035c0018059016e10bc89f81d3052e0bdc80153afa73e4d9c1e283c1078641fc2f1900b1976050c8088cc2a0ff013c5928b231a2633a468380472716050c9a884171f9a088c14793af19fe4dfc2f585e91a2a343426286bf1ff241fa9d7c143202234549d6c5eb20154d9e9af93668ca30a3c0d986510aa94d9e9b391ad1a0d4d9e8d58cff028648247ba93671a254e7e9cf8bcea75704dc8d9539fa73e178c88193a9a3b632ea9d3d0b904ce18b423a53a580f60d9c8ca8f3102823fac8d181c527473e3c1c0537380764c6c015937300ce0d9c99a8f3103be4d1c7f5531b8056036c98d53a1867a0d929cfd1031406341a0c2c047271501460e6805103094e762a08380a737157c1e5839ea7330734002539786821b429cac5c91d6d4e4e1e183d8a103) (ReplayFast.packedGroup 6 0x744451425384a6093c016821103512d8e13f82730a4607cc57481d3114d2ceea198b631676461c5994b639efa4aac3b58b63232a2cba7bec27f04fa089c7be8b3b84a2434c5c0924922ca2cea7becf5903ee2d84a208b6ba1a62daa5c8c20f28812dbe2788b6e87c30f849198b7487c32dc41f0856504fe09f45c88227200a2dba5c8d21d16de271e2b2827f04fa183c14089fa87c31a5c5b883e11f3e271c5a8c1232455271e34b8f7d04e609fc0f6824f0ed62d44a1b8b9104b2271a7bec69716e20f847be82111f3d3df67be922f1f3f1dac5874f7d84fe09cc129824f03e62c7c01681a887c30f843b58b62929b07fc5ae43e1a89e15942ff860f049e3d640fb8b6f09e2143ca1d919f03560dfc1c08f7d1f3e101455b894d08520f82582c07b04a609541b3926a8d2f2c14015944f0d2e50ca5bdc56516db0eec8bf4b0596e21a5c5828b6d16f617fc307807b00763fd4202879a96f7513c57e4b6d8c1e0a045b68b3300f64d1c881909b08422e1c5bd840f0f392db68a48b6f0bd20f6c1e18b2f22062db2582cb710d2e09fc13e827305025124582944b289f2d1c7ac544b878e1a5c127820f175a5104a19944b289b434c5c0544ba51e2dbaa24c69716ba09fc13e827305022d847ac8b04a293094c12784f122911a5e2ff860f010a50d42038b6328922cbc5ae869716d55126014807900761e6c7fa4697878200d47ae915108f60f6c9658b75025a14042f58b6d0d2e2dda46dc8e711b60b7c49454478232443aa22c78d0f120b4c3c8544391c6235c16988f2a86f50dc5bd544184a2093c3518127064d50fe34d8214968f2d740fd8b46a87b241c2d4890e80c31b4c38a405b80c2016c013543b84fe09f430782810a1e452c4fd4b61a86607fc5b04bad841e13c45d6543980524b6246ac8d511c20b7c47e543795da07345a84a3185d60b64518543580f200a484d543384fa09cc140827f16093e667cc8070a8630eec88f509b84a609541b3909aa503111c940498b93160b7c4c0542f91ce236c16988f4a85b21dc43a82d310f150ae220931c95f32bac2eb8af8a1f30eec87c869f0b2d50a627790e8a8435084653468d8d1a509e38f871b0ca61b0c147542589aa146aa11c6310c213e5e3178f96a3cb13bc8f253a783ea493c27f81aca28f19ec38a512d85524e9a02cc3bb00b12c061de807b228e110408f912c934b1a0c22e497d934a25940c0897c8fcb1f940c087ec95ff2c0457f828e961334143248d0a960b2c24582828e817302a405c54218d6632ba5ddc3c5078634225a2cbbb21562d12a0fc435021a115a0c4c4e3031150760828dcaa83704f45b943d78bca0f5a9e8c13727a1207e2fe881ea8330f7c72d535b80c64d6aa0bc69b0255505608080fb02360b22a09c4ad07b9016635180589f4b18047d2497385d625ca54ac1010255275e4eb8a99152a14bc4ec5411910621e43738888a81f18bc1ff860b09f510c625a8430a81b100448a430583564374182540b82720afc990524ba15602a40f5812d249602d2765cecb0ba6396aa04c041070a0df2554caa90dd62a9a99fd33f1ca1501e1e083d8a80b02040888c1ca807045c040540187764cdc913d22708ed4ffe78790251db54ff69098390a6574cac62984b118b51abe35780faa7f7045c9fcc681206d4fde1c6855a897712ec96653f5875a11e252aca870de629529f9c68108b94fc622184a2a7df0e1c1be53ed8d460eec2ce53eb8c060ffa9f4d0e10cb2188c0d753e7868217022acc6410c7a15629f2c24f04a606a292dc38524b54f8e8698e26a7c316b42d5847aa7bf03fc9eec0af0c214f6e1da93caa7b30e0c1f45007849e401a9ebc38307c9072602281c8a7ab1ac483686e30dd2249a9e9c02b264d4f4608d8164a79f045c0858ddca79b11341d953cb87220fa29e4d2bd1d094e1621a8454956712bc207938487af12c41eb4aaf95661b7c55753c789ca137c70553c58a1e427c8e585bd0e66106c30386cea7870f441cf53c1824e0c8a9dfc631104d0d3e09c834ea77b181c35253bb802a0df257bc5031cbd2bd657b8af5051d4ed688e841707014e9626383b508ed4e6e0888ec8a72b044472843998afe0e641eb4305860a03fa9c5c11308b94e061ce8454a21b0e8c1f44c5f87064432622cc45204a317a9bdc5df230d4dce26183eca6db042c04353638c7a18fc38e535b9fea3d0a9a8d21518414cc60b780c302d54c8e17588b0a14b0e54484445180e60e7c2c18451010d2ec65d88c08a0ff435c080502b89960fb27a3c38724b53ca69988e509de3045c0434c43a1a639aa5afc3a107d513ce13b80dc824311dc081808680b31104090847680a313cc72484f300a201647a48f5880b3310c2798051264607dc5af8c1b01ae434c0408e43020a369c02c93ab039637e600690ee96bf00ec8819373263603645b98b5f1bf20f6c8d693949bf30f0471f4c4389e639025b9c03b263600ac8818367266a4d1c9d244f380a23fec73880511ff601448158c4300a24c8c10190a51ff613cc2f58df91d2241fc8288e7b235236ca279cb7309e637e65018e8289e74dfc0a1935b1f9a011c99a935104464e2c5b884f31cf5310e0288ffb18863ca47a38e891886440c61483951e52074c4ec8df9008e0df41bf8f090bf63e5c5404df99de20f6a621c0511ff6310c6fc85e91d11)) (q (ReplayFast.packedGroup 6 0x17c12b8a97043e02747fd8d40952f087c2d68489152e356a244d0b30206122254bc203010e040c6a58489894e10d41e4840f085a2cd42444257843e16b46a440a7a03a182c28e405f876a0ee465c83ed071203141db83b507720e8c10f8cb500be13e46548401014d02761d1809d237e47fa053caad154a129c05391031996341c2ee8d04814f095c04e91ff025a102c24e8adb1996029c683425798e231f42ee8c7e80bf017c13b827519124c6a053c4df0bba2ab202fc3b707da0e241d283b9018a32d41d1821f014e017c8e88b21164a16cc59440a7867a0d241a5816b093e040c8598cba80bf0ee41db83ed07120e9c1d083a3076a031402f8a970802019402e80d901aa00ac65a8f43234605cc053912f156a0cd405885fd0c1613dc12b81ae956b071410f8ab515b6327c57c8c7e95b731f404e9025025a2b6a64fc0a709be43bc05a81f7193e17642ee8cd318e2126c8e291fe993f2a9c2298584956b327c6678d0d1a2617442818ab4993f327c63e8d0f00ea02742af812d25822b6a64fc5b3190200d404e90eb025a12746844a97952e327a02fc02b1fee017c9b44c9f831a00ac84a81bb217e089a2d9c5c70a06157c1e585b2952f0a34301863d152e3ff48fc4af995f22c3e8128d0695f31274096809c95b712746824ad7880213e46548a7c953f0a540ec4a77801a00540354a5d9c1e337252dd0ab1be9287e6f690a91e21283600b800f00d525c60fd82031c6120a65788228845f183c80e418d867a0d240b640c5870a0fb40c680c524a60714320838500820df41db83b50996130c4b88069005608bc0b0833d141908be929838500820df426584c3143e0ee41da83b70c8207140c6897100d200ac0628829045e13e493c8a5b14ee297454f840115012a7e200853114f929762008a8294b7297454f8a990dce296a52eca5d0dc61be454e4a5d94ba1b7c52c4a779c1634441048f2a905301041c28069005606340fb828504ea0d241a1882902c925c60fb80db02be058c9968ed506960d0c2fe86070cb21a94192826712d6396c49fc93f0417082c56b8adb161d082e36f86e70db229da0c6c38500820df41db83b507420e9c57c89b10056411c034806b1fee03647f6833d06960d0c1f684cb02be130c93c8f8f1daa3cbc01385fd0c0e0634352832912d6286472d897104152d2e3058ed495f32be41dc83b7043128360ad8a0c95b71be437186ef15b520a61c2804106fa0edc1da83b9074601a40b6800d0996130c080841b025617f4303826910512be61da8401070a284250fc5bb0ea908be0e2850f045d2876140860f08352836020806f02ca0ab41178fab03dd282e15693a092e31b7c3738a0c8417282c50e86dd143d031692981c50c820e14020837d076e0ed41dc9103066a4034578813d08362dcc2fe86070c1e0a3c7a1806f1ad60ab415a82a720560fb4352923904320b3c10583231cb6327c4b880c52072372a4b8cb4b15f225c2062c0c510e532a665484df09c632aa644c03b044d2e4e7f38408971f0efca234b8d894e07aa5c4c5b9038a50925c3c40f094e4ba25c0c69921fd2de6020837f25c601aa5bbc2df052d2dd69f0918696e304ec8d94b6f898a40fa5b6c21316c71a6c8c24b5b855e0372565c3bb22b11ca601d80a489af070426b851c83b3096c39481d8952f17dc9f54a798c1e17fc1ff4981935626a4370899c92d725ac54b898112ee0b544bc498185ce0b6c4c04a6d94da29e453486e715952d661028e3c94f31b9437e8a7894db1be437b86df14d92d5e58b84a7163503160828b4a8187030c062809e96972a5c59cccd702123222599cfef12252c3e36b88fc96174f5449544f38ace136a074c28909e5032606480e921592bee25b900095f3192466d4af59cb617947654af388763f4a578cf710692027a576c02b224601b2575c48d0765271e1dd8699230927161fc80cb01612536312865891370e44886482b914e226c11c889890531a9419046978bb6462c7da44b9808e0dfa1f0c1232215094e5b8869707c212e441485eb0bae17a4415825309e23e1c5938b2b0aca433458b91ab078250ec587425384fe09cc0f98253163d20ae1f088290bd217ac5b8869709722dbc7ac807f03ee2d842cb869b16ed20a65b8869707c212e45758b8d105213c49178b0b1eb207dc7af83bb289920a612884b904fe09cc12781f31712094c2f28b0b171e3d640fb894d16f21a6c1b0832089730f5430685ff04fe09cc0f68829138a20ac57584b909f60e5432d8a8d171112e65c685650a1e16f44e386bf171e12e48ad921d16652bae2ff860f078a174c8d58b8f17020eec34c84c914062e1c21d840508e120ae41489c504e609fc0f683d50bd6175c415839515d607345ba860904fa159428785bd16961b3c8e6921d16712bae5ad8b4b16b120ae2f485d70bd6183c140882b15d62d6c5ac8565213e143c8a5841a95d7175c0e68055005e3eac5ba482b8c1a17fc27d882b16ad27161ea838d272209cc13f81ed286e2272415c1cd049e27544e2818304b226ec7ac8b9304262c7a414caeb15f217ac2f48afb15ea2bb41e0856507aa17fc3078405071a46ac5018af1105620a45b68af295eb09cc140827d04fe2bd45a5c56528752cee32c855487c31a5c5b8860d0bfe09fc13983e10a4607cc59d825309f62d8c5a58aeb09c6) (ReplayFast.packedGroup 6 0x1cec721497186620c34187888c80c70aa406e833106b6055c0b189cb06160c3417d830f00ca018c4b890dd167203e44fb80e1200d25c6198830b24e6058c39d85f7061a0c3c45c888d12e226ca4e5c361066126ce67f81fd194926be1d8925891cb0ebc1d480268e77058c39d40c5818a219a39dd23706620c3418784751c420c2c015873b112b077c59c473b86620c3418782fb049e27dc0ab835b1e860d8499080e1a76218f4321848116822f0c070873a91272f4466681d119392236560887c90ff22540898c990c92324a3b7c109020a340a070c76f111a038443f88918dda221a446c8ef0dda239a3b7c88d0dda224a39dc88511da038444845f786620c3c185859686630aa42fb833124ba077c06e43319f820cc2229c7ab0f0e08dc3c043318552441c229424b8662092a229d0b9123a058c85c8913225a0aa42fb828306ca1b540ab926b2172114c47289b3149a0cc407082e50cc63f7c39d876f04ce184c34348e5a25a114c15485f705060d9436a815724d642e430a89af11ca14d429b82670c622ab2472c6d508a6185439c875d0eb22394343c2e50d0d26be4d789cb066203841728663207e1a1aa0fc443093d424671e90911cad4bfe44388890dae22122fbc5f7225b42e40ae887ca01f148c28e8a8a95470efc2ca45f782c6040c2fb833f283e27dc93590b905520d741338fc1225a17f45608aa301f203f48d2800d0746023476a84811caa044467d4aa3820644b492e8731245a00b4046905515452b0697f891c95472a8c560900f1ac92a8e5518ddc958336b444583a3020e396c72a8ac109622232996c1151ca137ae0888e3c912b37ac3248df091170e8c24f4481a65a120444a847f1115420e8418e549247396c72a84b11ca112062408483124517de15485f6a83f0aa419e85f78bee401aa0ec09f044d27d615489f4a713012c9c449a18dd626829facc9319b6043c67e4b3982e606b2398c7311672044ca0e4b398e622ce29e6c8c305c223b29b4c10b022e37aa9abccdb02263b229a0c3a527e90b8e439887705c6221a99ed33d11de0b84462533d85f20b94459532d9256247c242888c959f18f431f8714934713c42ad49819302268437886d9134526864d686f7134127de31f8341200d14be2978930926714b449945f78bee099a398c111020e1cc24fac2670bfa02c24f6c9ed13ee2b444fa8acea5ff114c489527986760b2293bc045013d49ae154833b04ce17e4164524b86ea40724cdc683022a266a919d1a7070148b601691b89dcf3b9c8d85227884a47fa8fcc4b50cfa4cf281bc67d206d46fe1e691ff16b6102c1d6849aa3671ccc8c14b3f806a0f3459f51998caa3ccc3108594a31700ec050806900d62bc40619276a2c70f1c8a891ff09020f627f6c1971fd918e631c8358a2b3185c29886368cdf19bc3655149877610ec34c92269ec701ec7b151418212492a89dcf31013e010c20f46198c32451489d875c9f3f44bc70a8f9f182144be8978ead039a3152897c1cf03a230c2891c367072128fe51f82d314d52b3630586050899136601281790c16181426c93cc939b14b429289cc93eb14b44f849ed93da2b344f7852713e92b3629a852f159917be2f7863693db14dc295853113d90de62a38f9481a33e3c013837901a2107a886c1811c1543fe09f814526c943f62e085bd038a1472877c33f06c9431e1d690eca16b02a408380b4a15b02a408280b4941f0ee49304a018152458c0f549fd815207ac01a83cd22c51d0e11280a485e30bc43a182f905e628e23a1c2f1141e0bdc4fe42f185da0bc41748a008bdf1d442f7464d8de60b641aa87430c9940fe3b38fde9fdb0a9c9524fd38a82430a515c2f505c628aa433c8671bfd28ce16a82ef05ce28ca7d5c1cd1f3f074c705420b8d62082a5c0c3bb17012d660fd8b58839307840e44f4984063d227bec5e326ad3cae03e92fe954307149a0435786560d5a35bc6b715412ef625f8bbc89e713b42794b6d877e2db2328c1450ca13b2e15090b48197032c8974bab84a62eaa04cc3cd013116d61e785b48b6f0f3c2db4e0fa6de48b26f6c3ad22812a2633783b294ab29545444dcb823246e266ec3b91569334e11088cc970f0f245c34c9f8966115a644cfc709412ef621d9198976f120472a4b5b806a1afc59fd0c70b792cd61e391ac964b0f248d64af98142467485f4ac1825a04bc24f8e54957f13a4a1444f382ea14542794abb839a473255cc2110b31229628188a4956b0e241f44a658e66089a531c50f223e297e2de87332119296e0fb8f68943f059c5ad816a8b670e2481545a58cfa1a0c72d40e581ca169453286f3157d169636c86e714c5039655c8a5f0dba2aea062c2030b49017e02f83e3076a0276200890080bf017c06283b7076a087c04e80e51cca434c2d68d8a81cb027402f80c5076e0ed48818335201a03947728dd91dba1226253941e81cb440c09680e50912296a072d103143d027602f83ed071203141db83b5074a087c04e9103066a40340969135152e2ad40728e770b662b040828b3e8b6747445db85b317792b0655a840f1cf2137c87e8e430bba2b0427c934b1cf9039657c90eb010e000c10180e51b792be67558adb8406021a55ad1030912044c04382031c89027602f80c5013a2a5a552cffb1d312a5e7fd8e3e84af080c71f409d876a)))) (q (q (q (ReplayFast.packedGroup 6 0x18a42c693fd07ca12043b0800b0b0e359a5d4cba90c824ff44de8011001613b42c3858d0c520ecc1f284810ec12ea69fe89bd0d1e1a643198011001613c42c3858d07660f942de843d09022ea491d549b920e22742968908a7fb0044005858708c148ae29b890a978b396c0ff8e4c97532ea45e383df178926f6314858f0b1a161c278800b005626f400484ed27fa4fac3b08641261143de34c84f10b0e16348cc48979182225c11b88ae8c6713c42c3858f0c5218cc574c02b137b2d744de8ae88c67199c31f81a7005a004400584ed0b0e16342c78629247618cc1d98449293648ac3b088690d520c7c08180110016161c2c6858f010243dc4e0c02b005a13c46818bd919fa33242f389c0a9371a6c34c870502560b2c4b58731010232caa4cd25d1c792dae141851d0e652c9e005800906fa0fdc88f46338c7e18cc1d949c183a6067c45349bd809e183c139827f1f0e07cc5b58b1f03a626f45b092870d36101c59585e713cd26f630789c10ba2179c5938b2b138e101c4de4b6b9eb22d849438b6aa7d7190c33593eaa92f13fc86181aea92b1b242e047a38f4620b4298882ea92701040e3851ca497031c9255099a7024262896c11919f13f76159912c8d0f517c3438cc88be705fc2be861b0a6a3f743b1875d0e921d6427385f3232d4dc61a88241105501be0f2802b00de283415481a8807b01f401e9370a92318bc22f9292a91f0cfc19e90548e5f096c3978f34a91b1bcc1208354a3df0acc8f7805b01b93fb618c8feca9170c1c7ef5243832e490aa44c2ad06c9521e88e8380a90b189491b5125820a323a30fd1250149076630f818103b1520e152830b06c9520632081c5051d51fe2de81c50b8151f626b851d06d6009aa3dc5650b7951e69e388bca5a7408c0dd92d28bef10dc6df40c58bee031465f45f7818a17daa3bc5650776474481d87611ec551d6a2d8f62a25b06ec896546f89c651b60e78ec28b0b137c2c25465828605a294acac3158a1bbc533526989924a528afd15f170137ee3129268820b37ec08294649bf70414a36946f28c60144088945f28ea3fec72b8d270d3a0d841e38a031bea0f6c2eb8b6f1bf551d67fd93ad1bf91c663698718a8e70d845b7515fa3ca457aa38c5d31c9951b6088810528da517aa37c1051b4d51b6a368e3d260a280c6df546d9b524c14a358a03241237daa35c565289951a60628f58a8cf0ed4263838907cd0dee321864106f551966d59463a116517aa30c383230137a65018de8a8bf04140898daca8bb161c2c683b2912b1a8c44a545b887a0ebc55f43dd89660f72a2cc43b097a2bcc2385457854a0ab40d75455874200440475111886a19f488840e7815210dc07346a7a3421a9aa29c28304ea07caa28c59b0cf61162a27c3bd0125513697e9286a447125c911544b8aca0edc8cc529f88764a7a963d2c708a9512622380faa45300cc02a852d2451431e86380969f6b157c7da54418bd238f2a1dc39524694aee01883c7257512561fb8495089907b615681bb03d9025e04b84a5280d50de1fc8380a86710441c0542988860eca9f5c3f724754f0e441823f10f1452625e9148a17b0efc85e53b1a706442a9b7c079005203429b3c3b71ebd4d8601890ba8a2f012c28b837ea62b00ac0f48f46a5270fcc2014fb58b8e3ed290bc4b7242d4a163488610a4d701d49e1525d90e2220c120887888d300b4046446188d2118292cc701230548de1588656929b0ac4389894ca4570d04846512d86924d82883c61d05d6096a86dc31b1f6540fe382830f06c94056185925ca00f189c86d4fdf81d60b1a155c627055609a2750d1ef00c5388679b89e30c421c6a397c7490e5d2f0e337883d0b352d06094922a83c7078c01f803d26cd078e034806b03c63d0a59cc3c7078a3202560c46507fd29de298890a949b045422b49f7822642ca4f0cb13286a2e524dfc435095211624d9c0a91d4102669708098935b0e249b948ef89c626fa45cc0472629224625f8143202922361dc92668f3300ac9b744818ae20cc61298b66861b237c16988ee81c312548464063a46e058c0318331061a0bec18782a902ae0d6c1b088492526069c240879900ba03823ccc4750c6210141b4843d07ea11dc1d391268903100412782a906620bec186815706b6018c4248195034e26cc0b18361061649cc3cc89ad061e278445c8e4d111a33242408891132912060828dbd234a03f4846848093c3093c154833105f60c340ab835b00c621240ca81a71366058c3cc89ad252627824d6c643250a1d5c0138f8f234a271245cc331061622e448c40e1849e01ac53b803f0eae03e44fb80e08f3310043cc48b9847a22e24d0c23d1d5914be2978934933f0da41d08477080d2676448899f13422672448c891135a1bc44d449cb8cf240ea456c6d7115923a61d0859b09f922569a09286911f32e472181fb1c0d219e1a086ce8e77080c72146338ce23d82031d23706620c2c0318e210c661cec127876706b64fac7a1476780562252343c109190d17de43381fd1935018e0b180628497082481c406386620c2c45c8331061a0c3c44689b300c61cec2fb8331061a0c3c481887b121a055c17d82d1049615f473d424b925e23a444786ed0c2a198c12587670d0d12062408eaa9367189c19882a906c219624b8c2031cf5018e031816312e2) (ReplayFast.packedGroup 6 0xf923f1c3f724450c4633d83108fb34d8ca1347d7879a2d6a02ec05d26b51f5613c93b48f9f0e946f645598ab233623e4c4bd15e50de61b5836706f11eee18887b28f731fec3da4183884e1eea0bec17d0fba1f640c187d68e5f21843f1885910aa20142bb8295067f0604397431188ce219418881610f9e058c87087b90f910c4643287fb07520da41b38311050a09f41a0833f067620ec1ad884d101a1f5424f86270842201442082df176d0c46432831128aa0af43f583ab0742166c4e580c48fd71fac37887ee8623219415883650622267c15e88310de220d24e5d0e12715119e233879290cb1ebc15e86eb0f55211e71d81610ef50bee19d82a505f60d923fdc7fb0f664fbc15e483b87560ea4143833b1395208636f86d910c91fee15e87cf10761b6441a446786a20af4410846710761f3e1b4945e88cf0af442387fb27fa119c15e86f31069119e1b4862508ce1f3c1ff446786d2119ca4e485f860e3f1a425c34d257d1fee08182bd06a21fec42588208ff70af4379840110691ee63fd80b30f71212e1d483a106d2517c23c4847908e217c37e884a908f1bcc37a8846a4cb0aac9329006a93f0da41ff538b804a00449c581b0a7fb4ff415e549d8c4a0ffaa31c36b0c4613f23e9c36b09ee13f42a693108f9f0af41d483a106d21f4c23c86ef0f9e517e3128404933f0ea4312899ea7cf0cf49f347ed8aee1fb23fec77b0f1602cc3bb457d90a215f442f47e5802200641b3826da64e4ce20eec15d00cd075e0ee826d03ad05f63f2817d02fe1ff2560c62b158151461d583a10a9a16529fec6ef0f5d3e0e13b8f82a7e70eac1b5836716d5441e29285290fc140ee31f866720750a4e1499106a7df1b5c3d753eb8c4613ea9c5cf8103514c2613985ff0cad20962a587969043208442f885d0dde2072410d309104a1bac41053098df21bcc432522b9f2a1e9a214c36906ce1ebc21484230eee483c3ce4e3b804a004400c8023250538b67e485949bcf06f42904d678f4e16a43da4c4783ee021a404c7f905be2022409c2d31cb51ede41087b7084e204a5dac3cd1eb20f6c11985ac857b0af47264617820a0202267c52307161e5a15ecbb50742004415e84cf19f21cd40468efd225a048c30b8de6899f0af42678c470752359c5f18a031a16440c04b8c829acf004439a8e7f0742004404681190246396c7108db6988f0e841b38ced188e0214a23910f1dc2359c6ed46179c42396a267cbb506ce013c26742bd857a2ed4273c367099f0e343cb42bd86ce2ed415e8ed724560da401184cf241e1e7404090d3081e041477e8b711e05133e00c90b11ed638b215ed22b0f2e0eac1d080250022133c06d80650f02139c3d790e10a960af49f4878b0f4a1eac2ca81810bc638ea273c7972456133c032878101b2148c7b58f5903fe08ec14b879300c61e2a267c7970a46004400c80670eee153c2a885490f561e943d787a70bc6133c30b82a30c6e1d8c3a48f6b09cd48ae3cb8bb506ce0e2a6b3c1030246359a88cc5e90bae3cb287bc1232371388608380e69acf039c72d4cd78c5213da5dad08b175310043cd419183220684013498b80824fba4c2cc8d021233ba4b9c98b05a60bac4c2496992d225cc4b64b1f850209cc06e4ae980fa1104a184a7b8d7219e2529c4b727e528ee31c9118938313c465e4947876e40ca31cc255015e48ea240c27704ce48f2148c1352699067e278819f00560e54148858d20650a462c6848107d60a421ebc3c307ad18ce2f28e4c8903067c01584f1072a18a42c7858d0b0e13c457486330c821294008800b07664684219923b089218e4a3184810cf611544e0463989021634008800b0b1e161c1d98433094a0204a2889c08c67067c01580110016002427885870b1a0ecc9f593088523067c01584f10729067e0cf8947052218cc38689bc8c67251c319819f09e2161c2c6858f0c522ba451d8a530c722842529c4ed09e229ec28c4a3ba332275a508d47f1ee616f24a3c291094a120401684f10cf628444a38a3b27263c3a4a3c5711422094c240802d001a13c44a34a11852200b4008800b09e2161c2c6867b1422294c5d48b1f1642359a5d4c4a52715294e5088291090213c42618ef694230a44240802b005a13c433d8a1114a62ed47878a7b257a3b6a53dc00b0012161c2c68ba92425294e25290d319fa4e146824291890200b4278829114a629ec1f68cf294f70fb453d4b2799e629ee8698ef694a70a44240802d001a13c42b8825314a6251e4a38b2714f64edc6874b2799fa29ee040810321e6517a529c67b147633f478783c30102044476483d90d3612c478d4a3ba1a6341425492c6942331548698bdc93a3190431e89d68c73002c2c3858d2426474c31c49478c66161c87b85bc8c73002c2c3858d164e484c335923a87cb1c3c91b42918902069c27885870b1a163c20089d123324a8c34d829107ca39445088a3b05ce294a148c58d0b0e18cc240840113a24a8c31484f10cb60a448cc86d51c421a6c31c8481005a10040d3858f142228ec529894705ce02cc0408cd68c732a0453d8a8514a6173c2f484a9065e18e24e8c481033e274287bc6410022002c2c3858d1acf0ecc8d0844324752ea69f5837c9507111491d49d1880227445408537150526f644e922b121112060cf89bd21ee2ea44eb864109da)) (q (ReplayFast.packedGroup 6 0x7c00c802306ce51fca3e85bc852f0eac1d483a100220c1c33c422d8a96213210ec3110daa1f844008861103a0a5430e8661065e0d543a0873f0e5a1d6412d8685030215c4a31885083db1e043d582410f2506de0c1801100320d9c273804f00d60e2c291854b0f6615140db87810f161e9419687a7052a187419f41b78fc2214440088570302186c0db8a9e83b707b430e82950622213c42181b70e0e1c4c0ed872f102e1c9c1978741291907b60c085771c3106e60c18025002206bc31183a1003206e43f283e92246278c03341b98306009400881af074200642a5806b07d2139a0c1c7b3030606e40f68183052e1eca0f6c19b065906e60dc81830ae21ecc0f6821d052d07b60dc81830ae20e840088217011d06e60c185710f660dac0dc85ff09fa0cb20dcc22d037207b40dd82ad03de0cf40088019062e153c2678068862f1ecc1968182845b060c3d9822d06b20cb2116c3170f660c4438f81b90e2e0d2c11681bb00320c8c0aa941c862f1ecc0c185710a9a0a5e3d5857b0f0908b60c1822d24860c5c2b8819707420044233422d87560dac2bc819d0c6223a20c1c3ab07420a5c2ca859b09ee060c153914c83070e841d582970f660c44195859506b21c5c27b8fc706f20cdc27b8e510f660eac1d082970b2a0d643ad832b0bde06e41888717069606ec00c941d099e15f40c187b7288208b22f7c24f04a2094c1bc8e5089ef06e43d9831106560eac1d082970b2a0d6438b834b0e3e13dc0dd8019283a414c35c81550bde0c8c12884cf0ff917be1b58369049e508a199c081199d0a5e14b83a1002217bc14b83330742004410c8123011915361d08011060f0c1c233c08d04310cce14b821706650de63fb880886670e84008808f05370a6c3c2432b837206ec14b82ad03de148c0f687b306221b541d583a10022006419585950b3651442a787af00d240543c5833305a20bf430c86630f1d0cce008801900d21c9410a432b83760ab40f781ed0742004400c832b011a1c940818069108e1544214432b84320caa14dce5714ba477c8fa42978f660c4436a836b06ce05ec14d8359033606743d587af0f0a1e2c17a82970a4614ac915429b866e1ecc18881b907560e841b583670b2a2eac199846705360de479c871689ef18f431f8716853705ec18886d506d60da43d587770f261e943d3829b0c363cd43a587470e921c843ae876d052645643c587af0c4e065c31e86110f0a197c8cb446787560e842ca8337037206ec233805125dd119e0dc83370f6606ec1b5836709ee119c28e4333866e0eac1d08595175606e4199833d099d13de18883ab004a004400c80230b7a1c2438585ec899f06ec1d58019283a414c8e88fdc86670cdc199846783d2139a199c019066e0eac1d08595175606e4199863d1fba027c0dd822727e608aa199c33707560e842ca8bab0f660c440dc81bb00321c5c31f834b06650cde3d9830106210cce7ee941c845b0c4436a822c830721740c1883e865b1e942bb87aa84df208419986650d6a45120dcc3ab04de170419687b30f6a1e1c3d587a706221b6419b87750e9e1d7c0dc87a506b21c5c38a87af0c2a14ac31b82a302c61dda1acc54d09ed09be1ac834108ce1b0c26787070f6609bc3c944cf8c7e0d6413e836b06d20d0423386bd0c22133c3d943598f660c441ac870b0e1217c23a8ce410442351a326ce211b750cb61b583671bcd09be3c387ab04720cb418886d507560dac1b387af0c2a0a7432685bf037a147429185490a8618dc3a8826e8c9b0a7430a83110daa43143c782d90c9a0d543d2874125c61d7c3d3852b0c6d0d663c387930f5608e45ae87b306220d643f68796899f0c4438f86250f350d663c387930f5608e4196831100320eac1d483a1004a0044011830106b21c7c94183790b7e1e9c86285ab0f1e3aa475b82d9095238f44208eb086b30c4436a83670e0e1ebc30a829d06b21d043af84cf0c6d1fb63f7863f0032008c1b3838b071a1fb46b580650926124406947ef89822d7a3f6c36716be1c7c2a8838a8ecb09e414481f288430da41b380cf08411d8e02783908eb7187430a88028ea70d0ca0e4725874200440ae808c8be300940088019004617b22f7c08f065703143c2422d8f5e1e3c14e863706560b64116875a8bdb10a4941457d86d20d9c83244f787560e841b5884d0c46066c2cd84f68af315e43f887ed0fdd15e62be857b0af2214a180c4cb16bd09be29187ab06221b541b583670f4a154c2bb85210b4217b20ebc7af0f560e841b38ecb0a6e1d6c3b9826f10b2013c27383e903ae0e42137c3110daa0dac1b3826f036a06dc43287870f4e1ed456a85a12325075e76587651f621d8c3a985370c2a0a8418886d507420f545af83e90bde17c426085a10aee1e942a08d670e1643143c988550f1d05fe291878100220064027806b0a9615143d287a70c3615dc0eb817f03021e143c5830102f64a2a180c30b06021e4c3c78299065619320ebc72503ad21961b58367036a06dc3c38f390f4d216615088588fef0bac16c87f690b3076c7dc8eca90ab0a6419582d9291921361b593ea8fab0a043ea47d38c461f4a420c12724d120ee1b49428906b0d0481f44bd897a4a7a418c3bf259120361778a2a89d713ac8714805856e3e6a3fdc0c113e9072611181c88fd7012c93643e58c42) (ReplayFast.packedGroup 6 0x280c73b47a787aa07ac710914109523fbc1b08e548f4b10041ea836d24191e860f58e21228212dc71e83611c991e76961878b186d1e6e8c48c288f2f1a64567915e8f272cc48af8d52825f2f9c60d8bfd1f5a30ac30e8c25025e45423c7c11921e51e2e863916318651e1e0fe81f91cad1e162ed85e91d5d1e068b18035204e0f049478eab218e3ac23bec3a307824a3c8b1809725c23ad23bdcd5f17ee3d5c69d450b8ada1c9c354850b22951dde0288be88eeb01445f347738d064e0483b476d888a0eca3afd163012e3ada3aec4a517311d6e75892d11ac11d662e985d71c991d3e1d290ec8db34624721456d888a15b41d943598776159431b91d106b2479436c474b8aca432a3a4ce0d0c3a38223a3c56523a20cda3a0c3bd00f215f239fc6dd12711cf601e828e843b178c10e473981960402397c2270b851cb61ea80511a9d15be2b783b28e57474c7fe47278b521c82392c25901751c868e88f6107651c4e66485d71a011c3e6648ca51eae2f6236cc6a30b2906462d4844c802300440c8403d802200f2363c01128b91af600891ee8d4f0044353446180221182066c01101991a160088ea08cbf00449b7405b8022016a31bc0111ec5034600880d08c4f004488b461f80222baa30ec01116f5186e0088abe80bb004402e46198022449a2f8c011268d17be00890e88bdb004491845c780223fd22d4c011234115f6008917e8af700448d1457980223d6a2bbc0111e750ece00883b28a9b004479740278022009a2a1c6c70cf113de21e843f24764c62275c6a309cf4bf4a0384a52801133e1079220890702b491d447f86a623e2239d1c91c790d6600883bb1ec6516c1ac446d8aca43b2233c5d7230d114e2b287d6885312dc8ad44218cee0b321d5c3fb24750cde0088565077e3d8c03c8b7b066e516c2858aa3219a0ea68d9947a87430e343ca437986821c148c1436b8d7e28421b4d1310c3d0d9e21d9170867f07dc19f4359842a45ca1aac4f107764bf47af433f938e393219bc0110aca01ec1dd947521a90cb62fe844c86571a248674317822a2632188c077196d0c2e2758214860f0c6495241bd837a150c7b943018d320bce97e940085d301f4225905c857b18bc83d42a1a6ee425a14dc0511ab50a6617b82f311890a5e16f82dd110d0a56475888305ba2372132c2a7033a0992149cf8325dd070600881c1038e009a13dc53f1ee509be008908d15121b3a136c92d0a6a24d212dca8d1ee6275a116c105010d086e7d58eb303a6074470b41ed85d605f20edc3610e3d07661e283c71ad9075e0dd85be837306e478b8eaf0ba23c720dcc1b91d5a171c75841b98b96177478c41b784f60a1c1b2417fa7c6328a0bec61d05264754342401f852a076200ccfcb0b8100463cd81db003e1e4c5d4817d002211b43cd4011975205f41d483a10ef611cc3158019057a1a74345869902fe1e2c17480111cae2d745af87ab0bc639420bfc17d17521a2c34a869d06d60da4127861104f64c5a012c6670c424302011c13b0e6100663d0801f0f261bf43d54011804a008c0088019250605f41d4836b06d240ec30887b51ffa05fc72a401f82fa3f040eb817d0f3618ac0dc877b0742004404683ab06d6009400f801900461e2ca4f8465250606dc0f6828704fa0cec820878f04360b74848878483db075c0be879b0c560af41b28273056240ec3d786e10f69075e0be879b0c560e8400881b9011a009400c8023061e0d84189878503ae4a0ca4f86a3018a4e2c21441b782fa00440128019004606da0edc17d03af0da456041b982fa0da43cd862b08da101a0bfc17f037106de388870f0bd9060e27184e51d7105fe23e847f08421e720bec1d702fa4a3419b81b703061ecc3d5817f09cd075e0eb81b783061e043d9817d030607b415283ab07421eac229823d067a1e14185914d0b2a0cb40db8e570f1e0b943bd92890f3506de1d080111f1a086c08c808c82fb08b43d98311030607b41b081830f0205f43d782a1045a1ecc3ad878b03b6148c18886d50e721d7439581b704b605ec3d5823d0f0a07b4136878f0cc618642e585e304de39443da870b16bd09b618886d51f8e1ed410b86610ae218620dbc22d03061e043d5823d0f0a07b4229833d0f161ecc1d5801905a206dc16f878f1f8e522c04f941d28fe08aa116c17d03af060c3c081d70f6508762e48cd083b7060c3d98311002200641b3830104d906de3d9878b05ee1dea0bec18302fa06dc3118011003201ac033854b13c506de1d0817d036e0fa42a59122836f209499c417d82fa060c0128011035e0eac1d08595036e087470c41b7830608b20bec183004a00440d783ab074216540be82d103da3f8c3dc8713036e086c046815303b608b63c0878b03021e920edc3ab074216540ed821d865a1eca0edc3a9093e00640128011004638d43da92830373120c3be41b78306009400881af07560e842ca808f0af20a6a0bec18307560e840dc859b26221f4c0db857916be05f470c81ed0e261eea0dcc7b307560e840dc81b707d208b42ca8b5f094a18f40c1836b06d20d9c18887070e2607b45ae8e3d043a0a5c30886130c9e448c02783070a321cbc0ed87dd0fbe441c2bb8eb883b70a6440c87f9139a076a14cc66106221b5414c832f291a1cf439f87730eb2464c34285a90aee213a183c3ab0022))) (q (q (ReplayFast.packedGroup 6 0x146663c934b17b1075604b8cc103aa4b0c3c042c382360b0c07e41d58c96075404b8cb1012e3eb46374419801a48120fac5690ed907569c8857104a6092404b81f508320754881803b0a3242c434b87131a160f7c6844713812e1c4c6688d170eb317ac8ed47138eb2476a34bc4c90f2e0544806451983aa440c20c83bb012e0db46878ccd1a0a175c3ce4419812e0f0420c81d52206202220cd2cb012e1c4c8ed41f586da092404b83d50a46106428c910303ea3424281838b120d146604b917d17c1106628c852306da092404b8697007607d4400931b1262140c20c8d170cba31ca20cc47d07760db420c4697812e44145f04519812e146434b81d48a33025c96591051a0107d601d931b0056493c9d3851909fe07d410791e08d630704a3e464b812e3302124c3c123560922323c5231906466463942718c96191c1384697a20632ea124c6970492148c1e083d506da0e2c8ff83d908461094485886b24fe240234bc7f90d2e0924291809707820db43b585cf0bd217946648c7119a239341dd807b0aca1d2c31b857d142210cc66591c50d6212b424348018b9e17a466847fda02204b48a847f984924adc34b8781812e32fa3a7cc171a7a440c71b46978d2e37fc8e182488d2f092488990d30d2d1066256840f08311a5e0408111020a09243b585e50b9e1a5c1e0928f1c9a38f43be87810e9d1df626480588d2f0f04124928f0d2e1dac2f28081020a044472b83d51d5e1ee472684410efa21023a7c3c104924a3c60d83c1251e1fe43a783351c8646a46d3474f87824a3c6ac808107b604342f292cb1a3a1d3c72647f99ac23ac488192cb1d6d1f5e36f890e8ef71334492470f9e863e8a229c2eb11ad08161028d428493092438787d7012e31c43bd876b012e0f0459a8ccb08a61f867ba8e4c88a7025c22993e119a11f5e124870f012e1f5c9c88bd08faf440c5018cca8ef7025c1ea8ccf00a21dac638821d22c6431c665470f8ef6092438783c10fae46ac70a47d789d611ca3bdc70f049238647a48f588e1f1dec12480970e1e4e1c4478f588e9346ac6ac470f89ce1a8c8fd8e3c84931c3c3f082488e1f1f8404b87d70e1e3d5c5ee470f8fc21f943b585eb0fae1fe404b870f25762f845f18453166a2f6a387c749012e0f043874749812e0db43a48f5717c11fe69ae809707aa2f7c95d87ec8faf1dac2f587e526ba1f8404b83c110021f5c6878d110ff231f422991631a091fe6590935d04a6440406d83630fee46ac67e47f78992271c0b7812704291f5e2f5809707821fdc40187fd0aca2cd440487d70ff120268d58cfa8ffb025c1e087fc900717ac3fb935d04a611b404b88028fef4d74129809707820db440487fd0aca025c1e083d5280e12943fb91031fde02848ce91d1066a40347a190bf027a0d8c817941702dd20263a48c812206280c684474987761d24641869928b2280c63d48039652345c8af8103023a049c64b91cf19bd200604b83d51a261fb404b9163218e341a387d1ab0e1d1ff68d58d008ff346ac68147f7a35631e23f6c05118fd1f867ac87ed07821f823f8d1ab0fb91fb67b587ed09ce1a8c34c876b0bd61fbe5e28f588fdb0f049af8e0c8fcb0f0490347e1a356025c44747df8d121c5a3cec40f095a106468886b312421d5449c441989921a6448f92b9083210f4238477b812e51a23a4c57104a60d62124c0971935075604b8bce825f11040ea4097825e01dc04b82491a81025e04b812f227a025c097811f077a11a4124812f0e92025c1b680770fc2280c6a54749825e01dc12491890ef509261b68097025e1e743f28749023e11045c08e4d0fbe1f841248eb68fc3047c98287e08fcb025c0428097025e1e741de86270e9200d43f2807118651f9604b811f08822e0472687df8962501a3a4c097010a1d243ce8097025e047c2208b810ed617ac2eb92bb18d51d2604b812f023e1e74220910b170202141de86270ae200d403c87df0bd61d2495e8c2c8fbf025c097811f221602141de86270ae200d403c91db0e93309486487488f3b025c097913d006a1e743ef807118691f7e1b6812f012e0ef403c92bb0fbe2cd462e479d806a4624038879c8fc32dc425f813b234a032c64447df96e215f425f813b01963fa23eec0511b151d7e0578100812f025c09780770ebb4e1c6a4474fa0a2356a36cc75d07b1025e90a86d9012e1d3c961812f186e511c1d1875e8e9f025c097879d0e9e511a36cc3c126be025e90a812f012e1f7ca238b8f07461f8204bc6d9025e1f742338c67288e0e8c8b180971e4d1f760978b8f08ce4e1c62c46d98db21f723f0d163012e3ad23eec74f0fb91f7e9c38c308fbb04bca239387184504be9c8812e8fa734b492f8e088f7701446a046d9806a01c2097c6d9010a04bc60d47b980a2357a097d18923860f540978051025e1b64042879b2576353a097c6d9025e497c042939114063092097c6d9024a021403c812f04a635343c987b78bd61daa097c03500e204ba3dac67f1cfd1ece7578f871c291ebe05693648f4b176c2e78ebc8db34e1c36c93871cf63e1c3d247ab871e22723d2c3c10f4a1eac8d58dbc8f571e8472147a794063aaa3d2c7a50f4e1ebc88193870f56348a3d7d3871bd11e9e3d39103270e02a43d58d8b1a6e0efc5a8910f1aca040c69847ab9f5a431c73e47a78f4e) (ReplayFast.packedGroup 6 0x4c148438e50903b13743a5464d8c9a037c1dd803b233a18dc80691031ee210fc09e881d0be24c6c42694810d9e51ea40ec81d109521467638b3c909f439c1ac484d877618dc21f874b107f13b427a94768f1708544e34721a50e3942326c03327223082236c1452091037e0198e6b21a6037a188c56d0e41037e23680331cd6037c188883f109a00cc5a88e51109e1e2c7ab864c909f38846d1484d907e0c440198bd71366323241fc0df006620fc6a38223877e088c31b483f80660c4463b8c8d22062e346784311806620fc18883bf0c4e01dc5f792bd1afd0c46019831118ed20fe0198335171e31da06fc0df006648bc63b883f27222f5a41fc0df006648bc58a8b132695037e06f883e909700cc72048479f8e454a06fc57121a6037a421d4031ca120fe0198e6a905338846d548258bce31ca40ec033103920860fd8e04903b3dac7024817a616205a40cc28904ee00fc058857a89b3113426c83fb004d205e566844d0bfa13ea404cf730c8d037e23680de9007187c13747fd8cce1c0c35447f98efe1ea412087908fdb1c0c8c1464794ca16fa06fc0df0c8e353a3ddc4732119191e32383bf0aca01e406f87bb07660db45a8908f26063e1c44d87a5171e1f96551832d8b520cb435447bb8066351a323c0df18e200cc63b83b718fa15948198c830bce191a06fc0df0f7632fc3f287ec8fe3074470c47ed86da0ee49e547e580f600a401d85c7201a04b49238dcb21ee085c5a2934a8f7700cc738452f8a5e14dc4994777835e135c4f640df86da037c1df86370eee3e1c11183911e891e96508930b08e61b3a3cec96512c614c44b3479b914e228c29888a88f1700cc6104777877e18dc019836d1f0e088c3a1c38f091e437a111c07b0076408c8048029221e088c0769103027a1364013860387f602c2247c6031841037e06f876a828f189c36781470e86005407c40df81be0edc31b836d11360edc31b8565201a0fac050848f0eee165479f85bd066a2b3428e47778aca4c2c5088f7310961c1c65e8401122e2464295891a81bf0db41db863711360edc2f880de8ed700cc65b474983f23812301cfab1d4e074470945759f56224a275c27304fe07cc9f244e7a57a332a239c2831ee61cca233c7a51d710f0626681688493083c7af41d58406306a04bc097183500ce9c8803281330e3c45b4033800e0f0404c803303aa1dac12484670b9230d2124cc6726be30da0eac0990066001c3c580070f35026600383c100660f543bb8748806700cc0ea800709d6501204bc1ff183900ce9c3847309ce1fb4019824902f60f045c18eaf16fe0262019c1d50ed600cc12480970c0602042ba8dea8c073d6411e8f548aeb0204081820f22e6165c7aa81cb1eb20c1411e8fe089cf4e1c2ba447388e6180c0ea93871bd6139c0ea4777a6be1dda3a4c05117ed180e301857107820f54028935f0e91180e239810304a6075412483d5270e1f7410785750ed600cc2cb91730d36180c3ce8d59170a0414182924526660afc0d9479d8bd639fa301c6031c9a17947564603a38601562f58f1a806700cc0ea824909e248a47ac89a100a915d661180078c0611cc08180070492075403983c125c23d649af81f71c8e07a4082876b0aea0e7c8a891ff0866501c09684251bf203ea301c0070ae20f041ea935f0f7516b6093835b02d1001e2d6800707aa180c5ba87b88ebb044c73d472d8b5a0754239860302263aba301c5ad000e3eb439645ad8b5a001c23981d5020604142208b81022213aca0c45ad88e6001c0ea8111022616b400382491cf213c43f28e3d041e486c1ef8e4c8b5b173c3b54473810207521aac5e91e3106b6089939a82e320a47b840dfa69618049a586372206180c19a844c800f001c06f87ed1d7a2cd48638eb481bf1cb4003c00708e6075412480df06aa392a06fc1d509d61edc0ea83550491001e00388170fda0f5400383c10fe1001e0ea824908e607a4015807309e21d7401a80811eb2040c0fb90dd035a05c43f680070b5a454423d821f025a037c280917301f64b5c6e2475d88e607543ae880903aa1e743dbcf5903fe39623cec24909e207a40ea820f175a486c83987f903d20f54858910301b2018c7f784cd1eb2228411d88f48ebb094c3ae44e79eb207fc72944738f3a11cc744879d100611cc3f68ebd0ed6179472687fd22c63ad2239c1d509d6139c34c84731eb22f143db8e4690071e743968253049211cc4018b8b1aba4d2c75d480383aa139c34c82530492200c3db8d99178e4d2a401c7b71e5911ce0ea84eb238611ca3cec8030f39205e0ea90d31d5d20268698eb090071fb49c38e428fdb2ed40ea479d8f3a1fb474547f9a1a636323f6c3c1270e4a3c758479d84a61cb43aec5650eba09243c0d1d126951db61dd92de8d5b083c9f6464b8d8a252228cc20f243507560ea8519166a1ab20eac1d50ae2025c1ea8051231231c20eac51903aa025c1e083d50fda1e043b6864b00f61874592928f1a091e061ea80970fda0eec1298249161a31c431b90e7087e10f4666876b247617943a58e4c8edb0eec2b282530492025c7f984f1219a1654347869f28ee1edc641474b87761d2a356c09722a247fc096840b0d5a32ea28cc09719724b449c885188e27475c34987268a33025c0ea8249078246ac58c8b170a31192e63e91c318e1)) (q (ReplayFast.packedGroup 6 0x14542de43d7872a22721acc33f196e2b0419fc0df0aca17bc19f8359194251345444359867e326c2f78ae90c2d0cfe19f89a10fed0cfe4d0899f134217bc2b882530aca0cfc87283590a1e51ec39985ed043e159432381bb0efe07348f68c70867f20841e189a10bde039c2ba8aeb07ae138c947833f00092bae6668b1903ee271c5754b19800a13743a58aeb8eb23442410caeb1342208465e4aeb934217bc03d861d197517b62b291d107760ecc2f691e50e95297630e83950f29268652e85ee90c30e541be45ef8bde381c96585ef21a6037c6508c9d194e2184287947b0d7e4dfc2f58cae90c3327458a8e0a90bb4aac71e45ef8bde21747b58e4290bb434c2f74851924a1bac49345ef99724b2c2f78851243a32ea428d2d118dd20867b38c6e8fef039c5e745ef8bde037c72f45efa1a6267a111c4a922b5039e07382231042217407388610fee037c2f789e1168e2142410c7f701ce26847098ca31c4e0cd46d1882115d526863fb80e71c8232dc19a89a095d7043404349a19cd607ec043810d1b55217606f8e5d0fef039c111857104a6039c4d085ef0fee268407380df10ba466c7059103162a4d5471745ef80f6218499a803b0bdd268606f87f71c0521762b882531c22327419a885d169e00ec03d85efa33a40342f7910090bb368458c8e148fef039c3fb8223810a088a3fbc7f71ed61fdc07389a115d64cd42b88253007601ec8ce900d220217bc6d38b1910b917bea18843f0fc60b3c2f74b19886e043464f47f781ce440c4d08aeb01ce2c8499a919b0ae2094c01d807b233a403488080a1027a036c3fb8b25163233f2592c5e927511fde2b88253199a332c66483d71c9a3fe43fb4b21a33640340968b21164a2ca68558c92964b17a48ec8cba964342ac6434b19a86210fc21e82cf083617bea18843d0776159474a85ef208216548c28631042a0d7c9e049a181be26847ac899e95d70cd40734abf9eb2338a4d0c9a11969294e7ac8ce690533d6466243379c06393c0fc8e3e82d33d6466a40e782d20efc014910f02064b640428b8f00f2159419b919b242610cc55f8a531ca220a471380e71b4520a64148ef703123a8a529ca531c1618cc64f900b1c65294e5298c9f1a920f1c9478f1b0bd60f6a529ce3d1c9a294c8e78dbc957f1594909919b008228ac22184c5264a1afc0c68f4d28f6054492584a09457159490988170b2a1a2426cc4d9089a0fdc9c4433781be39740b483bf221e040c0428b8f00f2037c71f8d4514560cdc96893ad1dc128ae6a283c72356374c3b48ed8866f159426286bf031a0ecc06c8151204108167268ea327f63a920bfcef71e0e4fec77f4169840a28ac8cd804102fe0cdc0b4946b23362afa3c5c5e70a7905fe19b82051456466c3c58abf02fe2b067b58e40957f328c6798cc719f2138c0e785e71d851e2e4748cb702fe3dac75189f71d490cde1028337196d0816515919b00822afc5608205260a05a43c58aeb1c163dac6ae4aeb8c662bac7b5900b1a7d2bae8ed8d5a8f172bac63e42058f162b045158abf15d208123c5cac1157e28ac8cd8c7d18da138c3c58c71190618cca364aeb99860f5c63d4ac194562afc8cd804115d605a45608ad51c163dac97b8e4c95832b040b4c6a3024e4c14574874b09920d848ee871b0e3e13ec4f186c11d2a053c0b44aeb94562afc3c5919b15822b545328e0a95832b5465e4abf957e2b045754b158bd24dfa560cac1157e28ac8cd92d1162a382c7b58eac962b0f1c94783db0c6623a43d34b0da7120a3a579c4cd08022cca4dfc681137d2b0655f8ac115d7434c6ac8f6b1a6d2b56319918695834b447ac8b591c2a07fc70f46338bd218ca55fca2b233631bc1e392d119fa4a3c6644a9f822a42ca515ca2b01be32d42b2944d01be2a267ac8b591c2207fc70e4a5d8aca3d640fb928716b128ae06f8a2b1c46037c6708f6b1d2d28ae06f8a2b01be297406f8a891ed63a62544c0df25a23dac6aa4a6596b23d6252ecc7525a2338a515cd3325a238924fad2d11db527367b985c2939709e420d49a183f638fa4cfc0df19691de609587310ef126361e183c71ae504be31c812e92cf06744b2c20f0aca146434d8a1106520c8435c930c92c712ac85b418d898a159482186bf28f607140c6822690d721ac6d34949819a0a3a499d1691921247e3ab80ad004d08160828d2d040a021a097c3bb023a04ba48bc361099923a634d94728313073c0fc82590311226e107930e9127164c2d48fb290d7388472148658dc626aa426c6ad109921861dd84410c6d21764478cc90d0e021a42ccd1d1ab2388471e484d87760474220884d0b292156009801d2162209c0d74853a28207ac1b084b71c991dae08a93f8866f4cfc79440df81be3e1c19b4743821e3232326c6b90e290cde326876a81bf0cdc06f436d8ada3f247af433790a61934019836d066e331c6ab808510b10cde429864d00660db442a876b0e862d4c5aa83371a691d0e1b6803310aa1934429876b10b200cc7ab8bee866f0cdc3a148598e862d9c3a348558c9a02143b5485390aa0eec313885290ab15941dd864d0ed601e42be80331cda00d4868885490af084c9434855806636aa426c69f0d1e4f7488a464d8c9a00cc6a3884d10a700cc42947218e423d62429d0251cd91c860fb81ff0e41213642580df0066) (q (ReplayFast.packedGroup 6 0x3c7958421000a3944073848f03e203840764147820e36ea076c33f001e1594795800501ce123c0f88395008e01e428b92352422257c0bc89c50112009a070c395266a0efc03c8565246a272482082e513b9003e19f8079077e447c0738565001e143ca3d8733028e084c5b68f5f01da038440184ef065a110c84f8403163e152c4a54147867e003c03c83bf223e051c24a80470385051e2b2850f0e6601e41df911f088e11240bb8055850209fc4fd400f81ce0014610833f16a200147028005001e0cfc02a80e703010156002899f001f039c24791cd1a8d001606f836d1c06039c1b680df001e0cfc00280790c3a280c62040058aca003c19f805510ae0db406f8147066e15c4129874700f2187473083d9039a2aec1eb881d00090f666dc91fd1aa9051e06f836d001e0cfc02a857104a61d1c03c861d131a39840a3811f08822e0421483d78eb235ea0a3c11f0ae2094c5be915f028e39321b6c33f00f2003c30e857104a60efc2b2911f087a015407691d10c361d2a02ac0551c160cfc03c800f0c3a38241e1928f1bfd015619f800f01ce015461380790c3a306c94783c31849015607381f100aa07441eb405581ce07c472381cd07ad003e19f8b5101be01540078e02862f19dc164400f8ae2094c19f83bf06da189c18b800f03850c5e02a8e0700aa0f6419f836d1c1615c412987e5062e485c9558d3e862f0c5c69743d9a43a0db619f857104a60db40bbc00f02ee070a007c079077e447c023800f09290db602a8e07067e01547058079077e447c2198b151c2e12a45268e3c80ab0cfc5a88054865b0efc2b280790766110c8e8836c83f30f0c0a3c4b107b103b62b2850f14bd015602a80ed01be039c60f40ed80aa037c72f833f0ae2094c0a383bf0aca01e41d984430ada03b402a80df03f247447e48aa30a161a4c19683170853461c2f58e68865b355457d8d7a83f3037c02a80ed065a07e471f92ab1cc507e66aa8d7509c607340fc8004865b358c42e8ec0828f015406f8e5f01be4b2c73040ed81be01540738c1f028e03b48b0802f2191051e06f833f00aa03b472783bf0c6e189c2198e991b72043c64f40ed81be01540738c1f0aca037c19f8055077e18dc2b88253066e267c07380ed039a051c8e8842100f22be4196882115450cb6196869306c609ac1f9c38d2885051e75f8e5526ea3722076ce991c7a38846dc405581ce0cfc1df80ed0c4e051c0e180550ae2094c61187e507e6485c61643f397ea10a46324317885239320a3c0e7067e03b403c83bf223e189c0238495072a484424b8f3081db039c19f80ed028e070c0f8805507e6309c0e785e9114d070e03c83bf223e15940e1414781da0cfc2b88253028e05de03c83bf223e112422585650a1e474452f8fc902ee2a8a0a3c0ed00aa039c0a380e707e60cfc1ca811918460c5c99584cd0c3e17ac543431798460dec28b8079077e447c2b882530aca191c28a90d70d26475ca07831687e70fcc618461fa5963182274cfc710160b220bbc69302ee435a0a3cbeb10ba30ea076c99f067e01e41df911f008e1254073839524221f8c798400f80f20efc88f844908964cd42b290e50a1e3f241129173154651ec16480ed001e051a26dc3951205003e03c83bf223e03b42b2858f0d26003a1f9d2cb1865088e37a82d91cb5015626d83f304460cfc03c83bf223e15c412980e70aca1f940e181f1072a13a48cc89db13b218cc02a8e8d096e1b7c4e9861f13bd1f962b291d100f20efc88f84430ada4c9435f85bd28fe14541138611067a1a4c38b8623154513a67d58f9f03a239342148d5c89b335746e0809b1d65088e1f984db067e01e41df911f0aca070c2b283f309b60cfc03c83bf223e039c40b8aa30b5211341fb822300122182111c079077e447c2b282230387439428784950386191a111c079077e447c2b281f1102e2a8c2d484d90096191c1bb889d1f563e7c0e8821b044635721f9c0e7067e01e41df911f09b6011c24a818183e2487403c83bf223e011c24a8565102e1f945519173011216a422685fd07e609ac0c084e9113d060643a8881030221c224ac50f28f60e0433884949043137400247e5808e01e41df911f0aca205c51587e489d33eac0e8882089b70cfc2b882530aca474403c83bf223e1124225844701ce13a426e8fc9134218a42cd81f709b526864cf833f00f20efc88f856523a215c412984e921ae134c1df8079223e111c2b2844912fb191c144c28908364e22274c33f0ae2094c274856523a201e41df911f088e039c551917303ee267c0bb90d70d26298c26d84e3104225f402a91871b1125f608a92bb1ad1208675681151c7913a62b291d1067e01e41df911f0892112c22384330ae2094c07384e90b324cdc26e8fc90c52435c26985bf043e50ec41084db23da35940fc8d5889d30cfc03c83bf223e111c2b8825301ce07dc4be84dd09d2136e00281d1000a3eac26d8f9e92fb267c19f856523a201e41df911f088e15c412980e7154605dc86b86930c5618b453181f1023225f402a863309b607344b044dba5963aca0bbc51509b605dc323499f80ee0cfa02ac63300aa3ab2007d1d121ae145426d800f011903b60768f30904319ec22d4359869a460a19fc33f06b23812274c56523a213bc27485910fef435c88f45ef916222cc16988b48aeb) (ReplayFast.packedGroup 6 0x141ae815702ba15948eb8019100603040314019800a159451689c300311366002800f0aca474427984d90256057c0a8807d145a142c349918f21ae06ac2c992128a17475c38f871b200e1b0435c841928291366002800f09e6159428586930d12209c20c81ab0b2613a426c816b06921c0c51689dd23e21de418847038aca1a2400284e909e6277c00c44d982b21c0c262870d1e6203e42e08731043e09b492e84d88a1715c4007856523a2475c5b787530e92142c1ca80151f1e0df23a4c71f266228bc40293888a17056407d8018801f15948e88005001e1a4c344842900560104033806903ca077c200892f0c8e0dd43fe850b0e923f3c38291528ffb079498b8041005615948e884f3025601f44cc909b22e606c4308802107f91d2634985650a1605bc7e7870322a517be46985ee8e0f242453b8904885310041ca890080331cc402a400f8aca474400285950b2e0e9c007802b0082019c0f281df213615340c58197125e191c2f6801902da059c1ae8429007a04aa00cc565000a07940ef86470bda0634252801902ca04ac07787068e171d245238a3705be29ca383c30d136d006638580188bdb0d247bc400f800a165c2b291d723a21c1c007819703321d94a2985ed02561ff413f879a8ffb218c12a45ed8aca15c40b787530851003e1ca800f02561c1c00291d70aca474428b8255200e482c2f6815306ba1c2440645ed8aca47448eb87070256145c12a900702da3f7c09b830d1ca238f43fe85ec84ab1c7c38a81531f8e04049a682551ff1003e383856523ae47442b8816f02ce0d741b18753072a145c0074753a63a25ca383c0050b2e07dc1ca85170e0e062c0cb819903e6218ca2b87171f8e263c1868e510ffa38f2383c565072a145c26280050b2e07dc8eb8a3102aa058491c8647137228cc803870724160c343a985c094670e5454687170b7624244c8937111e528c61ca91d100aa1cc40d6931d248a2a347fc870702ca17041a48137044d06b60d69356945f1c6c38f86c120c51d36006874c933301f42b2859313321532196c005145a15948e8807d09e60cb4316889321ba41fa196c005145a15948e884f3035610640fb859320fe0404313862114be21841ba8a8d06591d7e27985650f32435c30884e90ebd28b62b882531626434c5d24a2b9ca239548ec8e52835b06b408a8cfc8783514c3a28f85266604dc22383c0840b0814663432d92f2021c1964a0780fa426c4ee49df93ba04dc12a80f893bb15948e886930d12435c27493de93b739448008e3c933303c49094997938a009a4b0c4011322265c4cc853512c125de8058e5a896f12dc2588d8715aa3c3a172c977149628b41728a3c848f091c71e49d9a6ca0df48248f8e93a7415c4e4c1011f8e13a42e082c5044d2076020881b00561594922884708324d941a4881d01f9211e07d80ff20ae3f3c42349c3a48a03ec2148418937312944db480b9f8e202c7c649b79ca24e4c72a46638cc607b24dacd1121a63c6a378d2950de22b2437c8a6a8de31bcc37886eb14d125fe7288e3d124617ac562497b9eb244b24bccf591a2125de4c9898305be25ea4b9c253167a39447108ba491db25cc4bb897f05b225e2456c8ed12760b6447d48ab82ce43bc0b748a9915622b445449a7869a09ba4d0cfef11a9267e5e28cc2888b11149be4297921a242c36b890e8387396c0e182969037190c99447ff90360b4c3ff49919eb233324c7c30d12bf3d6466d47df8fbe433c38b48d391a60b6c90048d391a60b9c470492f960a4d2a46ac8d5147e293a46ac8d505d60b7c52248d5945e0b6451a485d92121b9c487484991f223ec36f88fe90430d248e8907f103b0b14274480da83a1702401c5950b2e0e9c008479b84ee05cc0eb81ae84db1e6c13685370a6624ba3fec5e9121112661a98a58829f4c1c0a7849928fd1f9605090be8f3b51fc3b8c2270b81100e2018e5082ff05fc6794749946229041698a50861b235418682d905d6234a201c4031ca91d0e38f86b9219d1bd69fa93691b9a0434764450b82ce059438887fd0a15187e1bb887a8bdb35a49688ec887af0f5c72841d78eca075c0f9429790ea0a5c43b456d86ba4e841a091528a174e842e0417d90ea21dc443887912e6198c0be449786921b240bc4349869a0d242e044958386396a214d1d129120d8c7fc81d79e7a075a0e1c4290386340a214c117021637c2201c71f1c7a396c2f584b125290f6667c90d31df90f5e9e7874319dd0db686b80fa867f4a5c3e543378d7e131438e432d9a0a258c67e42dd931e261c37c89908387043c64c41818f3a060429b8770830326a429989a682f316f41ba84a282ef044408a8d0281c30384503880d14720b6c52440ed8102342c9658d0281cf020468140e186a228cc5034055872a21ea007d307223a0df2002c00501be397419f83bf00f2159488f800f0c3a10f4070850f28f61ccc02a85ec81c30cfc0078079077e447c21f85651e56038410981290d464fb407382cf01ce09d419d88490651039e1938325054a2122070c00501ce3084002833f001e159479580790c3a03846d58d4723fa39b2070c33f00f20efc88f8565001e3cac21080051ca2039c24781f101c205dc4db80ed05ae0b7417289b9136a4a9c4e141778e923902076c12512b503860028b67067e01e41df911f0aca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x349a9417d90e6220c11e887081eb01540028a2d0aca474400784f509e605f413393bf01ea163436387270a1616a491d816507ee0e549088fe681eb003c0be93bf000a069c0ce900700aa28b430f856523a24cdc16a82d705de0594398866301ea211a16ac00f02fa00140ce90070c3e15948e882d505af4cdc00286ed0ce61c5c35c8a3a82fb01540028a2d0c3e15948e8800f09ea13cc0be82d70b1a1b1c285842085af0b9c7288e3d05ae06b42f490a482fb0014516861f0aca474400784f509e625ac71e817d0b1a142c39882d7a78621ca0bec96b000a05ec2b28571266e1bb436a817d14f628ea16ac2d505ae0bb417088e085af22cc16b88b485ab21dc43982d510f119ce7288e3d24ba1bd42f4867285e3514c15681d685cf0bc43a4887905ce21d2376ce511c7a396c19685eb1f0219ce47c88c10476229a0bec96b02f9198e03d856523a213d427990d7026e4ccc363924501f63f1c0b7800d0042198c803819d1f6e24fc38b8e4d0046267c4ad896f048225b2331c1a9056a0ab449f87170046267c4b48e5a8c3f15948e88005001e13d4279857103ee064c0d28591091a142c3988055223e198c82b8027008e187c32346638aca47441fd89c5016248ec9c48279050a19c457c877082fb05f47288e3d0dea17a447c88eb11ba198c49b462d9ca238f472d89230bd625fc56185318dae2b1a285c07d0fed12361298f5916251026080829102724d92203c1e5005600f49b2816f069203f2159c93f1cb6267c45688b5118a0d5c45941a1927e1d7a0bbc73110f9006649f8672801f006402080050056003c2b28177200e0acc98b82670b2e17e40cb81a109d2019c136815f02ba26d4378832d115a1bdc3768936856700ac0f282a900cd06868038041005607dc0cb806704da209c0d689b50c5a25844ce816324b905de00c804110360014015800f0aca05dc2cc859722e606c41d38021034204ac497850b13a5068600281ab0b2e3e9c8b98565222a1cc440588731106220443a888510ee267c37b853105b63b247f88e5082ef001400c802b0082003c2b281a103ca062c15981770256266401e865d065a05bc18642b38ada52220bbc56505661cc4405888310f205dc37c86f3282222140128886856700140c581e50056010440d856500fa00f484d936502de0d248d291e882ef396c0bb942c834307dc00280190056010440d800f00ce01ac0d7801d02e63cdc02e826d01b606b44c889b50ada4974371885f0d92068200cc0190aca28b4a2981d704ee101c00782b30256142c798848d08111b8e42483c187821be4373893c891b089c8a987ed0cce12342489415072a4eea159c01928a6101c3a282b28af341ac72843c1926a1b8c49c42b380321594516945303ae0a9c0078f7f1f0a0acc398888310f2221443a88770df2204a159c0190aca0014516945303ae0a9c20382b30746164c3a69114856700642b28a2d28a6075c1598277080e003c02a857904de17041e082268ebf396c3a9c99f0e9322d499188c48ce7396c0bb867310f2221c0cb82eb10e919ce72d817705df21e444382ef10e5101e2b28019145a514c0eb82a7056a09dc0078f85065a0c347e382c90b8224fc30385f9044e05dc2038047013e0b1c075887c865b394471e8e5b0bd60b1649b89350dde23e2079c8e711ea0b6449440ed8256040c076897a818f22d437788c480ab01f43bc402382ee396a00cc00f0032008c0ae815702c60abc2b6907480470064007856523a2001451684f300aa040c095807d018e463c0d581f70b2615e488f80f321ae18841368979004606863a48e510bd628aa063c019001e01540a88f31025601f400285650b2a165c1d18395018e0aa40d08f9d13a505be2748673058a51fc7d240558032003c79b826d035a497443c8883255e221200cc00f000a006402a81030256054c0b78fc124160bfc196416f9f0615942ca8597074605bca4182a50ad905be20c920b020213a4339833b1019015600c800f1e1609b40d680548033003c2b291d1000a13cc00c812b02de142c0b68a2d0ea606ac2c9857909991d4e03e862d1f66224c86b866d21ba04023a4d1f70bd605fa285c565069204ec09b918309b351fc7e785c082df0064095800f000a15942ca8597074607dc1ca80c7200e2a344bc893f1f8e238c4af890d05b223ca063c5170aca1064905837d018e3cc44e440c7826e3f3c7b69152804738f47268ead1d4e26fc7594019801e05940b784cd00460152007c0050aca474400780190056010426c81df00ca49441be80c70a1605740ab835d1ff23ddc128909b01f21de2285c019001e001426c82b300ca01041be80c724a2159428586930d12278c19b84e91f1e106c50e83f71e7a0d2454a8005005613cc503873110f5142e2b285950b2e2dbc1d38f8f0a99136600c80050056003c2b291d10f32036426c8ff900c64de226cc00f000a00642b291d109b204ac0af81510a161a4c344875e89b3001400c800f01b61e6427984d90d264c5c4ee89e303561cc40fb8703a4ba06044c844d980821e642b291d123ae2dbc26c900710061c5c7c786c127123d0a26cc5650b2a0e9c01591d1125e1e6440e80c18e62202c92e88ed1c790066007856500323e2c159945304fe075a00cc00f0aca474426c815706ba0d8c7988a2d223a0064382879c8033) (ReplayFast.packedGroup 6 0x2e9459e8bb3080f12d48b543f98082206c2b280d908864d94909813f00360122181c35b080d0b8e002820f24e613cc27a802b018e010440d857105c60c0c19881df0056010440d892f0aca110c909801b07f21a4491d84110c9a1c3c249879c87f3083c8c24303841e2d8c2b293e50886484c00d801d03521004894923b0d22111436283031046393407787bd0f7e08ec3e242e3800a00ac020881b09e613d4063820f24e60fe40c78b630aca166c34882e30e46187a1fcc20f16c615949f28443242600740d484010b361c8c18d80ef0f8d0be6007817908520fe4002802b0082206c497835b05f1101e01580411036083c9f280d900cd0be6107856505f2166a1fcc005001e083c0bc8b63099a0014007820f02f22d8c2148fef09ea08f432b85650b361a441fc818f05c621143f488150e46100e11f8e4c87f3003c0bc8565000a083c2cd869116c610a47f784f5047a195c93984030e462c2c88f82e310d210cc0ca831f02060fe439386788807083c93986fb1c9908f6799825c82f3001421480410056003c1d383a30b1a3fdc11e840309ea010440d802b041e13cc2b2840727ce03640ad806900ce05e42bb93650d8a120a203c041103600ac203819d0aee0c84194815f02aa01a40bc84970f5e3e82203c041103600ac0358067092e05647a1817909224e2212ec1e504ba0d7c06d82b8880710a411e8005001e00ac0208ff707460e9c40d88e908da100c79986c5247610449c4849d1e86101c09f9365051e0d7c15c423d801e08f448b800509ea1af4007865b047a16341df83611fde17b229bc5371c99036606c8063247a3d0a2f6c40106c217b472686f7154d1c9e2f385eb164d1af611e835f001d14c65618531158917b62008aa9155508f60028429005601047fb858d07460e9c27a881b0d7a196c2f684cd0e2e08f435c86c1080200840b9923b22420a3a2f6c00509ea1af400784290cb6163438f8fef0de20efc1d380410aca393437d85771f1e0df41c080650bda05b237dc20f0cf21bde1ec85e913691af621480412636001233cca67143608ec4f546738aca47442cb86a12509198e18882e70f521e4495787ac8c9b0d2436484a2858b0b1432686f30df224ea326c8fb0dd623f2221c4431505187e1738e4c8b830ab444d45439f5e3dfc0d54537917608cc467450b8dfa1bdc47d440784ba06540d3894888070e8c2b2947f111617048ab8fce87f3020422b8cc8875741b49ea8b0b0df624f217cd1670f390bd67d78fdb03550bb6082898484cf04dc07d4255a8a61d940f98f3d03761712058c0b1112d08f635c86c12476447401380ad07f22c32118c82b112e08c411e88d081df1dbc89290d3193102c605888a70462234202ec0ef00b903ce47a89250dce24aa077c0ed12721b6c49b40ed8dee1b9449e40c1924a249c29b88a0816308f4119889880bb2144494400f800a3e1c0074017941227fc1698a04801f003c00284f5002e010440d80df0aca02c47db93e726360d94077815d01b2058c02e80ed26c9017601584f50182010403580f30082206c02e82ed247903be00280410056206c06f8067031e03b49b2803d02561cc496740b1801e02c400b40c193c6010476980668163010440d8005005613d42798565125e4c6c13380ef01b202c4095815102be01f4063909b0746164412a806513b215da058c0ef01b20014015804101be03040c7806501da03cc1be86bd07f20bd405840c181de001427a80412636099c40d84f301be1594060923d01da0b547a188210e62202c92e896b1c79030601584f509e615942c8858f018e0302077c00500824c6c015881b09ea13cc06f856500ce077c0c780ed05f204ac03e80c7007a435c2bb858d051e18e4077854285f300ac0b280f3069203349b242f5831e010440d84f509e6159486b840685db064c2c8858f0c9a0b8e020881b0056426c01383ab223d0a6605786390d721f7a12ac07d05aa274a079c40100fa1cc43e340ed8ae2094c5ae89e1174a2d8481c40eb9342100a063c041103601f484d850a80ab4cf41714017800a003c27a84f30aca474400b829900aa4f9c516812b1f6e0bc40a982d51e620bbc83f40558532005c2b291d1000a003c27a84f3145a015409590d70d8e0bb4075900701e603bc31c84450cf21ae445680c7133e03b437586f911f903b647c88eb05b224da063c0c701d903ce00780eb000a069c279856523a228b427a80170256435c02a8619008e03cc09d89d281e7001400780eb00aa186402384f504ce09d413b900705da13cc2b291d1145a005c09590d70d8e0bbc2b291d10202055412a8fef01e503ae176800f00aa0014279856523a228b427a80170256435c363829901c203ac0778f3110420bbe7e3879c85db0014279800f09ea15948e88a2d002e04ac02a90d70d8e0a643768b6f1caa26e47288395095a240a173c7910f0608fc3d442d7856a075a14cc0170aca4744002800f09ea13cc2b881f70b221234285812a82fb1e343c482df0f6103d647c873f126d005e2b291d1000a003c27a861f145a015407a8fb705e205f42c6819f0d8e16a40d4923b002e0fdc430417d800a187c00784f501ea3edc2b28a2d05e20b548e884f302fa0b5c14c88df05f222c216bc87510e60bd4443417d9f6e394471e817d0e6206b41b685e902ae2374059886e85ab)) (q (ReplayFast.packedGroup 6 0x956a4782550fca19045458b9e85a70a5c130ced71dde39349558d7a828b06d42b88261000a06d42b280c71062003c06f8145054f07dc10782970581051606f800f018e05140da8565054e0b4c00242a7854e2434485829711e622dc2f987aa8663339c76d8ee327f63b02153c2a704a90c0e77090d319d90be67608e511caa4d5471e42c19dc233b47788e5a836b003c1c98faf000a15940638831001e037c0da8869058207dc1078fe305cf0c340b442e39ac639449688ebe836b0014063800f02f615c42d082e3056248dc30985fb0a86083c7c28f832742147448287ab119606d4284890685c700147d782d382f615c40f6c90d11ae243c47986610dba07b2160cfaf05ea06ac2fc94530d9d05165488a57028a1b74549426190d209820eecb9717364b2c5ce41a19da23b6c9658ee2818f003c06f838f018e05f20c6c32101c201220bec90d121624243758ed71dde17a472640c7800a13d491b8faf001e0e3c06f80c7041e243447984530091031e00284f5246e3ebc00780df0aca284443480c6828b3b5c77092cb1dd1031e06383210091031e7d7923701c101267288ebf25963952007c0050ae2003c02483310a1e51ec33385650e66474427884f3018e1f5435f81b30aaa4384310920b28661842063c5650a1e1ccca3d91d109e2439427991830fda496438280e30e86079c0d98415290d01260078565000a13c49178571099e16541dd804904a62c4c4218ba48093003c2b2800509e216541dd83a30a1e51ec2678fc70e66474491780490faa1afc0d9855521c23f8c20c920b07023db4080830d0e6204aca4c4049801e159400284f10b2a0e9c910850f28f6133c7e3873323a213cc02486b9018e191c0f0804b271215547c78fe310060c340d040c78a1e011c0e483811f1e15342aa86530c9e0a3c20a86108093143c39986cf0c0e17e44be850f0e66011c0e4838113f63e3c13c854d1675003e2b883310aca031c02480411036003c0a2868f0d3e00142798611082210ec30e801b22521194326849d271200ac7a190ff00cd051600783bb000a031c30e807b009201045748fe5263605140c6815120210516328930506ca0512063c571066201240208005001e031c0be86990d460b4a0bec0c70092010440d80050056003c279817d0e96271c27a819b0ec207745c0417d800a0124020881b001e031c2b2817d2862006c16082d3a63615b41b242c180560eec10786ad024e0d6c23c847701b2056c0338f9701a64d920bec0490082206c002800f0776159412f40c78092010440d800f02fa1a7c00284f30d1e184406382c115d23e4c34c83af00f2007400d802b0776159498d880705a616640fb82e308ca0ff498b8415035e4d9439983750f4651144af42e38e464c5ca228e5a85a7003c34c80050092201c5748f93003a01042c782cd033a187c391846b12d60b9c71e417d801e05f4002874b138e068c0fb8565018e2ba4160880b075e01e42648b81020606843fa88d50ffe0b4c04389c10bd232da169c0791c8202042568cca834339445018e5482fb0b040638005001e0eec2b281a10b3a0b4c0cb817d1cb61e443d882eb0f1105f6002880710463f1c0be822285a7001400783bb0092031c16083af03420074020802b035e019c8c690b908f1068600284f50582031c0078ae90aca19540d081a310163ef47268e5b0fea3a3473a85e90ffd068600284f50caa00740248041001e2ba4166819d034203847de8e5a834301e416581a0859b4c6c01590f08583001402480411036003c1dd856509e64104909825f887e10f491d85948447248c4ed40c7800a003c2b280c68303515c32883648093003c52e8048828b187498284bf0ca21e7c7c6878d0f221ec45b78222818f083c9434049801e00142b280490d5a1d2c063814504e609f41b24145818e0014024800f0aca05141dd874b09e60604347904110ce01ec12ed3e70f3906060248565001e0eec2ca40c78092003c0a2874b018e09f4a2981810d3e09720c0c0c704ea003c024874b0cba0014a29827d0aca1ab45748571030217e4166839504c106060a2825c818f001402480c70422003c1dd874b0aca1ab4574857104be093c139827f04a62c4c98481f30b2a2e9c08282c108c6060212fc0050092031c0078ae90aca1ab40a283bb0e9613cc12f81970eca3dfc16083af087a1d848469041083618d412a839508be48445c942c195d23e342b894310f5a1e343c8878906ae0b4c3d88e5b23061b8a12fc0050092003c57485650d5a3e340a2874b0ae2097434f839504be1974130c8e311e624341ab890a84bf17f413c825f0836482c1be425d800a003c27987610caa50c43d6877f0f224ac43d440c7801e15941dd85988093012400284f5001e13cc2b8814504ba031c3b0425d872a003c3ca9430828b15948e840c79f0e2d745b0848c8093001427a800f077613cc2b28b91072a0dec3ca87612425003e00284290056003c10780c726861d9c28c8041103613cc17184010a86097413081451e860a3c09f8049015a19ca0a2c6c9028a0b04308841127e10b062b2869105821112171c005018e003c28c8af284c309843508634847b23d449386f9124905e62b291730692053c1fe40c7800a13cc21484f5005605e4063800f041e2d8c06f8571047a195c17c82e306b60c0c1fc825313c2) (ReplayFast.packedGroup 6 0x124c24b84f50a563bbc74e8ec1087a1262295c48104b5149e06f800f0ae20704063856509261a8c4de81a0892f003c2b880df0382031c2c68509092e514c0de918310b6170a24bc565001e15c406f81c1018e124c24b45098aca18dc3dd8a10892f0e3c24b91830506096c7314497871e125a25bca6d0dd2296224bc9bd0dc63bba249cfc504ea12468c18a1087271be477742419212242c29589068383094c5ca40c7801e1594063824103821afc9f38a1123ae41643ce4299a4164c6a0e0c565053207042ca42998532031c88180050382090400783928887077c0de8fcb0c9617143648490872715942cd820f1f0620220e0c299018e440c002800f04820a6401583a7038215949f385972906083ca4480cc83830e9c00282990482031c00781b50b2218fc36486c524760e4c88181c08727071c01581950d0a110a14cc5650532125c2ca4299800a125c1dd800f0726090478580df09262a342cb820f0531125e002800f0482037c27a838f246e05f2249c56505e109060638b6f04811246248861084f704ac4764241800a159412080c723a2124c01d934f04f6052c9b2427b801e09ec120838b000a165c10785650b2a0eec00780df092d124e06f800f000a159413d88310b2a165c063824123a20eec10784930d923f1c1c5802b092e062c9b2803d05b1125e2418a8d0531124e2b285950746003ca3f85bd0f3a1474142864d0c16407213dc00f071609ea248c1e503be4d9487f87571e86104c05680d285b304ac0c687311306264c16c8986888b050c9a4433da416458214cceef1d823a7476d843d0d022a6a120c00f07260904002800f01be159413d85970332065ca29817d0f36218a13dc241000a003c06f819b1f0246141df83bb058a0c0a120c00f01be0904799800f01be05f20c6ccd521a63afa063c005031a11b4007838b018d03369058419035e1ac40b98646818f0cf40638565000a033413d93e7041e0bbc06f800f04220be48e8874b031a00ac14c818b032e4d9401e812b05c90cf6007838b000a063419e856523a200ac8c5433d801e031c2b2844507160cf2222c2750d822dac38b85fb0cb50cf606f800f000a033410881f7041e031c2b2827b05f247443a5818d00560bbc19e818b032e4d9401e812b0e6223b219ec33d06af401c186433d951a294a17bc28306820cf44e6427b818e0014066818d033609ec007838b0533003c06f829913a22e7a14cc36306ba0014015800f0eae4c9a13dc0df001e0334002820f05f2068c0bd8571061a3f1c1c581ec83af23941fe418d800a033410780c7001e037c2b2818d28a6065c17881d705f20ad413d8716831b0014066821103ee063414c42d7a7ce47441b187e48533003c1c780df113a2424482853314a50636002800f019a083c10880df03460be41c7889d121a235c17b8081031a40c4673428d871e090648288f3113a242429982411d3909ee7e3830c838348f422240cd800a031c2cb9185074e15948e8800f08e606d435c923b019a07040e3c02b03ca063c48f93648383003c1c58005019a15948e88597001e11cc037c02b00d601bc3ab41a78102339467092cb19c506360408cc4819b003c0638597230a06d41df8565138e037c1c781a1019a063438482f1082a446c50a418d819a037c00780c70b2e271c00281a1071e06d40c6819d137a401c0c6c00f01be3f1c0c640cd81be003c0638597138e15940d0838f036a033438482f11379033600780c70b2e1594002847312ce031c13d800501be003c2cb89c70aca06841c79185036a1ae423991d1077e0e9c276828d04b6275c0d381c7038216ec14c80cc84f7165c007856508e60b5c06380df001e165c4e3856503420e3c8c281b50d7211cc1df83a7051a00142cb81a70aca474400780df06ae16fc13d81c7038218e4066c2cf064a040c7b880cc86af16eca4d428d800a003c2cb856508e62592066c08119ca2f5463a91fd1915031e06383bb0aca00141ab84910b29030e01d809f15e201ec0158279051a030c066818b212912461dd8637087e20fa246ce9709623a6a1abc0df001e39a41ab843d26d5120e7d7838b1efe3cdc576443d8bce17ac76840c7800a3e1c0638005087a11b62b28780887b001421e820f03ee003c06f845f84aa0cc422f848310520d4c236868111fa24a40b0848d110d11b62368ecc828b10640a24483890638f2246c46d0af1120e728846d931a4a3a21ec43d0b2d118e0828ce30212322a22fc4b71246338476793fb1d99105620a8e4e887b0014063802b001e10f422f863f0716462a22fc00f036910f6063800f000a13b4015843d088a077c993445387160a5a221c38b088511167b98428888700ac547806d054a41c220ac4151c7d10f601f949308531594323441583fe32d21fcc3fb0c210d5e74b8e9d15aa3552160cced178a0b020dac5651421031e2b280c7077606d42ca42d39da2476c77142559dae3bbc77493551c9906d600284f509da003c063838f077605ec06f85650ae206d43ca82550c7e1d841d9425585a63ebc91b81ec836b13d427683bb0c6e2d943b040c7801e0e4c063414581f21cc2063c1b5000a15940638831001e037c0a282550682219c3028597041e52247c1900f06623bba153c5271cc509560a281b5000a15940638831001e037c16982a70aca095415682a50355))) (q (q (ReplayFast.packedGroup 6 0x16541dd82e304b6194c0b7835684b743847f78181099a0c3443480f284ab03cc491848d06a620ac47c8237846e232211fc85d11e503fe803841923ee06d407f810102aa50bc0dec6fd0dca23fa0dac731025650420b7c2ef10160a140b741b1800a002c278922f001e037c9108f5f07760094a3d8545082a22da063c0050016037c0078ff309e215c40e08565041e133c356851922e6474433980c70342002c007838d000a268c917857101be070420081a703661b243718302834f02b489541a1a1c23d4c0f381aa818f001400584f10a32159435680df001e031c0c084cd0c25060676b8ee125a235ea063c00b000a133c2788519019a151c06340cd8aca0ea2063c00b000a13c410785190aca133c0d5831b002e0d6426c401782ca4c040b5400b81be003c00585710382031c34c801707ca1c441c580cd0e0e240c76884b31db5033606f800f001615c40e080c70302005e00280170ae2037c00781c108da068200bc0df001e159400585710382031c3498699002e1afc3ce8b6b0c160ffc024c38b1201005e06f800f0ae20704063800b0d36159400280170b3a012434c867b05f203341c58706809301242b880df001e0704063800b0d26253a0d0c57101be003c0e080c7001601240d080050aca005c2ce838f11e624243838e9d19ce08fc7ac41a1a8a61d9438082b510c63cf40dd85c2809306840058049066d06862b880df001e070406380050016005c2b2859d00921a6c34c867b05f203341c58a8c8093005c2b880df001e0704063800b0d3600142b28701009200ac2de84d7200e06ba024c0df001e0a3400bc0051f0e1594007800b06d615c406f81c1018e163c00286890d3601240ce81a100f641848e887450a560e3c00b41a1801e01240de80050aca002c1b5857101be070406386991da606840ef84288093003c1c580df001e15c40e080c70cf6002c34c80050aca0dac34d8049019a067c2c7825501be003c2b881c1018e19ec00586990aca0dac34d8049019a163c0d382831ee6105450a89bb0a5a284a0d3c58f200e1d1400b41818e0a06d2066ced11dc6339c76d84350952045c22c400b800a3e1c005401d855a0194455400b801e15c406f81c1018e002c066807b0c3a06c400281a71cd20f942b2846d071e09847688e9d0bd60b4a005c57101be003c0e080c7019a1a8c0d3800504b61874005801d030218742b880df001e070406386a30b1e0e2c20a87e684b715c406f800f0382031c06681a70776096c1f285650b3207dc1c5870714a5096e2b880df001e070406380cd0d1e069c43386a305ee3e0c24b425584b609dc12a40cd819a0bc488180050ae2037c00781c1018e033403d82f106620a9a178c0050ae2037c00781c1019a11b4007857101be070406380cd03620a9e0d383e50aca0e3c731826185e22a320d8c58d0a1103360d3857101be003c0e080c7000a0a9c130802b061e06c4187802b0aca4f9c2b69483019a00740d7430f8056159427684f50b1e284419891d10d8a00747dd830f088606a2130c0df001e0a9c2b881c1018e069c1f280050aca0e3c130890b0f2a0cc4482847f05e2227223fc5351da23a746ba843d8bd6461a198c56509da13d42c68310854f15c406f800f0382031c0d38005054e00ac21e83310363077c15681b1041e282ca44834108fe170a0d8c56503620c3c9f38364866310f400280df001e15c40e080c7034e0a9c734802b07ca15b41078f83066227b43bb851d0c0a3eca21ec0df001e15c40e080c7034e0bdc24842a787ca15c40e0838f12160684482843d0f560ab43b294531e7a0a9c483443d8a6a3b444fa8d7483430e3c0d08241037a26f212ac17321e1069e12a80df001e00140d3861d00f60984403838b101e20bc37c882c834f095421e9103034d11fe7ca83938bf6181435441a7801e0e2c0d38005001e15c406f81c1018e11fc1c940cd841e159444980cc88ff15947e28fa704ea226c012879c887b069c2b880df001e070421e80c687270e4c479443d871e23cc1468fa70727242c4848707072509560028f87092615c406f800f0382031c351843d03ee095221ec0df001e124c2b881c1018e1a8c30f425584aa0be4414843d08fd187e20a825505f220a41a988b48927124c06f800f0ae2070406384cd1f4e0c0c309cfef047906c62b281b109ae191a249c1a7000a15942ce8492869b460c1a685f3869641522e2c02b1f5e3f1490582b700cd16761df8ab88927069c2b880df001e07040028565092616748e8934b071e2a34731459d8926069c007800501be0a342b681f7041e095417c8a53105210f41a98a6f14e214d44e7456d805615942cc90dd20e60e9c3b386b10c8d124e2b880df001e070494e80c6834f15c406f800f0382031c002856509da13d42c681a7062201ec24981bd0b7e06ec32344938aca15c406f800f0382031c2c6800509da13d40d38311003a067c2c781a91f5e198a0d3c00f092606f4002819d0ae2037c0e080c70b1e069c248856d0bde0be22b6c8690686170a00bc415002e0be225bc90f096e2c2a0d3c0df001e15c40e080c7000a3e1c3518691092215b496e81a68adb077431c81a689231594248452b838e48ea293c6e30933396c726908719d9124e007838b0925125e7b9872e834f118c0d344938a4e1594002800f0ae2037c0e080c70b1e) (ReplayFast.packedGroup 6 0x17b2007c005272e083c2cb84f5246e4cdc0588e4d00ba056c0b092ff0d0e03ec07e82fb05a9002e107859b074e165c27a84ed000a19547f784cd0de2393426d80410df63c249d18576800b15c4002800f0016037c2788ff30382013400880250d7e01ec2b284c5028641644458712804b002c002800f0ae2037c0e0804d245e009420a85650022031c7f9807b23a20af488180cd0156164c31383110c420e344d1948908c604ac16e9018815703340268011220600942b2800b018e0014007857101be07048e882bd245e0e340719489027e06cc05580d281c7003c002800b009a004488184f1071a268c870833c819b013400891030016001400780df245e009420a8565018e13c491081a1071a268c50b8a1503ce0d9450486f92031031e1129494804b00140058249074613c47f9800f0ae2037c0e0820f009a19cc26780110aca47440e4910302860e340d089a30aa6079c01286c90b760da2012d15309460894209948080231594012800f0ae2037c0e0804d05ae0042012c00b0aca013400893e7000a003c2b880df038211b40128365055a0ac41734025801e15c406f81c1001600142788011009a15949f391d1057a07249178249099e170418a83a3051e49147f78172802301342b291d1000a08f4007857101be070406380cd0d26002c2b2804d23a200147f986890c2213c428c9061057a004401280e30b2618dc1fd816881c700940e48ff301c6079c0d98feb008602941c68f390aa5038e012907301c63dc2008c0cd001e15c406f81c1018e1a4c0058565009a47440028ff30d121844278851909d24184917947b22a603b42c9863707f600440b4c2e7027f01ec0d980430a99004620a807b0ca605a4a40804300220fca076c00b000a003c06f922f09e2033428c84150aca031c34484e90daa168407688c3116a231c45988c1117a0a748ac832f0cca1ad2076c00b019a0014278851903610336026856523a2001411e80cd018e01340058565001e15c406f81c123a20af41a6838d099a12dc73440cd818e013400580cd000a1594007857101be070403d91d1057a48bc310854501da105401286a90b5240642c98a1514321b9c50440ed8016031c00284f1041e0682063c005009a003c2b880df038211b40058005001e031c1c689a303ce03b2063c00b018e194c076c04d001e15c406f81c10aca474457c40d39f1a0b62063c005009a003c2b880df038211b4002804d0016159491081f7001e15c406f81c123a20af49179019071a3fbc2668a54815b02b407689350dc224e2056c92b124e1b7c492404d80161594063804d27ce001406f800f0ae20704278825d0d7e02b47f18365055a0a9415789a3241605ba056c56523a24f9c7f984f10492083c2678673074607840d5919f0366104c056813f093a058c06940c7818e01340058005245e13c40c6817885df24243eb890a85cf0e344d142e3a71a202a169cf7d08cd0af63a3884e854f3ccc2a1424989e20922146c6430579096e01d90b084ab512c005423d8be24d2a0f0c2a51069075e567902e834f12cc7f8418d8aca1464348818190ce0972063c0050016037c007922f099e031a0b7d0b107190136002800b09e248bc06f800f0aca013435680c6809b002c00284f1009a14640b7417981be003c063404d809a05be06f800f000a002c91780c7882a406a026c00b000a13c402681e9018e155428880df001e48bc126802b0ae2070410784cf175a1a4444d8e0f063645cc86e8401060a05e4231816f034e0a3c82484a502e7118c0408ce303d6322a0b7cfef099a2652063c00b000a13c402681e900561594870920b035e05cc323854513610136007804d018e0e8430e40c780160604002800f071a13c42ad81e7018e037c9178565082a05bc0f08168830301342b2800b03021afca3f932523a2031c00280df001e3fcc2b881c10ca6193c0b78fcf031a1a24386941f0c2106360058005245e003c06f818c8303031c026800b01be003c002922f0302126411e86c503ae0b147d984151f8e0fcc0b4423da8f6151c3714181818e0014005800f09e206049fb81d78016001491780df001e06c401281f71f8e4384173418da00e0c340c64181818e0014005922f01be003c293804d00161594002800f09e21e7413a8181256506663fc8e4c830309d414283a30c9a107432c404d800a002c06f800f09e2159412a818107761d2c2ca8e690dc6460c1428283009a00140058ff30ae2037c00781c109e215941dd85950d3e1a3c31f86111ebe08f40cc818b0e96460c142841f21b2006c391846503ad060606380df001e0b8c0c0828d03c3001400781e1032e0fca0f0c0050016078406f800f018e48bc20a85650c8e152445b418184b6060406386890aca13a2146c255047b001400584f1001e4fda0c0c25b01be003c06382e304aa060437188690cce3ecc8fb850b099a08f212dc0df001e001400580c705c609542789221058a060438b8fc7061a065c9fb4255800a002c2b2825503c2151c3234255800a037c007800b018e18f47f984f10ae207041c685570a22096c310828d0e961a3c3b0910921c2184413c82750832107c8c18745044e0ff4232825507e6396a146c0df001e096c0638025051a1a24171856509d2401c1f9428d9fde0604130c4cd01e5096e005800509e2003c06f80c70aca)) (q (ReplayFast.packedGroup 6 0x379200cc6a30d1e3e4c00c874480db13341f280ac80cb221444186df1111013641e801c801f33dc8698efa801726a44328988800f01b4037800700da39342678e5b09e2003c1dd85950ad20eb49108005045608440fb87eb0016034493c804d210a01942eb8e7480cb2344032822125121e4a068c3ad0042079c0cb830d271a0b2408e81390d5e3e740b2406d800a001c278800f077616543378569075a488410881f7099e01b204cc84b1c7d01b604c9279009a01b406885eb0baa41f2068c93712721b5c36d8935129a2492036ce3d00da03442e98f59198d034649b893900ca1b5c8708934813308ac16280990042154411f409981ea39042e9806d9eb23342007c007001e4884002822b0422133c03680639c9a39d402ec05d00c623441108d5280db4e5c03680990bd617547288cf71df64fec7804099a72e24dc49c86db0ef501b671e8205004a174c49b89390d021acc755402599a23ac49fd8eb6801f001c91080050456133c0128e5b1c9a00840cb800f1cea018e2eb805d9b3e01569688f20804320ac0109371046d0096162859f1fde0982010c8f9046a2342005c3870082262c01581e900da268c06d92ed1da9001e0058007024a442a003c02500160eec00381b7007a0134a428005004201bc9cb8452807b0eec1d6825e8043001c0128005272e002c785802103ee015401e80aa80ab3e0c1dd804100564c6c1b2828500aa019c0ae816300c611d4a4b8f91070101560cd818b0b2a26bca1293a2807b0e5414b40219f06001497783bb0b2e4cdc2cd84ed218615a4010804d051a0e040208f85007a02c4726404d88e2058423c403d80ba01541ca8e5115ea2422012c03d00de0094003803d1cb6002c00280991cb605ec00280d103ee01340d1819704da25e2026c0050ae20132068c3bb0ae2165c5e1859b00420aca04cc09903ee02ae7ac8cc2813301041dd85970b3613d41d8802101c218647c7837d070212047e9406f9cd200cc73a403d858a00960bd80050ae23ebc04c80251e6602aa012c005013200947d7817b0ae200f2010c56905924e3400cc287025d002e7c3800500164e5c00c800700421334056806e819b41c498d4021800a0ac47d7923706ca13d419d859703ee117c0108033040a05fc03285d10bce3c32032c8eb126e0b7c46e401d899a02b2005cf870032001c0058065003901be72682c100663c347d68d84803b07dc22f82c5003a00cc7268c5120f23c1a032c06f00c9031e2e685e71d5103062f586330ba63aea032cfaf000a05ec2b88065068e02ae241838f03d901be7d785910b1213d432b827500de019618680219ca200cc17c401d858a15c4734872d1ce900667c38007000a00649cb8f0b0156010400e931b1fde13341b2862d050a0cec010819711b50086015806700c6236a00ec0ab00560104002800700323c2c2cb933710362de498d84cd00424b8c00e836507020cec7c78409025500862cb84f509da00ac0029397000e0b340338021032a05740ab80d906da0cec03281c28157001400380191e163e1406080ab04d903069cb8e8d00ba06b497f40ab8032001c7c28f83000a08ac7859397218602ac1ca89d71196242448385ab1e5902ae454805d25fe14bc0d6406593020f5c84186f5096217942984019800e006431e863f127e2cb45df94031cb50066003800500160064020802b004a03040c5819703ca077c26680eb01560d140b5816d00ca04ac928837d00fa0342060c005004a013c1158fef099a1bc446788f5114203047d440ab8e7a3e32037c3171f1a01f41d940259e663dfc7d7802b008206bc27f86550cba0e042fe89ca8033002c0fb8007000a00940cb94530da23dfc19682c5061a3e3400c897912f618cc007c00f126d0096002822b004a01bc162826d1c9a3c1c7968d990bae0884468406f82f600142b8806f01331b4436582750bf2195a037cfaf007900960058005000e05ec2b881a3004a0cb4026c30d068e00f61ca81ec801f23e417588dc8017165c27a80070dda002c7ed8265058a1d4a005c59709ea002c32a82c480170014726822b0161001e107800b000e003c943812723224d02007c20f0ae2003c0ee872d16d1001e005820f0b2e13d4002800707764a1c093934117860ec487d92c5071600f41ad800f038e01ba01ec20f0b2e0e2c002924f065224fc0ce89d71e4a3c1c59a8d98800f002c1f0820f001e00f4734800707b100f6026835b041e0f84005800f01324d940158597031e00f427a9237000a4e5c2b8805d25fe118c39682ec80bb058402e4099809a0d7c107800b001e0d6c3ab93d2809b083c1f0800b001e165c27a8571009a09d432b82c50131013610783e10016003c00285710da2013449f809986061cb41ec404d841e165c012c4f50ca9003e2cb8005249e13d41c78099121a242400788f3246e4e5c0be8241287a00cc782400f8de6100a005c3e100160dec40d80410729002e107859709ea4cdc002800b07764a1c093934117860ec487d856908ee0fd4962822b001e0d7c1ad815b282a44741678619064d003e194893f033a08c4726400b841e165c27a84ed000a002c1d890fb045601341af835b223a0094007404d800a002c337820f0b2e13d487d83b109da19547f784cd127e136c72680410df6009678494370aed002e107859709ea002c91b8fef099a) (q (ReplayFast.packedGroup 6 0x41495440f3894e03360828456809300f403980f300923c0c77f85d101ea3dbc06640f588023d6454081fb0716038c7144049807a01247b78e75019b03340364049807a0cd420080f501c6012207ac22d03f6389c2448da281e700447868f0113ee3bec26483bb0d3203349788e511bca07fc9b6403d80e639d472080111886132434c8acf007a351c73684c907761a649788221013636aa01ec3bb175e3daca008e2b03ee00f409040ed806639a2075cb2919f900666e08ef3045a157400c40e186460c94107826880c303b403040d9a04a38fa04cc0331c7d01ce0398a030131030e2ed80c28133026472040c3999a466c10e40af824e132434e836101821c6c15580c2813302645018072813339c40288d4726a202647fd80ad810a32da04cc073140639c40708099015a01446be9215189102660288d4700e610d405683d101b202bc6108031212639cc93580991ea102be057807281b302b461093611cdd02be8128e5c815b39ac07580d9015a4c541068e510d0603cc73740ad815a0e1c4c59251226e197a056c0af015903ae0758e5c81e7177426f892d126e411466b40ed8e3e0d0438a40eb80e601448128d4681c7506c79840d981b203865e4807281bf4f1c45140d99ff632da04cc55d0131034e02e90b281a344d489d40cd8992049c1b080c11bf647aa063c1d30485030e86283228183132434e81da816304e415f80d0815f177473740ab874a191a039ce45015601cc7408051184a4d846a540ab9cda01cc0558e831d02178c056820d1caa080404280331cc250d405792ab1b0e12cc34192c6815702ac74140af96e6030c46040ada78e4eca055cffb197501ce7228e6d00e601446c883c701564aec62e40ab80663b948cd92071e4d01ce736805100e5026610f900480e7178c8c38d4a80cb0f1c9af406382b61b8a02ec1051a02042464b404d8cde1b2c33883b2803307dc2cd400f801e39b4007800507be3a12007c04d001e018c03985d500321acc02e86d5000a04749d59249015e0d1c4d580651ca20d4c53a82fb06760d9452182af01662562032c11d28561a8c3b69191080a18bc31290f905fa24fa026c00f00c601cc2ea80190d661b5402680651ca20d4c0028cb71b56049408389ab272e2622026c07300320134036ce5103fe4db46d5404d801e01cc00c86d5000a01343378720809b003c0318073024e1754359806c801f01cc00c800f00c617543598e6b1ca212ac37f400f801e0064032400f80c601cc00c805d009a175435986d5000a026409b8e6b0956003c86286cb0ce2034204cce6b095645ac6d5407380323902037d31f08723772032cb51196d0066031805d0daa00142e980190da24e5c41e929b00ca05047e6859f071a2a6454d86ef14b1006600c806280db04144d540658da24a6c0a0872880c700140fc8e7280bb0174736805d00da018c03285d50d661d4436a800516a239441a9806f25360a4c53a406f94524e5c510406d80ba01940368f6b196d01b636a8e0516ce001a032c05d1c81018e02e80051ce5017600281f900ba4824722405d9d6e10f46c9404d9ca24fec735401d9e264b446c940198ba64ad200bc073073e169c7ec400f899a2b1a003cf87002e001c00786a30039005e003801700ca00ac002883d009a0eec351869f003201740f48555049a3d1c031858b00da118486a83ab02ea400a036c1e90056215202ec007009a005c0328005107a0014056846500ba246200cc007009a1a7c351801700ca0014115883d09e2163c276801900ba120428d86e31f82230449c88d111ba24c447585b105b63962026c007002e0194002804c80cb019403681e91ea6438414c406d9f4e1712032c02b09e2163c7c08fc51f5e0332031c4810b32159c290405d8182031c7374017800e003c3518017003b267c0554017800e003c3518005107a005c7e082ff254602b4235815b00ca4c8400e8223052a17ac2ea806e803b38f40a382950ba60414668401780ba0074003800f0d460014115883d0dc6401c00b802103ce3d4a00bc005000e20f4371863d0b1613c400786a31c7a0264185884d1f2647dc0de80f308d63d4c7f3801680bb00742788007001e1a8c002883d01a63f0417f81a1015a11ac02e8e511caa1d6471e405d80ca4f3414a86df118e0b84478402581d23e2a00ec007001e1a8c002822b107a00942c5858f003a393473a8e5b223201741f28f8504da3a3202ec0211fda514c3a291f6803b001441e805d07760072012c6a3004a39344cf80b1118222bc7c282391169009634f86a3004a0bd43718fc11f0a06aa012c6a30032009402ec3e5072a0bba012c6e31f4e3ebc11885ef1c79003e003806d041e07dc00784f1000a08ac031883d00ba02b41e086e302c2056c7e082ff00ca15e40a281cb004a17ac14a8246804b38f414a85d300490176115883d0c421aa4336866b254618f40da8291069e06cc010805c80db003c002822b00da001a069c1a10dc501b62788005107a13347f781a1124a02b429b401da3321b8a007c005000e003c107858f045620f400e806d0dc618847d386a9004219b4335805d81fe38f2007c005001e001a00ec22b00c5003e115883d001e034c1f2801d00b9003e1158b2707b2031c4688751001d034e11580d300bb017472640d3907a0a9c37140d1823603f2037ccf70216) (ReplayFast.packedGroup 6 0x22c2f181f707321dcc2728e5b041a34fa024c00701e6006400f80851c9a03b4020802900f2440c0248005171e3e1c1158065070e262c7a39251237a271489b805a809302141e392d126be3c7a00fc019010a00a407980072206131400f8005171e4b64200804910b2352409985d70289012600c8029003e0014003910301e615c412992d9171e021402480f5045601bc032d2d100aa23442eb835480ab088473e4049803200a400f92d9171e001404280f3080201bc1e380331232175c8d58ede803f001c26280190052015400f943500820e1c7a3837f103602da00fc00700321314024801f010a1004079910300ca356468e885310b10196003910300321314024808501e601940198d7080cb04cc25985e303d6349a02ac01f0032021400384c501e6440c02a80651ab1015602a80c38bd2178c6ca4055880204cc6a4401f800e131400c8029003e50d4020881b025e015205bc12103c5015600c808500aa03cc1e380651d5a1e141ed406580320214003840101e62464169905100ca176c9dc8dc280cb4ee46e0405581e60064042840125a224642f485e31e2d007e0798019010a001c20084c52206013c024805500ca030c29183c7098a11ec8ff91bf01fa3abc7588dbd0b92141c0548a81154e108c2128ab7016e02d42a8854b020e279c00f8aac81fb03f493785c90b4640f46e14065880200cc48c85e3027e3b7202ac3c70716019401980551211051e2eb85e91b2d05166948e211ad903f63d08dc481873a646dc8e21228202661b08e3c80cb00cc74f92e11d3901562f485e31dd50066079800700ca00648818e4d000a015459c92071a2d01560028055260a1fba02ace4d220601546cf8d8f078a175c93740559c9a461c2eb80548033026407980650ae2094c00280072206006407a80c31672333440083da818745243ad83c522fa46ac75640198066355466283c72292006204cc00701e601942b88253000a440c04c80f501862ce4904928f1a1d030e003806501e615c4129809901ea001406140f58082206c26280f48187440c07e9209018503f68a49209230e17a49688f188187365c8a485e926fe363204cc0f30066019400280072206026467585d702890266079803300ca001400391030186434c04c40c3878e482401991ab22923b7a04cd1491ae101960328e4900ca03cc0039103006602646388cc50186461a04cce4d220603f404c8139a586358204cc0fd0132010440d84c516ba051c1c3898b24a2105c20885130a1a3fe409c82bb1eb1051e7be918681fb414430b406581e6001c88180650066051c6748c7f01fa461a0a3d1031a9e3a441e3808107b604142eb90511d1d019600380f31ff6440c0328c6e828b00cc8c38c74827f00cc9688d7682734d8c346413389662a9a098c13b24e9042e1af835b051d03f62eb85e91a26466c68640f39c8203cc00380fd00524b645c78005010a440c73584011ca208ac7108d2119a6379207fc37d24ae265a07ece75000e1314079808501fa048c1b080d31cd60214200887d021236aa07ec00701e6021473584c5005203f4a1a8041103603fc085812f870e3d1c0f1925102431b0c1ae85470e39042e728810b04021a0c7108de1023b17742c2410b9c42378a07fc4c50232511c09d91a51f8e222a07ec08508021314024932d1ca203f433d80ff098a01248818e211bc634840c28de523fe45bc22d40fd9ca203f407fce211ba103f672884c5220603f47108de3133606140ae8b6f1bc903f67288e211bc634843418aab244e2542024c119088e04ec024944881eb0e1c4c580f524a103ce0798cb681f71c6c38f82cb251a1c2a079c0f3000e020407d9305272903ee040800701f6044c77e40fb8af213141b080d3020903d620b84110a1a144c7fc832b0fb103ce72080e3996e3fec73840d38276046c0b540af898a10ec09d8b710093032c24e403da02215f40a9846f16dd004682d879c800f01cc0088007077e2e3c8878085024600f40578e4301a6175c02440af880202bc03740d394063c4a057c0af0bae2462057cdb51c423962037c86b1c7901b621b8dae8093476c73b403d80e6001c1df910f024639440818085171e39ac98f909d1c42377a003c0071962001c0398011007a2eec0248a03007901269038d08807b001c65b401d890e04cc098840d04e10066019938e800f00f401980730ae2094c003801900da00740248a031dd100762b8825300da004400e80110ae2094c036839b235901b601d8387266a4e7a00ec033073646ac76c4019807a01cc00e806d1c9a13241dd869925e200447258e4528260062036c03d00e6001c04a8011009e01b41cd83c50786038c7b5874e80db01cc008801d007a012488c83da803b001c01d803d00e6004400e806d1d6e3aac1ee8eb280db12b48ed806d026e01bc2e78ead03d63702037c0d31d6101b62008f31014a0e2c28f8a7f13ee490200ec011140600741cb83c5265e327c19a805c803b46ac9038f12800f01cc00e800700923932003c01d007a01cc2b88253140601240038f6b1c7101262648300803b00f40398011009200741e291ab1ced0126501803d9c8200f4024806f00e639d403685f10d2e096a036c4c907761a649788011015e01b2037c06f21a63bd2037c049007a0cd403780f504b6035407990ad1bb903d603780f31c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3674008901106ce1afc208807281330f540288d9b0132063c05bc3d500a241449d68d9c81330f540288d9b00660484097818f086e4dfc1ea8051166e2eac2f580c31b3a143c35f84c521020444259864f228e115202ac3d5000a01546158089a412034a041d0d317c1015609c805501122d040448083022e0f540028f87242a035c6b68f991a790226041811702620f5400292151901020e02a857104a6022404192710252084c35188570b2e22542b3862f016e13ea044c083276202640418055011225dc1ea800500ee049480b91bb058e09dc13182948113045c1ea80050112396204cc0831f0e045c1ea80051cb200f408b85eb07aa0014749808980aa020c023857104a60f540028089013102de023933500f6186c1f88172813301dc092809881131a6499a83bb0e82455456585670112165c0ba862f09f50226023933500f602248ca8f3123762bc40a580c904ee15ea041c3d5000a045c098933500aa15c41298a03016e342202ac03d00aa020c08b83d5000a038c8c38d5081c70f54002823323da354202ac08300aa045c0998131007a038c109937f07aa00142f592d1028e367c0a9921a80ab020c01e83d5000a045c0a78d8d02fe0f5400280551fb1053e1ea80052356053c0ec415387aa001426e84f125764e6469e40e387aa001407140838106045c098803d07aa00145a88d0126fe2d441ea80050bd217ac6878d1706c21a6c2678cad2356069c0e68bbb0206131492694648107045c098808302670f540ce4083808e0f540028153243a01dc04183811e62102c0968133032d054e1ea800519be053e08a81a6826304c409cc03d00660f5400292091ccd04c601e83d5000a04c490481391eb104c608b9335026215c412983d5016e0f540028a031d0904e66a883c7230e08cc7ec4131822e0f542b890d30341045e904803c81c72ce48d540d3807a306a05bc89101a602fa04cc0050d32132405b8b80807b045c01e8e4d227e0f5490a87b880e701cc34a868b035501ce23a81530e3500f61ea8117013200f40398125077a01e45ae843b177a12f47f281af0d2a1a2c1d9915d080900f61ea811700e60f5408b805101322d7401e80e300230d9c1f8843b09923ff435f90110ca204c434a801082630fc482886bf16de1c541b1862520b6053a071c3d500a205a40408103031604e43dc403d81320f5408b84c900a22d7401e86950d16038c80883670d7e1cac09681ad00663ffc6aa41118822143c6b740e38132045c8f581691c7a038c0988111110504c60b48e3d022204c2071c3d500a2038c081813107b500f621d84c908ea11c408183a7074a00f4040816999a24b0c6674131826205a466882bb1d7905a69618332826304c47ac821c82633d646674117822e280c72240b79ee22bc42108229016e0a2c172915f0729045e08b809908760f54002812524be2e0407187e0822f02641ea8005260a38f408b91c919a1045e08b92151a81045e1e28099087600cc1ea8b5d017e224499d80d3198a4524a3883da81a710ec1dd807b0766159c0fa8005232a10441a590fb0d9a414c1148acb038a1894146855511710266721809901a604c48d540d3822e0266069816923560f541cb83c70f7212cc9bf84550bbe19ec3418e4d01322dba0b4c3d500a205aa069c0d307aa0014019816902d7038c8d5416980ee48740b4413187aa0f1c1e1829a822f0f5400281312355034e0698e4d07aa045c66492d122f231c46688149800a014208bc0d31c9a0f54869811700a23abc9bd8d58822f034c72683d5000a0f7c75840d381a6045c1ea8005026246ac3d34131878a0f0c75b411787aa034c002811702d6332208bc0d3022e1a6c1b084c501021a1c8d88131100a1c7a08bce3d07aa034c0028149022e05ae9db8cd0829338f48e48cc881a705241ea8051098a06cc1b080d3036a4e0c0be816a836b356463891a91a3906ce1ea805103663abc8698cce83674b0c3ad905110b204ac0c54117822e069a0d8d2bd19d506be1de81251fca2ef425f843b00f23ff435381790f9106b620881ab8c22416c2ba40bb81ae02ea0d0ce7b033b001473e4197a15637da0cac40114f9063e9658d90831b0f0c6a5418b878e1b620bfc3c7078a36320bec12d1ffd05e61de80790afa15ac0928bbd097e3f943e786a708220d9a0bac04700f6186c2088173a73a48420b7c13b264104fe96d813e82d34ee46dc4163889e1a1a0aec083070104c6262813082930f5403940e3878e038a0a2c1491e61041e33a8106827f050c04f80150296111c94094151f8e181c2224133878612a4974412f9a52001469341219af200146bb41078cee0eca07ec68309ca116c1ce858281eb0a2c40c40f380564d9403340ed8cfe1a0475740e3878a358205bc26b2516098c15285f90e31022e3fd841880cb3fec76e401fa7123e3c82b400780ca007c00280071c820f7c7254065803e0014003800f220601940458085260a4bdc1ef87b71901022e00380650bd60062037c1ff0489019600f8007001e440c002822b1a8e39cc11085d511a1016e79b90e11efe3ccc90140498c921384568401f803e001c024805b25ee1ee202dc01f227e001a024c01f275a001a00fce411ce2001c2f080e3010a00662008918800f0064042802901e6001c881801f1c9a01246c784b303d634ac5c781191b3a) (ReplayFast.packedGroup 6 0x112c161401780aa005c11085a101d900768498bce802f01540e1806f003a148c1e985a11962390c02b80bd01b20e0c7228435094e045c1db9181099645ac72686b31b4e01f40268c1b002e2a7208bc3d31c92157c10484e508a102f66058b4d169202f202bc01d1962390c1e985b31c9a12d402b80d928124bec20580fb086a1acc24340fb84963ad206cc0d91c89015e2d98e4d0712168470b86b3204a3844a04875508022a1200ec0fb00ae03ec0f6801c81db10040a3401d804a06b47a581df086a129c812801d1a1a4b9c673401d87a601d40e785d109c6061c1cf80ed022e15842b1863b0a0a16bc00e848a83bf34140ef85d124a6140407641ad8442329c70585d1035a494c1c28501205650842db40fb81f6071e6ff81c71c8d04ce0fa8e1481f703ec7218133076e4bcc06c818f9d66495474d4133826613e40fd818e826727dc70b40fb87a600946658435094e40946629409070a102c81580fb090d01be0e184c300de04cc100820521263dac6044205a1262f347a58bdf28c2478c7ae42018442130c1c483e700be232a099c06f038601544d6813321a6390a090c4b524f501be0e1805500de048402bc2011ed6434c02b420183e2080455d8bdd039e174427189e7281e27ba100ce0b26c22f32090c12103db3dac7d690d3080238940dbc3851201048697a812109f23d2c65481b719d20e140ca41219c1607b4090406f8386015403781f9a42a306a0facead1ece30c2037c1f525ea37fc0fc84f900de07ee1c28401030629f2037c3d300de3ae40c1855f041211420fccead09c6495474c838524c210041db84f914f907d66669255198a07b61c29261076e2b5a0f3c1fd2145078e25a8e4c80af385402b8c10809319f402484e1253a2b4a0f0d02519d9077e92a8ce4838346c40e0849e83b70e1456b41d9800e04ba0e1c0550186434c07e418f80de3acc8128e9c80df3ed40ec4055a42a063c0378055076a131c60d8fad27ae307a0c7c1a700df0154a33800680ab076c02a81c280af3eac8e64055a42a113c02b81db031e077c02a81f10b42131c5328127260a0164082806f0442073c115895c80df0414619876917fd015660582210ba2131c02a930500b2304c04d8bfa80ab131c1da8c0d00de0d441a98c190d3201520efc1df26c237fc7da8e4883bf077c7da8c2883bf302c7fd8c14831f0f4c097818f1fb1077626392cc83b7422c00341d9a4aa3a7a0e5c3b7000907262718503039e174429c41c38386391a0e3cf671835070e8498c2683830d1c39c41bd96963c220dbd2551a1906b60908e0a804b009402b81ad01fa352466e8e432126308a0dace77204a397a0d9cc53204a30fa0d7d2fb19fd06b602b8cb88357088465841a183422f4202bc02500ae422c0d54089a2da0c2404441ab81d2069e90a812e8343139c662419d8706412a0cbc0d7216900460088578831f00443a8418d802239420c5c01119e905fe0088bd682fb004467c41798022313a0bac0111ce105ce0088ea282df004477c416b8022312a0b4c0111b55054e0088e40829f004472e4131802239b208fc0111ce903a60088d4681c3004461740d380223812063c011198d02b60088d8280af519c00880ac804b04c406380d3197239e420080e100ae356406b81d310da009444f405781c200c49b080e10802035c436805701d23e2c3d9912f113d038608f8c3081a704c473c80c701c2491c2d080ff026210040698d711d3208840a3c22b1199034e0fb813101a63eb46a440d38262034c7b48eae81c304c406380e102730e1404e40e182620382099d21517a104c684580c6825349546744121a4aa3282063c0fd0022030c04280c71d4e36048498c4c818f00440928085025200b4a27875103ee04845f78d570ba2031a090c3d31fb20482094c0110252351a097c011184104a60088085091e4734090c011010a308208fc40118aa047c7c38f8914b6315a08fcc550ba207c47cf89e6822f073c271853c80af3da40fb8f891f3e015a07fc3b900f200a40208385288e03fa088c3b925e503f60088e6a81db138c9ac40d381a6356492a8eac81a7004407680fd01a63a5a07eccb501db004407680fd01a63a9a07ecf8701a600440038e13222630ba07dc6b31c9903b665e80c30976038e92a910518f5038663c8cfd24aa338a069c08527b503260e880568187004465b40b7a66a2c42044c3bd011102be71e80ed1c99022622080888133081c08a80fc80230f540038010812713e49e3940c8113047c23b4073815e2dc409d816f068e032c2504055a5e203ea01ecb89076500ce13b80e080333eac0f888a68023004406985e3230e0062008c01100aa30a200cc05507aa1dd4008c03d257600f402a83d500a200cc00885e3031a0f6a008c019006600f400884bf087611f49ae85e300f20ef4092857d08ee157433d858103ee1f4c016944e80230f5402a803d01120144019801900e6178c0498afd2016320c0088918812700f47fd803280e712fc21d935d0bc634f47fd8c8100f20ef4092802d01260ecc23b81f70aba40d200cc03d0066178c00c403380aa0f54028803314063642019c05507aa00f404480990fba014401981211b362cdc5d5843b00e602dc0bc83bd1082402c6ce40b780aa0f5401e805118fe02246cd80b7025e035c8564073897e2cdc1ea8bab0bd6)) (q (ReplayFast.packedGroup 6 0x102c8d881cf034e3ab48fc8dc0834f08247fd8e4d034e19f472141cf9c2a47e46d041959ff6384474e8aa5041219f40d340fb9ff62a5c8128eab01f6385a039c0ab25ca466c1c284f9278e0652024c0ab009201cc67481cf135a2c3a0e7c049015601cc6748cab199e343465481cf204a341c0c88d1525421e2a070c67d2099012605580e1135a02ac070819100e6422c27c906f074a017c2df850108f632846738ce3009233b2070c0ab01c201ce972919b03b501360268073185106f633e84b5213101ce02680731ff6306a026c04d00e506de74f8eaf1c9a0f3401a84b522d63b9c6e141ab9d3e409475a41a78bb21612026c0ab009a422c3ae8080809b02ac026919b017b26b405e404d8156422c20081b71ff602f4261804d00b639340d383cd006a0dc420591b10d6e06ac8fc84311b8106ae39d822c834f095c81c8e98817b2a5c81280bc832316cc0264073979e02ac0bc840100e610040db8cb901c2130c026805b196a0f3401a8371081646c435b8c850152371a0bcd08b0155038665a9025197502ae90a80c3000e05e40038ffb01c1012e287929127b2012c055403f80fa00fc363418f800a0edc2b281c3063a16520a3c565022e1e9410781ca828b18a426984fa82771504076412991da396a090c1910765045e5088473230503fe1c193c481c7005c66040bb802e30aa053c0171cb1027600b8e7c8137409476f4065802e019468440758406030a039c389120101968128cea80b333948888cec809b1afc260902911160fb41d183a528fe126c1c285bd019e029a024c5d9009100fe224844b247645ca00ec2590175005e00b90d300b1005e90a803f002e3e1c00b8065007e007404a8073179e0164253844f012a100401f8065076e00742d08041045606ac3f98a25099601340f086b3144d01ce2d08bdb00824be467280e31a09005e02c803f012a005c5a8807300ea026c08c844f0802168404a822b18363074110811512e9026e0398075012a00fc00b8059012f2d4460e8e2117f901d604a8065002e486408190b300b101ce00e8c250b420254115801700ca007402c844f01361004722822100e60e2451140739c1239840e48e8080cb0764849815280b3485402c80651845016690a8073098e019404a8025007e02047ac810500b2025a039c1a700cb168401f8095004a01fc00b800725f20074020806502423eb472f40658b4200fc04a802500fe005c0038065003a0104263807304423eb411588cf095e39a403f80811eb204143be841480e7001c2d08095004a01fc00b801d008238fc8128065800e00fc04a802500fe005c97c85a1003a01040c78fad1cc100fe01f80651852424c724403f812a00fc03f802500ea157c8998065012a00fc03f802500e6007404e802d245a22346e581031caa30948d790930bed0276032801d013a424c7a58c12813b00747224065812a00fc03f802500e60ee400e80292432511c87b810300ca395c034d0b300d1026e66e80fe80d338846fa4065a432040c8598e55235e10dc0c28dbe807f00fc0328069212630a2034c03f1c91019603290d300d101060159315008101a601f8095002e0074683809b262a01a204dc03f003a025400b802b00e61684020812880cb01cc01f8095002e00742d08025013a045c1108fad02760e2498a89b1208e01945d08ba3210e026c3ab8e572816376209dc02b0082399208bceaf25ca409474f409d80e6007475a8f1125ca3eb47724069a04a33a201fc01d00ea157c01f8069013a44cc05ecffb1c89027601f80690abe007403a913317b6424c6654069812a00947fd81f8807f025400b8073003a00ac01f80690712113c04e40698abe01d42d08041226602f4034403f812a005c01580730b42045c2d98389262a07a44d89047141a00fa08bc095004a005c0158073003a168402080bd012a00947fd9025028e3a7205ecffb031d01a667292551a0901061c280412812494c92d81bd00d100fe01f93e90ab101ce0398175012a01fc012801d00ea157c899813080e7054c00380bd022d007600e908f00e5015e261813b088e04649228a1e803b025400e90d3028a424c1008145012a007402b8205260a308a102d0871839080604a801d028a015c90a8ffb1851051602b81f880e7015c0399093025d01ce0398057812a015c84780068033013c00c413f828a04fa02dc02b00b507ee1e4914e83eb13243cb40d98c0e03620f6c3ad14bd072e0e5918483bf072c88f41c3a6ce00120e0c1cb0c6d06b60e58626830f4b34002417f9eca0012076cf450009036630082e880e748540704057803a015c003822100e6113c20088cd00be41ba039c0cb00e6001a065c0ed000d01ce7d68ffb0986168497a8edd00e6185a02bc01d002e032c02b844f01b2001a02bc1e90056168400384c3071216cc92d904b25d6015c06a90ad1b79032e00e800701da05fc97a80ca82ff391c0a3cf6924aa095a090cead24aa3a62065ce9f24aa3ae200eccb10196007208bd09302fd032e1108025089e001c26180cb07120f9c02f84011445032e08b8007098600942d081210276111c8d88057093e032c93e86bb2829048600392f50242051c094c1291a19051e1e9855f2079048664992551915045e06180ed870a4dca06cc4c30b66048472640bd9eb201be101817480af04ec22381c080ab) (ReplayFast.packedGroup 6 0x8c0188005076e4bcc00d82550026113c04a858f20ce012c01f8069025601f4137834b00420b147264069812a00c4009844f0036008c00283b725e6419c12a804b007e163c107811b102e077c02bcfbd0331012e2c78005076e159443393e7261609bca41817b041e016a01fc255007e08542c78565000a0edc0bd84f309ea068c0c981a500b6012c076403f8b1e21a41078323261618c413482750d9d008e0188565012a097400d8013006200141db8565004651fc8a992f304aa0254113945304da1b8c8698d108047008c0188565000a16f4a3f9153076e4bcc009844f23a202542c78145033e13ac01f80690256097402b4069804600c400d8565012a1a44049818100d1024e0188565000a474401185bd028a163c1db92f3033e13ac348923b0cf651fc8a9801b04aa004c2278401012a040c18d8227050a09d4a2980dd00e306a40bf83f71296129422e40698aca00141db92f328fe454c02bcfcf044e0126142827500ad008e01885650b7a145400d82550026113c04a81cb004608540188005076e15942ca85bd0a2a0254009844f0036095401184fb0c6251fc8a992ad04ba3f44191893f0236393440b87f903bd008e00283b70aca16540e5947f22a647440bd84f50346066c107805b255a097411383b3127e09f486b802304f6396a00fca61157a1b9c55b4013806200141db85650092006c00980ff156a43b490a8c3e8027006c00980490062095403481f1003e3e7c09980710c92179c4fc40719c663d9c62d40698036004c0188005076e159497987a5038608540188005076e1594009801b25e61e942ca81c304aa0124189806923060d2c141827503de09b40108eac80d300c42b28013000a006c1db92f30f4a070c2ca831304aa0124034401b812600c2009c049006200142b280930026006c07f84f1038607dc55f803500e2308a034cb3f0dc63b8200dc03101da012404a80310126004c0348255003e006c40f8401000a0edc2b28391051202bc0e1864706ee0364095807d076603c42a6826c81b305dc03e83b30b520604136807d1f16153407b8164815f159400283b7012a3eec27a86090b520364333812b0e6209747e180e6803f485462a401b8062012420080950126004c12a80690d22159410781c3022e067c8e886a109da13ac308803f015e03b400f837500360ebc1fe40af8aca16f43999166803f00c410781c3000a0edc2b280950766007c0f683fb06ee15dc30c8181015e0c7c08180df01ce08c47ea86e281bf020466440af90d24a648a9406982f6159400283b70396165410784f109ea13b40d281a30326066c799805b01da012c1c8405b80fa04ac17187310fa21f2c3e187cd0f820cfc3758b7680970ecc034844b0cee19c4095873104ba24fc0944013806200141db856525f24bcc00981170386083c1c990fd16d6460a009c031000a15941db92f325f2016c0e58595041e2844239826f002601f498d812b0e62012c1b28fc28127251c0024069a3a20ecc00f864706ee009c2e383f8809300c484580048063024c024908f012601241dc90330062037c0578e5700d2485408e40af815e037c0498049024648641dc9033006248546348c050ae6317208ecc690ed63172057c0df015e01240498dcb006204740ba91cd039a38320bac009012601241dc9033006239340d580d7252210c475c411d8092024c1dc9447006230a2034d21902060ee4a23806881bf024c01880c9a11639ea057c09300920ee48198031005a223439a8e570d56100473d80af0986422474840af8062012404983b9206622340168dcb0e6a39ec72b922d020638846fe89631be9024e018817480973c548128ee0806300c422780fb00920ee481980930d5602bc84783eb094a1694064804b08aa081c21a8e548193113c2008e011336040c4d24093809203ec01880af077240cc0919219012207dc04983e90706423c1f584a50192012c33e8e87204a39a2064d2151811024e2278092809713949c08582806302bc07d8049077240cc018804b0112032466e83e907060472064c6ab09f2032408893c701be0654847818927fd065672d8ec90bc251ba06fc4011c66387c33f8ab0809702bc02480fb012a048c90c808901be012c08ed08f242a06ca06fc4f901933e7c0f880de8113422c07d4031809203ec057808921160ee4018906f036a04447298dad032e308a044c095024648640e3908b0096423c74c90251d5500c605780fb00920ee408c80910062085a02bc0dd02c900c61dc944700ae372c00480891c2a30c475590250062035c74c80c925223ab2044c3b9023202446e5800d098e0222057c04901f60ee4446802d1b961cd481986ab080202bc08e84c3034e065208ec11d034f1a0c48e41959cb619f48274191894a293208ece551cb612bc0f58da8815f485402480fb015e0ee4446802d0e6a40cc7c481f70322047466e8c22823b047473c41918f6a394a057c02d0e6a10041dc9033111a1aac057891c827310dc087845a81f748540ec40738bfa4ef2026c73303ad012690a804d009230a4039804d00922ec205ec5fd214102ae1c185170a1e317c7a7855280e701345e780498156012403980bd211603ec7b590d31c6103ee0d584c3032206da05ec0ab25ca04e2039c0ab009201cc05e908b1ff603ec26181911c9a06541e6803506e2))) (q (q (ReplayFast.packedGroup 6 0x160c3418e3c812b010409192188113013c026800700820ee42b880890712004c93384df01be061404a40898082283c026804f000e010490c8103022200a42af8dcb01c642cc04440e3879642cc81e80e2809b01fc227802480733d2c0574037a48e0102001c4cb07064f5c287851723960e940264001881e0f24253843521d60dbc0fd8487085610b422a8001000600dc01c83390cc2185415192c107de1cdc26885f481fb137c2ee8bb881f7080c018406f80de054a009c0131a7103de0098d5e81eb004c5f440f38026347a078c0131a3503a60098d1c81cf004c68c40e38026349206fc0131ab903660098d428197004c5f640c780262fc205dc01317d502c60098ae2815f004c69640ad80262f92055c0131795029e0098c6e813b004c6a8409b802602b204ac0131ad1024e0098d4c8117004c6a24089802635ca042c0131a95020e0098bf280fb004c6a9407580262f9a038c01317e901a60098d4e80cb004c5fc405f80262cba02dc01315c1015e06380750315012e488891b084e21b2020c01301d100c60098d40800f001c7214027a01a00ec90c802902a24b4c03340078026308c0138007007e00ec018802b0ae216848118af1228608a403d803b15e2408c14582770af60cd402f80f50c0e182c1fd856e80633d2c7034027984600c40258e7b0026001c01f803b0082168481192d315e2450c11481c524a6009c02b88bf15ee39e202bc5a1076e01ec02080570766016c1f594911231016e2d08057204600ec5788229038a09dc96983b71262229c2ca892d060e14a488688dc80af408c01d8af10452071496985891262229c49685291cf1009e81181bf04fe0a2c01d8af1076e403403d802b01e6009c460820f00ae0ecc2c483350115015e07b86028097012461192f91cf501062ea85a1008206e40b785b31e3d01062e885d500820126009800680834be44a38f1a806b0e0c1b940318062308c01f803503ee08ec01f90bd111e168401580fd25a6408c97c925b1cf2147c4528e5e807f004c6a440318026308c6a48031006b25c40fb8051248e32e2018c0fd0076168497c900d204600c401a802b00ce496c28f8e791cbe140c0ab88f6806b07dc85e888e806316849694011823246d43c7400781d203f4028800721a62d44061400780a2001c7c380c31f0e0634018817303fe00440434031a8060632003c03101a600d4003812f029e3d5c0a9403581fa030c03b816926ee3cc2019c047243a46547988acd0fc648ca018c18d280603f2006c005076e15940064021828a072a006c079001a4c0c1d9803301da07b42a2825480370494916401789ba02ac9e34013a42a004c00b8021006a00c460b8083003603ec1db8013002e2d4461e8c370312318c97d906f188900c686980fb00364b9c01880fb2432040c00d9439171e004c00b8049007d00d6010801b0026005c7c38083003603ec7c38013006a434c018c44f01f6004c00b8065006233aa01ac0cb0081008e26386a3041e2e4409391c1274a464427b402181f6006c009801725ea022462c8f1325ce026a00dc0350042008c00380291b9643dc00d403f8026005c76289fd1b9d006e0098017003600fc024ce211b6900fe00980a6806b00840428023a42a004c05d402182f2008c0098017006a0082018c4c3006100d60118ffb0026005c72540318026005c6808035079a47fc20591b1192e017450040238026038a010d0d31e39006e04e8013806200141db8565012a004c03c83b3030e00342ca8023006500360028b5121164c0c8478079076e15942d4881f09d204846e58119171e003401080f9007e0d2400d4033800a0edc2b280790766423c98181ed16a2422c0c380ed1f0e47440e5859521ea134c2a084fb26161e9440b85fd0bfe060427481110512372c08c9067001a03e41a48159026a0ae41474023800a0edc2b284c30996466429f81ec80430de412e401f8c564a4a00dcfbf22a5004e018800525ea00c400f801301da00141db85650a8a152ca3d873324b21652009c03101da006c0118031003e004c04a8033030e058404a80310026006c00f80230066040c00283b7156a159407f8049038616540fb91830e660d2c2a48021010e0682024c5410a9e07b439983b32306015a019c0050aca113c20083b700660de49f3826f00fa1f1c077883910661bac41b403390d200141db8ab50aca00fc0e5859509e213bc2a085bf0e6608540198226807f460c1ac8048804700c42b2809504ba00c40028565003e008c00981c303ee006c07f86e3167e40e46764023803e00c409d947a803f00c400283b70aca004c227801b04aa008c01f8595003e460c13a828303861ccc28e8393041e07bc0c7834b06f219ec0fb8187094a1c0c02580b10042058a00fc0310026006c12a8023000a0edc2b2844f007e165433d81c321fa0e4c189915328fe0254113820f1fa2063c0fb8187094a1c0c00f804b8866115200fc44f08020ecc05880ef1022007a01fc005076e15943d28147142211cc08b817b04de072c0d1819b00b5008e018801b04aa00141db856525e6008c01f81c30b2a07dc8c1837928a60d2c1368021132100fe0118031000a0edc979801b04aa004c22784010aca474401f81cb0cf6199c8c1835906f218a4142827d04ea1ccca2980dd0a2a0514308819f02ca040c86d8070807f) (ReplayFast.packedGroup 6 0x14e0018aa109aa0136566805280873cc40014041808601044a1853312a5010e4ab89450a522552020c5250a5a250201fd2bd197500c603b8002804f3dbc0014025a68a000a00ec01324ca0c8c2d4806e802701ec001400d870a002a001c011002600fc0538031010a42cc2538435001a0094005801d257a115433d80690cfa010403e808b00be000a009c079080200c401f80a7002642cc04240138082040c012800b01ae004c981802701bd004e005800d008248b427c801303e23eac4f2403fa1a600c603c803e804f10c472640258082040c0899219014d008e49f8fbd04dd0076026809d004a0034034400b80863d6400581d51851006e08382ce801704bc018800b21160072005c94700160044227801b187242cc72a8c610d0212d422e401b80362f8c5ed876b17a5002e005801102d601c460980830046314c00d8bdb0226251c74383b7096a07ac22b8c03086604dc02a809300a5002e09783b700161a8c0448027041e4cda013c0711811002e097894700e2002c60c8c11095610d45738ae500362f340568001019a487c607400b825e00c40978947004e1a84008883d00fe306c03a801500b60edc03283eb214e027c32a815502b6002c082804280ff04bc4a38c2c804f083c2cb84f1041e04bc1db859b0ad201d403283eb0126027c013815502b60c92038c01b179e306c0388c2302264aa2038c1dd025d01969a283e880b7016c63285d118d5016e2ea85e718c500c601881ad0c2e010a018c565002a0edc60d801b00b600c40538bdd07660fa44a383eb211646749a2825517c609bc04f85e70c922b640ad8ab7003e082a02dc3b7128e095402d807b07d20fac845919d07224d14252826f1e62429c0ad86e318b645ac603405b80e220940324015a5f60052029c07b0765010e00d8bce802b004400a805b0162032c04180012116031a00ac0110036422c00a8bd515be2b745ec800117b500560088c252116251c0088015003a30fc0e081ed0792103c280836e802b0edc1f584a5086a115422b867b0206041409b90a7002a00bc13380f921d60eb4225844904a22bbc716401b9836006c7c38042803704bc61480430036308c021801b077240cc93386ab0b4a42ba021cc0900a6010c03cd08b0081010e029804321160142029c12f00a6308c03a804300ee01e46028e5702460a8203cc01100ee01e46008e5502124c0c81b8e5a80f301dc0919097025a01e498190ab180d01e627281e680a7308c02180991851010e021908b0059010e03f807900ee010c04b801c8087002403f80790382061c219819118450046029804300220034026d0d3014d004602680530086025407b801101d2021c05383b903d640cc0f14087821a03ec04340118086025400880a701ee3d64021801101f6029a04ac0430136004405380950101004602683b90021026e04d804301e1026e02684c300a6010c04d81090152028c0538e212156395c0968123053e02d2051d1a900a5026e029804d0086026c84780a68137042456d40958226014e021803f211601360208043812a052c261921d00a6010c0a1906f0746222c026849c812b48740248095017e014c021814b009b41a4026409591220122039cfab0fe1014e029921d0296407c93e9313028649dc021822880a713140a1849d074645d41f580488087052402183a320dd010e04a91610086011c01780152206050c0e090592676026c261919d093a455c3629013027e0b3c1178af9014603540398053179d01ce9078f9b143e04ac03982af0552040c62383208147059c0b6835f0255026e0e08050812b01ec30e905f00a101be31086a480af01bc02b4093875a429c09b801520aa04041a19414807300e4a1f81c2811b3dec0514089898e3f5a03cc00d01550136366814d0be500e68eb81c0806f006c5a1402d9f0e034c004802d017205a2016c049001a00241688b0080330d2c1374009877e01e400485690b522a8c0068009003206347c3930b1e8a152c8098569077e01e41d986710b52251c72d893f02c2056c84b4019877e1a442b482130b350026004801916820632013d299059e0d140524019a1160026024908f001a012400c8b510aca00248bd85f30da5002600684012026009c0aa8161128e027c72d80091e82162c0724027801a100480983bf011a0244004858b013e251c0ad80e51cb500660248f87003217f43058b51004e00b427d8aa32606207a016c00d01420efc1f48079076620ec97d9303103e07b48e38594804f0efc00680790766006441d8b5107d2404c1fb8027005a0e4401b800923724c0c40f8e5b0d9605842ca854b127d00de2fe8af1013e05c43698277128e056c40f8e5b0cb224fa016c04702b9009e013800c803b001c62c4019877e01e41d98019211e113200cc077001b006404e800d0032423c002809a80332d4401b8019005a0efc048810301b20074057403780323e24020403180f201ec053402d803200dc03a40198422010400c8111006200b41c480af01160724049402da36e010200cc211015e00c4108804100ea3d5c04592fb0126174400c4025808200940188dcb005a00e2012c08901e2009402689b301e902260448025009a3d2c05689b301cd02264468025009a022405d89b301e502260c2802580fe0092026c03703ee013c2af804d000e022404a857f0b96)) (q (ReplayFast.packedGroup 6 0x1f403c80a7009609e467480590996075a01ad2fb006a0e0c689902b0cfa345a030c03f0006009c2538435079e32d41c18086804f009c030842f00e6067401a8d0080c30184039d08b19c501860ce81ae804f009c023819d014a323a013cce3004e322a001c03f00063392027cd0700f606f2025c3b7128e028c7a28187086607b425284550a8219ec8bb401ba116006c53c85ff04e6013c1db83eb0022132c0af8a1d0cb2012a027c037009e006c0818a7900e6244c1f1806101022c8a039c08100222d5a030cb5d14f224642f0801b0206020458b8b2b216640a458d404f94f2240200dca7904e60a04127887d0036013c042401b8c1a00ec03f802b0bfe09fc00886090c1e0294226801b09fa00a450e807314f2118c48889151202103c03093c71781021646c80b310d90086022802080cb00ac032406d80ae3d62033c03700a101960338064806f00dc02b908b00da023401483b900620224042408d87720232044c013037a26cc8198db6810b01b40188e431c0e36b427280b91ca643dc9cc802880db0ee4018801108d22234042808902064c0c0368e771cfe2acc72f406d8b4a116c21a806c811b023c87b8216810b0ee423480852025007e8298151003d02261dc8469007601d40aa9012806f00dc87b8031005236cc4d980c8806f40b40818011006e3a0c8598e7a80cb019400f405783ee015c02883b91e823e2404880290026022409191f28113015c0fb8f410052004c1dc80911f123834091878680af015c03d80892116080c39d801113ee3912044c057211639ec04480111d0502264fb807b80f6422c02b407b9972004465d807b257a26cc65a8c85008e029203dc03b00ea04b485580a5190901ce006809c80df09dc13a822880d700ec0394069801a00f2027c04f01b9008602781f280170084005401f803e002a033c0db001501960f2800a80c30e2400540298052002a015c02b001500ee01d800a80471b54011405fa176004a020c0fd002500e603485ac800700d40014021807601aa00fc03b00cd005697c8014803b074c0094017808e0e02009c0130162022402381530142022c021804f00220294845801d076e4bec4a383e907d6014c0f88033012e129400b80930cf6161c4f68eb3270a3ab200ec089008e02940088013003a007c75d8eb91d6610bc6e0401f8006054a00ec0b10a46007c05b801c803f148c0448047014a004400980b100ca074410d8e1b085e368200ec0b10a4613e402781f102a6422c044804300e2011c05280110026022c4ea801d003e191429d85010702106c2fe86070caa196c8bd84cb06c61c6a00fc9f313de148c0a989ed13e2014c8d386eb07c618140308e4c803b054c84585230026013c05881f109f2022402380a500660044045801d01260ee4056401d8a460e945c4866907d627b4386806e80270224058804702a64a44009804307021f8c0518e47009e0044067841b017a07c44f681530112011c0098381009e4a440088043019e106c2fe89e301621f8c05180bd03e20102009c04f016202240238153252207c4021809916ba00840098219042a0edc0c3801d22ee00e402f831904aa029c0ac82b8803b00840588089002608640c38153008e145494880110142010c27d858f0c46005e0a983b7128e056c05740138112022c2dc81530772024c0588047252200440098017014a205a00bd08b02a5004e00b8089008e054c1dc8013011616e404980b10a2a013c94881f101322d748bb807b0cf6007c00e8f9f13c90076044808b0b72054c1dc80930866404c2528454802f004c044808b0b72054c1dc80930866404c2528515008e4a44058809916ba13748bb807b0cf6005c27184551d59005e22a8e14802702240238153252202c40278013002e02d2009c0b102a602240108217008e4a4427c808b0b720ee404985bb00220284021815320260ee402380a5098e132c042815b00260234726801d155e2ab2010c089011616e40a98047252202c4021802101760ee48098155012100860a983b70042166205dc0890162011c0a9929109f20314a3c84f9009e07c475c8e1900ca23ba05bd3c7016b060c70c40978cba095413b8096816302c40a983b5077202240088047014a02b2058c1530112004402383eb014a131c042922d015902be0118e4c815b02b466491651b7902b60b190b3136636fa041c6b3010502269c880ad0112054c74d905f1d3102b695e8e3e8113004404493911d350226056803102a602244b193031c9902b695e90d3198902260848da6806b0e0c044401b814602b2009c0130035000e01a8002815b05c400140ab81a2000a019c033000502a605b8002814f2be400140a5a14e000a051c1c1000502865788002813f4f44001409da422000a04dc37300050146028800281334cd40014097a376000a04ad0bf0005024e0099212811746540014089a47e000a043d2630005021691c8002810716d4001407f8026171a03ed19d000501ee00990d480f30284001407780260eca01dc03b000501d604f800280e73dc40014071827a000a034c1410005011e023800280cb3eac0398eb8808b000c02281bb1ee100660098003134e006482a40398072000a026c0030ad6013202fc1c30aca0c4c2ca404181ae010201ec0030026484425c91951e621f8c01e405b802204c202ac1b11a11) (q (ReplayFast.packedGroup 5 0x64034800b001a01d4096806b043e002425a8013002e017423191052156324200bd0b31265004e25a916b022642cc22b8dbf1baa37dc1cb839d0bce4b52004ce8700122e1c6764009894e2e1c8b58dda8007002400180130036459400b401ba75e029200bd1250101004e00480030002005c00e85230802251c040805f113e04340178021056a029443f891a801300044a38011006200247c38013003604e4087868121663a1a00dca9f01ae04543928da4802700c46d68001032e0022000c037000200440368cff0006341c01d84a7014a07ac64a400d807601d4050806b0052007c8dc400b876e159402690fc8003008c0008013004e004c01d8075025a029400890ab1b7d00067fd80230ae2009401b8033007601d403880a501420194008801b0002011404a8aff171a2c72000cffb004615c40128037006600ac008800b001a2c1c5818cb5000232ea012c023004a00d401380338006080c0194027804600d401d8075014a04b401e8b872222009a01ed0b3004500d62b88036804f118c077800d205500962b88011004a07f401a8027007601d40968037215640e4648402783fa15c47ac8026806b00c4052803b00673d640014025802200946d280311ff6329a012c9b300764ddc03a40238ae2008c0128027806e000a012c0231ff6004a011c03b014a15c403380571b5a3b1c65c40178006004c008801700464bec01293c91ccd0096009801100060edc4a3801900463d14a3d854125fa070a011c017076e251c00c80230ec6009402180a5004e422c78c8f1b030e09540314027810204346d8402381da026c79192bd1dd9005e00b89470baa3a1c74692fb257a39a200bc3b7128e006400b92fb0156422c49c89210046434c73b40238d66121473f8b871cd1005e1db894700323a0495a8e8c800700440098003197a008c00b91391969005e00b8cbf002e011c05280230006009c03d8f68804f157c6828ef31925005e0ee83b7000600f44a38047014a02840458043004616840298033002e01dc912806f20a6157432e8027197a00743ed89e922662c22013ccfb19fa340c2e880828047008c8458cb88047000c01380470086029409680232156325a011c047014a02840218099089e00d41db89470aca028c0c38255086612940ad845508ae19ec2ca81cb0046205c1078494806b32ec21a84a708aa19ec01a89b3192900d600d80a701c200d466182af056e056438f40278006009c95e80550ec603b4027902b1d0d00d600d80a704f201e465e80411966042c04f91411909009e675876301da33a481580588007006c01f80a90006009c21a84a708aa19ec030803519d6) (ReplayFast.packedGroup 3 0x180010092000e002800300a100168458009023e001400386a30776002c00880c1024e47ac42091e7099207d493f843f0e3600e4369400b86c2001e001805b2116002c23e802d031a003c26480068017422c01680c305e61a640058e5b211600b4003400ba1160026008800e800f47240be4003a11600060088001076e251c00c80030076005403a80a500d204b4005800d0012001c07580131d0e101c6f94013894e2e1c8b58dd6800f001c78c40098002000c008803b014a00541db8947003201a4005800d00ea04b400480071e2637bc8548d008013000400180110076029400a83b7128e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31721 : (runProg 6 (evenMask 217) (s31721,get4 s31721 0) p31721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h80 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s31721 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4456 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1110,Z5441,Z1110,Z1110⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6768,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2935 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R Z4762 u8 8) u72 72),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1385 91),(R (R (R Z5757 u36 36) u42 42) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2389,Z6899,Z2389,Z2389⟩,⟨Z3174,(R (R Z7623 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z670,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z670,Z670⟩,⟨Z1531,Z6040,Z1531,Z1531⟩,⟨Z2594,Z7025,Z2594,Z2594⟩,⟨Z3291,Z7810,Z3291,Z3291⟩⟩,⟨⟨Z898,Z5127,Z898,Z898⟩,⟨(R Z1817 u103 103),(R Z6470 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7148,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4544,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R Z5538 u120 120),Z1158,Z1158⟩,⟨Z2222,(R (R Z6810 u21 21) u85 85),Z2222,Z2222⟩,⟨(R u121 Z2973 121),Z7519,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4792 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1403 27),(R Z5789 u42 42),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2433 u103 103),Z6950,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3202,(R Z7659 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z707,(R (R (R Z4879 u8 8) u72 72) u120 120),Z707,Z707⟩,⟨Z1548,Z6088,Z1548,Z1548⟩,⟨Z2646,Z7060,Z2646,Z2646⟩,⟨Z3339,Z7842,Z3339,Z3339⟩⟩,⟨⟨Z926,Z5176,Z926,Z926⟩,⟨(R u101 Z1890 101),Z6590,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,(R Z7308 u88 88),Z2806,Z2806⟩,(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4648,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1219,(R Z5648 u120 120),Z1219,Z1219⟩,⟨(R u101 Z2311 101),Z6851,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7570 u21 21) u85 85) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1477,(R Z5824 u120 120),Z1477,Z1477⟩,⟨Z2469,(R (R Z6969 u21 21) u85 85),Z2469,Z2469⟩,⟨Z3246,Z7701,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z758 80),Z4946,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1586 91),Z6276,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2676,(R (R (R Z7095 u21 21) u85 85) u88 88),Z2676,Z2676⟩,Z3616⟩,⟨⟨(R u91 Z977 91),(R Z5323 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1959 37),Z6678,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7339 u88 88),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z4138⟩⟩,⟨⟨⟨Z181,(R Z4720 u120 120),Z181,Z181⟩,⟨Z1351,(R Z5722 u42 42),Z1351,Z1351⟩,⟨Z2358,Z6877,Z2358,Z2358⟩,⟨(R u57 Z3106 57),(R (R Z7600 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z621,(R (R Z4838 u8 8) u72 72),Z621,Z621⟩,⟨Z1508,Z5957,Z1508,Z1508⟩,⟨Z2554,Z7001,Z2554,Z2554⟩,⟨Z3270,Z7786,Z3270,Z3270⟩⟩,⟨⟨(R u80 Z819 80),(R Z5079 u42 42),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1648 80),(R (R Z6406 u21 21) u85 85),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u37 Z2712 37),(R Z7116 u88 88),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3861⟩,⟨⟨Z1019,(R Z5382 u42 42),Z1019,Z1019⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6729,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2874,Z7373,Z2874,Z2874⟩,(R Z4300 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5454 u36 36),Z1114,Z1114⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6793 u21 21) u85 85),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2941 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z290,(R (R Z4767 u8 8) u72 72),Z290,Z290⟩,⟨(R u91 Z1390 91),(R Z5772 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2404 u175 175),Z6921,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3186,(R (R Z7627 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u10 Z678 10),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1535,(R (R Z6052 u21 21) u85 85),Z1535,Z1535⟩,⟨Z2616,Z7029,Z2616,Z2616⟩,⟨Z3297,Z7815,Z3297,Z3297⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z5144 u120 120),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1863,(R Z6478 u88 88),Z1863,Z1863⟩,⟨Z2786,Z7159,Z2786,Z2786⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4554 u36 36) u42 42),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5583 u120 120),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),(R (R Z6815 u21 21) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2977 121),Z7541,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4796 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1423 91),(R Z5799 u42 42),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,Z6955,Z2437,Z2437⟩,⟨Z3207,(R Z7665 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z717,(R (R Z4887 u8 8) u72 72),Z717,Z717⟩,⟨Z1552,Z6096,Z1552,Z1552⟩,⟨Z2651,Z7066,Z2651,Z2651⟩,⟨Z3512,Z7849,Z3512,Z3512⟩⟩,⟨⟨Z930,(R Z5187 u120 120),Z930,Z930⟩,⟨(R u101 Z1898 101),Z6616,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2811,(R (R Z7321 u21 21) u85 85),Z2811,Z2811⟩,(R (R (R Z4034 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4662,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5661,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),Z6857,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),(R (R (R Z7575 u21 21) u85 85) u88 88),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4815 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1495 u85 85),Z5850,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u80 Z2477 80),(R Z6976 u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3257,Z7719,Z3257,Z3257⟩⟩,⟨⟨Z765,(R Z5021 u42 42),Z765,Z765⟩,⟨(R u91 Z1596 91),(R Z6353 u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2683,(R (R Z7101 u21 21) u85 85),Z2683,Z2683⟩,Z3780⟩,⟨⟨Z985,(R Z5353 u36 36),Z985,Z985⟩,⟨(R u37 Z1969 37),Z6708,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2862,Z7344,Z2862,Z2862⟩,(R Z4156 u42 42)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4730,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1357 u74 74),Z5735,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2369,Z6882,Z2369,Z2369⟩,⟨(R u121 Z3136 121),(R (R Z7604 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z645,(R (R Z4843 u8 8) u72 72),Z645,Z645⟩,⟨Z1512,(R (R Z5978 u21 21) u85 85),Z1512,Z1512⟩,⟨Z2568,Z7006,Z2568,Z2568⟩,⟨Z3274,Z7790,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z826 80),Z5089,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6420 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),Z7124,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3874⟩,⟨⟨Z1031,(R Z5387 u42 42),Z1031,Z1031⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R Z6736 u88 88),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨Z2878,Z7383,Z2878,Z2878⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4518 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R (R Z5464 u36 36) u42 42),Z1140,Z1140⟩,⟨Z2207,Z6800,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R Z7503 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4781 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1394,(R Z5777 u36 36),Z1394,Z1394⟩,⟨Z2414,Z6927,Z2414,Z2414⟩,⟨Z3193,(R (R Z7631 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨(R u10 Z688 10),(R (R (R Z4868 u8 8) u42 42) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1540,Z6068,Z1540,Z1540⟩,⟨Z2627,Z7033,Z2627,Z2627⟩,⟨Z3306,Z7834,Z3306,Z3306⟩⟩,⟨⟨Z914,(R Z5154 u36 36),Z914,Z914⟩,⟨(R (R Z1868 u98 98) u108 108),Z6498,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2798,Z7164,Z2798,Z2798⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4596 u42 42),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1202,(R Z5594 u120 120),Z1202,Z1202⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R Z6823 u88 88),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2981 121),Z7554,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4800 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1427 91),(R Z5805 u42 42),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,(R (R (R Z6959 u21 21) u85 85) u88 88),Z2443,Z2443⟩,⟨Z3211,(R Z7676 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z742,(R (R (R Z4894 u8 8) u72 72) u120 120),Z742,Z742⟩,⟨(R u27 Z1565 27),(R (R Z6120 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2658,Z7084,Z2658,Z2658⟩,Z3570⟩,⟨⟨Z934,(R (R Z5268 u36 36) u42 42),Z934,Z934⟩,⟨(R u101 Z1903 101),Z6624,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2824,(R (R Z7328 u21 21) u85 85),Z2824,Z2824⟩,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z4680 u120 120),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5703 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2339,Z6862,Z2339,Z2339⟩,⟨Z3093,(R (R Z7580 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,(R Z5857 u120 120),Z1500,Z1500⟩,⟨(R u57 Z2499 57),(R Z6980 u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3262,Z7772,Z3262,Z3262⟩⟩,⟨⟨(R u80 Z804 80),(R Z5027 u42 42),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1606,Z6366,Z1606,Z1606⟩,⟨Z2693,(R (R Z7105 u21 21) u85 85),Z2693,Z2693⟩,Z3828⟩,⟨⟨Z1005,(R (R Z5373 u36 36) u42 42),Z1005,Z1005⟩,⟨(R u37 Z1973 37),(R Z6719 u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2866,Z7362,Z2866,Z2866⟩,Z4182⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4752 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1377 27),(R Z5747 u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2376,(R Z6889 u88 88),Z2376,Z2376⟩,⟨(R u121 Z3143 121),(R (R Z7609 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z651,(R (R Z4848 u8 8) u72 72),Z651,Z651⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨Z2580,Z7011,Z2580,Z2580⟩,⟨Z3278,Z7794,Z3278,Z3278⟩⟩,⟨⟨Z830,Z5099,Z830,Z830⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R Z6438 u21 21) u85 85),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2753,Z7139,Z2753,Z2753⟩,Z3880⟩,⟨⟨(R Z1038 u88 88),Z5405,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u121 Z2093 121),Z6742,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2885,Z7387,Z2885,Z2885⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5472 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z6805,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7509 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R (R Z4785 u8 8) u72 72),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R u27 Z1399 27),(R (R Z5783 u36 36) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z6931,Z2427,Z2427⟩,⟨Z3198,(R Z7654 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u80 Z699 80),(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1544,Z6080,Z1544,Z1544⟩,⟨Z2641,Z7054,Z2641,Z2641⟩,⟨Z3313,Z7838,Z3313,Z3313⟩⟩,⟨⟨Z921,(R Z5162 u42 42),Z921,Z921⟩,⟨(R u37 Z1880 37),Z6578,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2802 u120 120),Z7169,(R Z2802 u120 120),(R Z2802 u120 120)⟩,(R (R (R Z4014 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4614 u42 42),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1210,Z5606,Z1210,Z1210⟩,⟨(R u37 Z2291 37),Z6833,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7560,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R Z4804 u8 8) u42 42) u72 72),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1446,(R (R Z5812 u42 42) u120 120),Z1446,Z1446⟩,⟨(R u44 Z2452 44),(R (R Z6965 u21 21) u85 85),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3239,(R Z7682 u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u80 Z753 80),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1572 27),Z6166,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2670 u36 36) u180 180),Z7091,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,Z3589⟩,⟨⟨(R u27 Z954 27),Z5316,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1935 101),Z6662,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2845,(R Z7334 u88 88),Z2845,Z2845⟩,(R Z4088 u42 42)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4708,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u10 Z1324 10),(R (R Z5713 u36 36) u120 120),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6872,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R Z3101 u108 108),(R (R Z7586 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z596 80),(R (R (R Z4829 u8 8) u42 42) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1504,(R Z5870 u120 120),Z1504,Z1504⟩,⟨(R u121 Z2532 121),Z6987,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3266,Z7782,Z3266,Z3266⟩⟩,⟨⟨(R u80 Z810 80),(R Z5053 u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1631 u16 16),Z6394,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2698 u120 120),(R Z7112 u88 88),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3841⟩,⟨⟨Z1013,(R (R Z5378 u36 36) u120 120),Z1013,Z1013⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6725,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2870,Z7367,Z2870,Z2870⟩,Z4264⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4757 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1381 91),Z5751,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2380,Z6895,Z2380,Z2380⟩,⟨Z3155,(R (R Z7619 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z665,(R (R (R Z4855 u8 8) u72 72) u120 120),Z665,Z665⟩,⟨Z1520,Z6022,Z1520,Z1520⟩,⟨(R Z2590 u98 98),Z7015,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3282,Z7805,Z3282,Z3282⟩⟩,⟨⟨(R Z878 u85 85),Z5116,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1811,(R Z6450 u88 88),Z1811,Z1811⟩,⟨Z2766,Z7143,Z2766,Z2766⟩,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1106,(R Z5412 u120 120),Z1106,Z1106⟩,⟨(R u121 Z2106 121),Z6747,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z7392,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1111,Z5443,Z1111,Z1111⟩,⟨(R (R Z2166 u74 74) u108 108),Z6774,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R Z4764 u8 8) u72 72) u120 120),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1387 91),(R (R Z5758 u36 36) u42 42),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2392,Z6900,Z2392,Z2392⟩,⟨Z3178,(R (R Z7624 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z671,(R (R (R Z4861 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨Z1532,(R (R Z6049 u21 21) u85 85),Z1532,Z1532⟩,⟨Z2600,Z7026,Z2600,Z2600⟩,⟨Z3293,Z7811,Z3293,Z3293⟩⟩,⟨⟨Z901,(R Z5128 u36 36),Z901,Z901⟩,⟨Z1850,(R Z6471 u88 88),Z1850,Z1850⟩,⟨(R (R Z2778 u38 38) u182 182),Z7150,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R (R Z5542 u36 36) u42 42),Z1193,Z1193⟩,⟨(R u44 Z2229 44),(R (R Z6812 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2974 121),Z7531,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4793 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1404 27),(R Z5793 u42 42),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2434 u103 103),Z6951,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3204,(R Z7661 u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4882 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1549,Z6090,Z1549,Z1549⟩,⟨Z2647,Z7062,Z2647,Z2647⟩,⟨Z3508,Z7844,Z3508,Z3508⟩⟩,⟨⟨Z927,Z5177,Z927,Z927⟩,⟨(R u101 Z1891 101),Z6592,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2807,Z7312,Z2807,Z2807⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1224 u8 8) u152 152),(R Z5649 u120 120),(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R u101 Z2313 101),Z6853,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7572 u21 21) u85 85) u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4810 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,(R Z5847 u120 120),Z1483,Z1483⟩,⟨(R u80 Z2470 80),(R (R Z6970 u21 21) u85 85),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3247,Z7702,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z759 80),Z4947,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1590 91),Z6282,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2677,(R (R Z7096 u21 21) u85 85),Z2677,Z2677⟩,Z3619⟩,⟨⟨(R u91 Z979 91),Z5325,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1960 37),Z6688,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7340 u88 88),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z4142⟩⟩,⟨⟨⟨Z182,Z4722,Z182,Z182⟩,⟨(R Z1354 u74 74),(R Z5723 u42 42),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2365,Z6879,Z2365,Z2365⟩,⟨(R u57 Z3112 57),(R (R Z7601 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z622,(R (R (R Z4839 u8 8) u36 36) u72 72),Z622,Z622⟩,⟨Z1509,Z5959,Z1509,Z1509⟩,⟨(R u34 Z2557 34),Z7003,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3271,Z7787,Z3271,Z3271⟩⟩,⟨⟨(R u80 Z822 80),Z5082,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1651 80),(R (R Z6414 u21 21) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2714 37),Z7119,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3862⟩,⟨⟨Z1025,(R Z5383 u42 42),Z1025,Z1025⟩,⟨Z2048,Z6730,Z2048,Z2048⟩,⟨Z2875,Z7374,Z2875,Z2875⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R Z5460 u120 120),Z1115,Z1115⟩,⟨Z2170,(R Z6794 u88 88),Z2170,Z2170⟩,⟨(R u121 Z2942 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4776 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1391 91),(R Z5774 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2406 u175 175),Z6923,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3187,(R (R Z7628 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z679,(R (R (R Z4865 u8 8) u36 36) u72 72),Z679,Z679⟩,⟨Z1537,(R Z6054 u88 88),Z1537,Z1537⟩,⟨Z2621,Z7030,Z2621,Z2621⟩,⟨Z3300,Z7816,Z3300,Z3300⟩⟩,⟨⟨Z910,Z5146,Z910,Z910⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6480 u88 88),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2788,Z7160,Z2788,Z2788⟩,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4556 u36 36) u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5587,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R Z6816 u21 21) u85 85),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2978 121),Z7544,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4797 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),(R Z5800 u42 42),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,Z6956,Z2438,Z2438⟩,⟨Z3208,(R Z7673 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4888 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1554 27),Z6098,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2652,Z7067,Z2652,Z2652⟩,⟨Z3564,Z7850,Z3564,Z3564⟩⟩,⟨⟨Z931,(R Z5189 u120 120),Z931,Z931⟩,⟨(R u101 Z1899 101),Z6618,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2813,(R (R Z7324 u21 21) u85 85),Z2813,Z2813⟩,(R (R (R Z4036 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5670 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),Z6858,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3072 44),(R (R (R Z7576 u21 21) u85 85) u88 88),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,Z5851,Z1496,Z1496⟩,⟨(R u80 Z2481 80),(R Z6977 u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3258,Z7728,Z3258,Z3258⟩⟩,⟨⟨Z768,(R Z5022 u42 42),Z768,Z768⟩,⟨(R u91 Z1597 91),(R Z6354 u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2687,(R (R Z7102 u21 21) u85 85),Z2687,Z2687⟩,Z3783⟩,⟨⟨Z989,(R Z5354 u42 42),Z989,Z989⟩,⟨(R u37 Z1970 37),Z6713,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2863,Z7347,Z2863,Z2863⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1358 u74 74),Z5736,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2371,Z6883,Z2371,Z2371⟩,⟨(R u121 Z3137 121),(R (R Z7606 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z647,(R (R (R Z4845 u8 8) u72 72) u120 120),Z647,Z647⟩,⟨Z1513,(R Z5982 u88 88),Z1513,Z1513⟩,⟨Z2571,Z7007,Z2571,Z2571⟩,⟨Z3275,Z7791,Z3275,Z3275⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5090,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6426 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2738 101),Z7125,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3875⟩,⟨⟨Z1035,(R Z5399 u120 120),Z1035,Z1035⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z6737,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨Z2879,Z7384,Z2879,Z2879⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z5468 u36 36),Z1141,Z1141⟩,⟨Z2209,Z6801,Z2209,Z2209⟩,⟨Z2946,(R Z7504 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z298,(R (R Z4782 u8 8) u72 72),Z298,Z298⟩,⟨(R u27 Z1395 27),(R Z5778 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,Z6928,Z2418,Z2418⟩,⟨Z3195,(R (R Z7632 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4869 u8 8) u42 42) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1541,Z6070,Z1541,Z1541⟩,⟨Z2630,Z7034,Z2630,Z2630⟩,⟨Z3309,Z7835,Z3309,Z3309⟩⟩,⟨⟨Z916,(R Z5155 u36 36),Z916,Z916⟩,⟨(R Z1869 u108 108),Z6518,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2799,Z7165,Z2799,Z2799⟩,(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4606 u42 42) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1205,Z5596,Z1205,Z1205⟩,⟨Z2276,(R Z6824 u88 88),Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7556,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4801 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1428 91),(R Z5806 u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2446 44),(R (R Z6960 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3219,(R Z7678 u88 88),Z3219,Z3219⟩⟩,⟨⟨Z744,(R (R Z4895 u8 8) u72 72),Z744,Z744⟩,⟨(R u27 Z1566 27),(R Z6122 u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2660,Z7086,Z2660,Z2660⟩,Z3572⟩,⟨⟨Z935,(R Z5282 u42 42),Z935,Z935⟩,⟨(R (R u101 Z1904 101) u103 103),Z6626,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2829 u183 183),(R (R Z7329 u21 21) u85 85),(R Z2829 u183 183),(R Z2829 u183 183)⟩,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4688,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5708 u36 36) u42 42),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2345,Z6869,Z2345,Z2345⟩,⟨Z3096,(R (R Z7582 u21 21) u85 85),Z3096,Z3096⟩⟩,⟨⟨Z560,(R (R Z4826 u8 8) u72 72),Z560,Z560⟩,⟨Z1501,(R Z5858 u120 120),Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R Z6981 u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z7773,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z806 80),Z5042,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1621,Z6370,Z1621,Z1621⟩,⟨(R Z2694 u120 120),(R (R Z7106 u21 21) u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3829⟩,⟨⟨Z1008,(R Z5375 u36 36),Z1008,Z1008⟩,⟨(R u37 Z1974 37),Z6720,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2867,Z7364,Z2867,Z2867⟩,Z4184⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4753 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1378 91),(R Z5748 u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2377,Z6890,Z2377,Z2377⟩,⟨(R u121 Z3144 121),(R (R Z7610 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z654,(R (R (R Z4849 u8 8) u36 36) u72 72),Z654,Z654⟩,⟨Z1517,Z6010,Z1517,Z1517⟩,⟨Z2582,Z7012,Z2582,Z2582⟩,⟨Z3279,Z7795,Z3279,Z3279⟩⟩,⟨⟨(R u65 Z859 65),Z5100,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R Z6440 u21 21) u85 85),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2755,Z7140,Z2755,Z2755⟩,Z3881⟩,⟨⟨(R Z1040 u88 88),Z5406,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2096 121),Z6743,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2923 57),Z7388,(R u57 Z2923 57),(R u57 Z2923 57)⟩,(R Z4386 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4538 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5490 u120 120),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R (R (R Z6806 u21 21) u85 85) u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7510 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R (R Z4788 u8 8) u72 72),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R u27 Z1400 27),(R (R Z5784 u36 36) u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2429 u103 103),(R (R Z6946 u21 21) u85 85),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3199,(R Z7655 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z700 80),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1545,Z6082,Z1545,Z1545⟩,⟨Z2642,(R (R Z7055 u21 21) u85 85),Z2642,Z2642⟩,⟨(R Z3314 u120 120),Z7839,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z922,(R Z5163 u42 42),Z922,Z922⟩,⟨(R u37 Z1881 37),Z6580,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2803 u120 120),Z7170,(R Z2803 u120 120),(R Z2803 u120 120)⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4616 u42 42),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1212,(R (R Z5608 u36 36) u42 42),Z1212,Z1212⟩,⟨(R u101 Z2304 101),Z6835,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7565,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R Z4806 u8 8) u72 72),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1469 u21 21),(R (R Z5813 u42 42) u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2463,(R (R Z6966 u21 21) u85 85),Z2463,Z2463⟩,⟨Z3240,(R Z7683 u88 88),Z3240,Z3240⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4901 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1580 91),(R Z6246 u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2671 u36 36) u180 180),Z7092,(R (R Z2671 u36 36) u180 180),(R (R Z2671 u36 36) u180 180)⟩,Z3596⟩,⟨⟨(R u91 Z967 91),(R Z5317 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),Z6664,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,(R Z7335 u88 88),Z2850,Z2850⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨Z175,(R Z4710 u120 120),Z175,Z175⟩,⟨Z1329,(R Z5714 u36 36),Z1329,Z1329⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6873,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R Z3102 u108 108),(R (R Z7587 u21 21) u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4831 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1505,(R Z5871 u120 120),Z1505,Z1505⟩,⟨Z2537,Z6988,Z2537,Z2537⟩,⟨Z3267,Z7783,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z813 80),Z5073,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1635 80),Z6398,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2699 u120 120),(R Z7113 u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3858⟩,⟨⟨Z1014,(R Z5379 u36 36),Z1014,Z1014⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6726,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2871,Z7369,Z2871,Z2871⟩,(R Z4277 u42 42)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1382 91),(R (R Z5754 u36 36) u42 42),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2381,Z6896,Z2381,Z2381⟩,⟨Z3158,(R (R Z7620 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z666,(R (R Z4856 u8 8) u72 72),Z666,Z666⟩,⟨Z1527,Z6026,Z1527,Z1527⟩,⟨(R Z2591 u98 98),Z7022,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3283,Z7806,Z3283,Z3283⟩⟩,⟨⟨Z883,(R Z5117 u36 36),Z883,Z883⟩,⟨(R Z1812 u103 103),(R Z6458 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2768,Z7144,Z2768,Z2768⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z1107,Z5431,Z1107,Z1107⟩,⟨(R u121 Z2109 121),Z6765,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z7395,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4436 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4468,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1112,(R Z5444 u36 36),Z1112,Z1112⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6776,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),(R (R Z4765 u8 8) u72 72),(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1388 91),(R (R Z5760 u36 36) u42 42),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R (R Z6919 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3180,(R (R Z7625 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u10 Z676 10),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1533,(R (R Z6050 u21 21) u85 85),Z1533,Z1533⟩,⟨Z2601,Z7027,Z2601,Z2601⟩,⟨Z3294,Z7813,Z3294,Z3294⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5136,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1851,(R Z6472 u88 88),Z1851,Z1851⟩,⟨(R (R Z2779 u38 38) u182 182),Z7151,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩,(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1194,(R Z5552 u42 42),Z1194,Z1194⟩,⟨(R u44 Z2230 44),(R (R Z6813 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2975 121),Z7533,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4794 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1421 91),(R Z5796 u42 42),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z6953,Z2435,Z2435⟩,⟨Z3205,(R Z7662 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1550,Z6092,Z1550,Z1550⟩,⟨Z2648,Z7063,Z2648,Z2648⟩,⟨Z3509,Z7845,Z3509,Z3509⟩⟩,⟨⟨Z928,(R Z5179 u120 120),Z928,Z928⟩,⟨(R u101 Z1892 101),Z6606,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2808,Z7315,Z2808,Z2808⟩,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4658 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1225 u8 8) u152 152),Z5656,(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨(R u101 Z2316 101),Z6854,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,(R (R (R Z7573 u21 21) u85 85) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4811 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1489,(R Z5848 u120 120),Z1489,Z1489⟩,⟨(R u80 Z2471 80),(R Z6973 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3251,Z7703,Z3251,Z3251⟩⟩,⟨⟨(R u80 Z760 80),(R Z4948 u120 120),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1591 91),Z6284,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2681,(R (R Z7098 u21 21) u85 85),Z2681,Z2681⟩,Z3620⟩,⟨⟨(R u91 Z980 91),(R Z5342 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1961 37),Z6696,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2858 u103 103),(R Z7341 u88 88),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z4146⟩⟩,⟨⟨⟨Z187,Z4724,Z187,Z187⟩,⟨Z1355,(R Z5724 u42 42),Z1355,Z1355⟩,⟨Z2367,Z6880,Z2367,Z2367⟩,⟨(R u57 Z3118 57),(R (R Z7602 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z640 u141 141),(R (R (R Z4840 u8 8) u42 42) u72 72),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1510,Z5973,Z1510,Z1510⟩,⟨(R u34 Z2560 34),Z7004,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3272,Z7788,Z3272,Z3272⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z5084 u120 120),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1654 u88 88),(R (R Z6416 u21 21) u85 85),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u101 Z2729 101),Z7122,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3864⟩,⟨⟨Z1029,(R Z5384 u42 42),Z1029,Z1029⟩,⟨(R (R Z2058 u103 103) u120 120),Z6734,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨Z2876,Z7375,Z2876,Z2876⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,Z5461,Z1138,Z1138⟩,⟨(R u44 Z2171 44),Z6795,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2943 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4777 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1392 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z6924,Z2411,Z2411⟩,⟨Z3188,(R (R Z7629 u21 21) u85 85),Z3188,Z3188⟩⟩,⟨⟨Z680,(R (R (R Z4866 u8 8) u36 36) u72 72),Z680,Z680⟩,⟨Z1538,(R Z6056 u88 88),Z1538,Z1538⟩,⟨Z2623,Z7031,Z2623,Z2623⟩,⟨Z3302,Z7817,Z3302,Z3302⟩⟩,⟨⟨Z911,(R (R Z5148 u36 36) u42 42),Z911,Z911⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6486 u88 88),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2796,Z7161,Z2796,Z2796⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4574 u36 36) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5588 u36 36),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R Z6817 u21 21) u85 85),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2979 121),Z7545,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4798 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),(R (R Z5803 u42 42) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2440 44),Z6957,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3209,(R Z7674 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z724,(R (R (R Z4890 u8 8) u72 72) u120 120),Z724,Z724⟩,⟨(R u27 Z1558 27),Z6100,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2654,(R (R Z7082 u21 21) u85 85),Z2654,Z2654⟩,⟨Z3566,Z7851,Z3566,Z3566⟩⟩,⟨⟨Z932,Z5190,Z932,Z932⟩,⟨(R u101 Z1901 101),Z6620,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2815,(R (R Z7326 u21 21) u85 85),Z2815,Z2815⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z4672,Z139,Z139⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5677 u42 42),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2325,Z6859,Z2325,Z2325⟩,⟨Z3074,(R (R (R Z7577 u21 21) u85 85) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4817 u8 8) u42 42) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1498 u85 85),(R Z5853 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2482 u108 108),(R Z6978 u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3259,Z7770,Z3259,Z3259⟩⟩,⟨⟨Z770,(R (R Z5025 u42 42) u120 120),Z770,Z770⟩,⟨(R u91 Z1598 91),(R Z6355 u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2688,(R (R Z7103 u21 21) u85 85),Z2688,Z2688⟩,Z3786⟩,⟨⟨Z1001,Z5367,Z1001,Z1001⟩,⟨(R u37 Z1971 37),Z6717,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2864,Z7349,Z2864,Z2864⟩,Z4178⟩⟩,⟨⟨⟨Z191,(R (R (R Z4742 u8 8) u42 42) u72 72),Z191,Z191⟩,⟨(R u27 Z1364 27),Z5737,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2374,Z6887,Z2374,Z2374⟩,⟨(R u121 Z3138 121),(R (R Z7607 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z648,(R (R Z4846 u8 8) u72 72),Z648,Z648⟩,⟨Z1514,Z5994,Z1514,Z1514⟩,⟨Z2574,Z7008,Z2574,Z2574⟩,⟨Z3276,Z7792,Z3276,Z3276⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5091,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1765,(R (R Z6430 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u101 Z2740 101),Z7126,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3877⟩,⟨⟨(R Z1036 u88 88),Z5403,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6739,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2881,Z7385,Z2881,Z2881⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4526,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z5469 u36 36) u120 120),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2211,Z6803,Z2211,Z2211⟩,⟨(R u57 Z2947 57),(R Z7506 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z300,(R (R Z4783 u8 8) u72 72),Z300,Z300⟩,⟨(R u27 Z1396 27),(R (R Z5779 u36 36) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2420,Z6929,Z2420,Z2420⟩,⟨Z3196,(R Z7640 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u10 Z690 10),(R (R (R Z4870 u8 8) u42 42) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1542,Z6072,Z1542,Z1542⟩,⟨Z2632,Z7035,Z2632,Z2632⟩,⟨(R Z3311 u120 120),Z7836,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z918,(R Z5158 u42 42),Z918,Z918⟩,⟨(R (R Z1870 u98 98) u108 108),Z6570,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2800 u120 120),Z7167,(R Z2800 u120 120),(R Z2800 u120 120)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4608 u42 42) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,Z5601,Z1206,Z1206⟩,⟨(R u37 Z2278 37),(R Z6826 u88 88),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2998,Z7558,Z2998,Z2998⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R Z4802 u8 8) u72 72),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1429 91),(R (R Z5807 u42 42) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2447 44),(R (R Z6962 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3233,(R Z7679 u88 88),Z3233,Z3233⟩⟩,⟨⟨(R u80 Z751 80),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1570 27),Z6126,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2662,Z7087,Z2662,Z2662⟩,Z3574⟩,⟨⟨(R u27 Z941 27),Z5314,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1933 101),Z6658,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2830 u183 183),(R (R Z7330 u21 21) u85 85),(R Z2830 u183 183),(R Z2830 u183 183)⟩,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4692,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5710 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6870,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R Z3099 u108 108),(R (R Z7583 u21 21) u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z565,(R (R Z4827 u8 8) u72 72),Z565,Z565⟩,⟨Z1502,(R Z5863 u120 120),Z1502,Z1502⟩,⟨(R u121 Z2525 121),Z6983,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,Z7774,Z3264,Z3264⟩⟩,⟨⟨(R u80 Z807 80),(R Z5043 u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1628,Z6372,Z1628,Z1628⟩,⟨(R Z2695 u120 120),(R Z7109 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3830⟩,⟨⟨Z1011,(R Z5376 u36 36),Z1011,Z1011⟩,⟨Z2011,Z6722,Z2011,Z2011⟩,⟨Z2868,Z7365,Z2868,Z2868⟩,Z4252⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4755 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1379 91),(R Z5749 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2378,Z6892,Z2378,Z2378⟩,⟨(R u121 Z3149 121),(R (R Z7611 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z656,(R (R Z4852 u8 8) u72 72),Z656,Z656⟩,⟨Z1518,Z6014,Z1518,Z1518⟩,⟨Z2585,Z7013,Z2585,Z2585⟩,⟨Z3280,Z7803,Z3280,Z3280⟩⟩,⟨⟨(R u65 Z866 65),(R Z5106 u42 42),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1799,(R (R Z6442 u21 21) u85 85),Z1799,Z1799⟩,⟨Z2757,Z7141,Z2757,Z2757⟩,Z3883⟩,⟨⟨(R Z1041 u88 88),(R Z5408 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2100 121),Z6744,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),Z7389,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4540 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),(R Z5504 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2220 u108 108),(R (R Z6807 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),Z7513,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z326 u135 135),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨(R u27 Z1401 27),(R (R Z5785 u36 36) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2430 u103 103),(R Z6947 u88 88),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3200,(R Z7656 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z701 80),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1546,Z6084,Z1546,Z1546⟩,⟨Z2644,(R Z7056 u88 88),Z2644,Z2644⟩,⟨(R Z3315 u120 120),Z7840,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z924,(R Z5174 u120 120),Z924,Z924⟩,⟨(R u37 Z1885 37),Z6584,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2804,Z7171,Z2804,Z2804⟩,(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4618 u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1214,(R Z5615 u36 36),Z1214,Z1214⟩,⟨(R u101 Z2307 101),Z6837,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7567 u21 21) u85 85) u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4807 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1470,(R Z5815 u42 42),Z1470,Z1470⟩,⟨Z2464,(R (R Z6967 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3241,(R Z7685 u88 88),Z3241,Z3241⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4902 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1584 91),Z6262,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2673 u36 36) u180 180),Z7093,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,Z3614⟩,⟨⟨(R u91 Z971 91),(R Z5318 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),Z6668,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z7337 u88 88),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z4126⟩⟩,⟨⟨⟨Z176,(R Z4712 u120 120),Z176,Z176⟩,⟨Z1344,(R Z5716 u36 36),Z1344,Z1344⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6875,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R Z3103 u108 108),(R (R Z7597 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4834 u8 8) u72 72) u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1506,Z5953,Z1506,Z1506⟩,⟨Z2541,Z6989,Z2541,Z2541⟩,⟨Z3268,Z7784,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z815 80),Z5074,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1642 80),(R (R (R Z6402 u21 21) u85 85) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2700,(R Z7114 u88 88),Z2700,Z2700⟩,Z3859⟩,⟨⟨Z1015,(R Z5380 u36 36),Z1015,Z1015⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6727,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2872,Z7371,Z2872,Z2872⟩,Z4292⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4759 u8 8) u42 42) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1383 91),(R (R Z5755 u36 36) u42 42),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2382,Z6897,Z2382,Z2382⟩,⟨Z3172,(R (R Z7621 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z668,(R (R Z4857 u8 8) u72 72),Z668,Z668⟩,⟨Z1528,Z6030,Z1528,Z1528⟩,⟨(R Z2592 u98 98),Z7023,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3284,Z7807,Z3284,Z3284⟩⟩,⟨⟨Z894,(R Z5123 u120 120),Z894,Z894⟩,⟨(R Z1813 u103 103),(R Z6460 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2771,Z7146,Z2771,Z2771⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1108,Z5432,Z1108,Z1108⟩,⟨Z2112,(R (R Z6766 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u121 Z2933 121),Z7396,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z4470,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z1113,Z5452,Z1113,Z1113⟩,⟨(R (R Z2168 u74 74) u98 98),Z6778,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2940 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R (R Z4766 u8 8) u72 72),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u91 Z1389 91),(R (R Z5770 u36 36) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2403 u175 175),(R Z6920 u88 88),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3181,(R (R Z7626 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1534,(R (R Z6051 u21 21) u85 85),Z1534,Z1534⟩,⟨Z2613,Z7028,Z2613,Z2613⟩,⟨Z3296,Z7814,Z3296,Z3296⟩⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z5138 u36 36),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨Z1854,(R Z6474 u88 88),Z1854,Z1854⟩,⟨Z2784,Z7158,Z2784,Z2784⟩,(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5558 u42 42),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2233 44),(R (R Z6814 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2976 121),Z7540,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z406,(R (R (R Z4795 u8 8) u72 72) u120 120),Z406,Z406⟩,⟨(R u91 Z1422 91),(R (R Z5798 u42 42) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2436 44),Z6954,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3206,(R Z7663 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4886 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1551,Z6094,Z1551,Z1551⟩,⟨Z2649,Z7065,Z2649,Z2649⟩,⟨Z3510,Z7846,Z3510,Z3510⟩⟩,⟨⟨Z929,Z5180,Z929,Z929⟩,⟨(R u101 Z1893 101),Z6614,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2810,(R (R (R Z7320 u21 21) u85 85) u88 88),Z2810,Z2810⟩,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4660 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1227 u8 8) u152 152),(R Z5659 u120 120),(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨(R u101 Z2317 101),Z6855,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3066 44),(R (R (R Z7574 u21 21) u85 85) u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4812 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1494 u85 85),(R Z5849 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u80 Z2476 80),(R Z6974 u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3252,Z7718,Z3252,Z3252⟩⟩,⟨⟨Z764,(R (R Z5012 u36 36) u42 42),Z764,Z764⟩,⟨(R u91 Z1592 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2682,(R (R Z7099 u21 21) u85 85),Z2682,Z2682⟩,Z3776⟩,⟨⟨(R u91 Z982 91),(R Z5348 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1962 37),Z6700,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2860,(R Z7342 u88 88),Z2860,Z2860⟩,(R Z4154 u42 42)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4726,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1356 u74 74),(R Z5734 u120 120),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2368,Z6881,Z2368,Z2368⟩,⟨(R u121 Z3132 121),(R (R Z7603 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z643 u141 141),(R (R Z4842 u8 8) u72 72),(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1511,Z5975,Z1511,Z1511⟩,⟨Z2563,Z7005,Z2563,Z2563⟩,⟨Z3273,Z7789,Z3273,Z3273⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5085,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6418 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2732 101),Z7123,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3873⟩,⟨⟨Z1030,(R (R Z5386 u42 42) u120 120),Z1030,Z1030⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z6735 u21 21) u85 85),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨Z2877,Z7376,Z2877,Z2877⟩,(R Z4330 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4514 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z5462,Z1139,Z1139⟩,⟨(R u44 Z2175 44),Z6797,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2944 121),(R Z7501 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4778 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1393 91),(R Z5776 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2412,Z6926,Z2412,Z2412⟩,⟨Z3192,(R (R Z7630 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z681,(R (R (R Z4867 u8 8) u36 36) u72 72),Z681,Z681⟩,⟨Z1539,Z6066,Z1539,Z1539⟩,⟨Z2626,Z7032,Z2626,Z2626⟩,⟨Z3303,Z7833,Z3303,Z3303⟩⟩,⟨⟨Z913,(R (R Z5153 u36 36) u120 120),Z913,Z913⟩,⟨(R Z1867 u98 98),(R Z6490 u88 88),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2797,Z7162,Z2797,Z2797⟩,(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4578 u36 36),Z88,Z88⟩,⟨(R Z1199 u88 88),Z5591,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R Z6821 u88 88),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2980 121),Z7552,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4799 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),(R Z5804 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2441 44),Z6958,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3210,(R Z7675 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z739,(R (R Z4891 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1560 27),(R (R Z6118 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2656,(R Z7083 u88 88),Z2656,Z2656⟩,Z3568⟩,⟨⟨Z933,(R Z5199 u42 42),Z933,Z933⟩,⟨(R u101 Z1902 101),Z6622,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2817,(R (R Z7327 u21 21) u85 85),Z2817,Z2817⟩,(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4676,Z141,Z141⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5691,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z6860,Z2329,Z2329⟩,⟨Z3089,(R (R Z7579 u21 21) u85 85),Z3089,Z3089⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4819 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1499 u85 85),Z5854,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 Z2490 57),(R Z6979 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7771,Z3260,Z3260⟩⟩,⟨⟨Z776,(R Z5026 u42 42),Z776,Z776⟩,⟨Z1603,(R Z6356 u88 88),Z1603,Z1603⟩,⟨Z2689,(R (R Z7104 u21 21) u85 85),Z2689,Z2689⟩,Z3787⟩,⟨⟨Z1002,(R Z5369 u120 120),Z1002,Z1002⟩,⟨(R u37 Z1972 37),(R (R Z6718 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2865,Z7351,Z2865,Z2865⟩,Z4180⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1371 27),(R Z5739 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2375,(R (R Z6888 u21 21) u85 85),Z2375,Z2375⟩,⟨(R u121 Z3142 121),(R (R Z7608 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z650,(R (R Z4847 u8 8) u72 72),Z650,Z650⟩,⟨Z1515,Z5996,Z1515,Z1515⟩,⟨Z2578,Z7010,Z2578,Z2578⟩,⟨Z3277,Z7793,Z3277,Z3277⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R Z5098 u120 120),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R Z6434 u21 21) u85 85),(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R Z2748 u85 85),Z7127,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3879⟩,⟨⟨(R Z1037 u88 88),(R Z5404 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6740,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2884,Z7386,Z2884,Z2884⟩,(R Z4356 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4532,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5470 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2214,Z6804,Z2214,Z2214⟩,⟨(R u57 Z2948 57),(R Z7507 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R (R Z4784 u8 8) u72 72),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u27 Z1398 27),(R Z5780 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2421,Z6930,Z2421,Z2421⟩,⟨Z3197,(R Z7652 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z691,(R (R (R Z4871 u8 8) u42 42) u72 72),Z691,Z691⟩,⟨Z1543,Z6078,Z1543,Z1543⟩,⟨Z2639,Z7036,Z2639,Z2639⟩,⟨(R Z3312 u120 120),Z7837,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z920,(R Z5159 u42 42),Z920,Z920⟩,⟨(R u37 Z1879 37),Z6572,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2801 u120 120),Z7168,(R Z2801 u120 120),(R Z2801 u120 120)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4610 u42 42),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1208,(R Z5604 u120 120),Z1208,Z1208⟩,⟨(R u37 Z2285 37),(R Z6827 u88 88),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7559,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1430 91),(R (R Z5811 u42 42) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,(R (R Z6963 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3236,(R Z7680 u88 88),Z3236,Z3236⟩⟩,⟨⟨(R u80 Z752 80),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1571 27),Z6160,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2665,Z7089,Z2665,Z2665⟩,Z3579⟩,⟨⟨(R u27 Z945 27),Z5315,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1934 101),Z6660,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2831 u183 183),(R (R Z7331 u21 21) u85 85),(R Z2831 u183 183),(R Z2831 u183 183)⟩,Z4080⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4696 u120 120),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1307,(R Z5711 u36 36),Z1307,Z1307⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6871,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3100,(R (R Z7585 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1503,(R Z5869 u120 120),Z1503,Z1503⟩,⟨(R u121 Z2529 121),Z6986,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,Z7775,Z3265,Z3265⟩⟩,⟨⟨(R u80 Z809 80),(R Z5047 u120 120),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1629 u16 16),Z6386,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2696 u120 120),(R Z7110 u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3835⟩,⟨⟨Z1012,(R Z5377 u36 36),Z1012,Z1012⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6723,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2869,Z7366,Z2869,Z2869⟩,Z4256⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4756 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1380 91),Z5750,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2379,Z6893,Z2379,Z2379⟩,⟨(R u121 Z3150 121),(R (R Z7618 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z657,(R (R Z4854 u8 8) u72 72),Z657,Z657⟩,⟨Z1519,Z6016,Z1519,Z1519⟩,⟨(R Z2588 u98 98),Z7014,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3281,Z7804,Z3281,Z3281⟩⟩,⟨⟨(R u65 Z872 65),Z5115,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1801,(R (R Z6446 u21 21) u85 85),Z1801,Z1801⟩,⟨Z2764,Z7142,Z2764,Z2764⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z1095,Z5409,Z1095,Z1095⟩,⟨(R u121 Z2102 121),Z6745,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),Z7390,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4542,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R Z5505 u120 120),Z1148,Z1148⟩,⟨(R Z2221 u108 108),(R (R Z6809 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2955 57),Z7516,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4790 u8 8) u42 42) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1402 27),(R Z5787 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2432 u103 103),Z6948,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3201,(R Z7657 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z706,(R (R Z4876 u8 8) u72 72),Z706,Z706⟩,⟨Z1547,Z6086,Z1547,Z1547⟩,⟨Z2645,Z7057,Z2645,Z2645⟩,⟨(R Z3316 u120 120),Z7841,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z925,Z5175,Z925,Z925⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z6588,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨(R Z2805 u120 120),Z7172,(R Z2805 u120 120),(R Z2805 u120 120)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4636 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1216,Z5636,Z1216,Z1216⟩,⟨(R u101 Z2310 101),Z6850,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7569 u21 21) u85 85) u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4808 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1476,(R Z5816 u42 42),Z1476,Z1476⟩,⟨(R u80 Z2465 80),(R (R Z6968 u21 21) u85 85),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3245,Z7699,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4903 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1585 91),Z6270,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2675,Z7094,Z2675,Z2675⟩,Z3615⟩,⟨⟨(R u91 Z973 91),Z5321,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),Z6672,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7338 u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z4130⟩⟩,⟨⟨⟨Z177,(R Z4716 u120 120),Z177,Z177⟩,⟨Z1348,(R (R Z5721 u42 42) u120 120),Z1348,Z1348⟩,⟨Z2356,Z6876,Z2356,Z2356⟩,⟨Z3105,(R (R Z7599 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z619,(R (R Z4836 u8 8) u72 72),Z619,Z619⟩,⟨Z1507,Z5955,Z1507,Z1507⟩,⟨(R u34 Z2553 34),Z6990,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3269,Z7785,Z3269,Z3269⟩⟩,⟨⟨(R u80 Z816 80),(R Z5078 u36 36),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1644 80),(R (R (R Z6404 u21 21) u85 85) u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u37 Z2703 37),(R Z7115 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3860⟩,⟨⟨Z1018,(R Z5381 u36 36),Z1018,Z1018⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6728,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨Z2873,Z7372,Z2873,Z2873⟩,Z4296⟩⟩,⟨⟨⟨Z247,(R (R Z4761 u8 8) u72 72),Z247,Z247⟩,⟨(R u91 Z1384 91),(R (R Z5756 u36 36) u42 42),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2388,Z6898,Z2388,Z2388⟩,⟨Z3173,(R (R Z7622 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z669,(R (R Z4858 u8 8) u72 72),Z669,Z669⟩,⟨Z1530,Z6038,Z1530,Z1530⟩,⟨(R Z2593 u98 98),Z7024,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R Z3288 u192 192),Z7808,(R Z3288 u192 192),(R Z3288 u192 192)⟩⟩,⟨⟨Z896,Z5125,Z896,Z896⟩,⟨(R Z1814 u103 103),(R Z6469 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2776 u38 38) u182 182),Z7147,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z1109,(R Z5433 u36 36),Z1109,Z1109⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6767 u88 88),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2934 121),(R (R (R Z7489 u21 21) u85 85) u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4454 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31721 ok31721)
