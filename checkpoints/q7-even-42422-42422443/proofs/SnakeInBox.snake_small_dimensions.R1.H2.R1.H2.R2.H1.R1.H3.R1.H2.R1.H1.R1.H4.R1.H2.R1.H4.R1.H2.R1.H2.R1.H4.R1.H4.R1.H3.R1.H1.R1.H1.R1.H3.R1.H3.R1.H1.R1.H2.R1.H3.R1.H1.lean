import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s20560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878304193998700596) (lf 57349) (lf 57349)) (node (lf 8412526040113757855876) (lf 9445615748240659480588) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1071978770998018190) (lf 8389615675)) (node (node (lf 7379454317793767399558) (lf 1026906486611935260) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 134153036562613) (lf 130852890460196) (lf 134153036562613) (lf 134153036562613)) (lf 139103322218715) (lf 141304359002305)) (node (node (lf 828750302635278472) (lf 1117002669220626460) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570745373) (lf 8560289137286418513952) (lf 68723570745373) (lf 68723570745373)) (lf 7181492323) (lf 3375425)) (node (node (lf 8191210140627843104910) (lf 78074452492296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11953940565910645915652) (lf 16913301676) (lf 3473791))) (node (node (node (lf 1089541) (lf 963877535526600768) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 127552879132686) (lf 92919941079177) (lf 92919941079177)) (lf 134155184283858) (lf 141304224768221)) (node (node (lf 918828892453707908) (lf 109963243552820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639541) (lf 122058944790596) (lf 8120639541) (lf 8120639541)) (lf 1826911) (lf 3514795)) (node (node (lf 51129505521691) (lf 6862999537914772619308) (lf 51129505521691) (lf 51129505521691)) (node (lf 7084401006900703232156) (lf 127556503011396) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 128108474179749) (lf 3162443)) (node (node (lf 123705863954577) (lf 107761266884616) (lf 123705863954577) (lf 123705863954577)) (lf 127008023109831) (lf 139654017433774) (lf 136352529252472))) (node (node (node (lf 2617319431) (lf 1008922877850550356) (lf 2617319431) (lf 2617319431)) (node (lf 11678351522) (lf 130851414065166) (lf 11678351522) (lf 11678351522)) (lf 5839167513) (lf 14093889002893577273406)) (node (node (lf 88520417992841) (lf 139651399680126) (lf 88520417992841) (lf 88520417992841)) (node (lf 16711622809) (lf 8560009910810986151962) (lf 16711622809) (lf 16711622809)) (lf 140202699579551) (lf 3293455)) (node (node (lf 121506840682637) (lf 9298167925027583557696) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 9445723865418042146884) (lf 12819325087) (lf 12819325087)) (lf 1071984270166999206) (lf 3318163)) (node (node (lf 8265006124671624741008) (lf 84671790792716) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 745551) (lf 8121131109) (lf 878304192388087836))) (node (node (node (lf 1188972293469052934) (lf 1135043458626453624) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 103364428267546) (lf 1433647) (lf 1433647)) (lf 14832853147) (lf 70927023841377)) (node (node (lf 10268893319) (lf 7896161310237346398232) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 9445732849527552720922) (lf 35738222026781) (lf 35738222026781)) (lf 8657838173) (lf 3457321)) (node (node (lf 88521357615255) (lf 8265105231896812109908) (lf 88521357615255) (lf 88521357615255)) (lf 141300197695649) (lf 136904835915977) (lf 3408249)) (node (node (lf 125905424130211) (lf 8560009903114404757516) (lf 125905424130211) (lf 125905424130211)) (lf 1679501) (lf 16443547861) (lf 878307491728326696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026927929504596020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 9445723834631716569100) (lf 6912598055) (lf 6912598055)) (lf 14295916691) (lf 17114816731)) (node (node (lf 221195) (lf 1008893187614048286) (lf 221195) (lf 221195)) (node (lf 1396149973103722518) (lf 1802332) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 123709890928845) (lf 141304224751841)) (node (node (lf 85232590831888008332066826) (lf 8264898036627138740254) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021045) (lf 108862657576996) (lf 139100906021045) (lf 139100906021045)) (lf 1035953273856082082) (lf 3547567)) (node (node (lf 18144022470681) (lf 7231763262812585050120) (lf 18144022470681) (lf 18144022470681)) (lf 125908377182341) (lf 1957999) (lf 107213659177000))) (node (node (node (lf 2483134469) (lf 1116999922857476160) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160357) (lf 8559982882616152113166) (lf 128105521160357) (lf 128105521160357)) (lf 1761367) (lf 17249050869)) (node (node (lf 9961593105864873598986) (lf 954865385248292922) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 120959567364166) (lf 3825541145) (lf 3825541145)) (lf 105784551419033653416149022) (lf 3211529)) (node (node (lf 33537319477261) (lf 9298023798844391161900) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298023808193998979228) (lf 127556637229126) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9003056068993060733092) (lf 3211601)) (node (node (lf 123705863938201) (lf 127552476479496) (lf 123705863938201) (lf 123705863938201)) (lf 8486430125394151096454) (lf 1056873) (lf 878294296514854936))) (node (node (node (lf 4764852231) (lf 1117010368419266646) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 8117450176030667472910) (lf 1417261) (lf 1417261)) (lf 8120967253) (lf 141304358887647)) (node (node (lf 87970662170760) (lf 1117015862554853472) (lf 87970662170760) (lf 87970662170760)) (node (lf 12819341499) (lf 8191093043734633545754) (lf 12819341499) (lf 12819341499)) (lf 9371954918371161129118) (lf 3162395)) (node (node (lf 990879889489084556) (lf 9372081002112122585152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325151) (lf 9445732885811436437596) (lf 17114325151) (lf 17114325151)) (lf 7047274597) (lf 3457381)) (node (node (lf 15235063971) (lf 103363488743436) (lf 15235063971) (lf 15235063971)) (lf 1695949) (lf 8389566549) (lf 963877533110681628))) (node (node (node (lf 92919001325703) (lf 864774701003046936) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583343) (lf 140747824168986) (lf 16040583343) (lf 16040583343)) (lf 14698569883) (lf 8658083937)) (node (node (lf 10671546503) (lf 9150548914451132366872) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860085) (lf 8191093047033168429088) (lf 68723570860085) (lf 68723570860085)) (lf 794657) (lf 3391797)) (node (node (lf 88521357582479) (lf 9150593984532266614870) (lf 88521357582479) (lf 88521357582479)) (lf 1153027620231151776) (lf 136904835899561) (lf 3539321)) (node (node (lf 95119098552453) (lf 8191093036038052151308) (lf 95119098552453) (lf 95119098552453)) (lf 647183) (lf 2039929) (lf 1116999921246863400)))) (node (node (node (node (lf 1597573) (lf 878307492936286266) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 84671925010446) (lf 15503581351) (lf 15503581351)) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 1206988891270258698) (lf 1026913083681701928) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564839) (lf 2097280) (lf 1564839) (lf 1564839)) (lf 139103322218653) (lf 1157564759124410592)) (node (node (lf 837756402579759250) (lf 8264925063722461151272) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557138589) (lf 7231970443788607258660) (lf 106115557138589) (lf 106115557138589)) (lf 15638241507) (lf 3260741)) (node (node (lf 10625756950164884652056) (lf 107761266884616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8412670172895966150788) (lf 8523735143) (lf 107214867136570))) (node (node (node (lf 11074084997) (lf 117661167542358) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 7231862345302922264590) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 122609976533143) (lf 17249050813)) (node (node (lf 113811198713999) (lf 1116998270368809024) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622761) (lf 122060555403356) (lf 12416622761) (lf 12416622761)) (lf 123710025162911) (lf 3195149)) (node (node (lf 10478164998020239958042) (lf 7084387492795500675124) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341791) (lf 130856648556636) (lf 4228341791) (lf 4228341791)) (lf 13208364209916567371814) (lf 3277145)) (node (node (lf 106113677861009) (lf 9445732839631948070920) (lf 106113677861009) (lf 106113677861009)) (lf 110514274869385) (lf 2007267) (lf 963877532842246168))) (node (node (node (lf 13355786375) (lf 1135030264486920288) (lf 13355786375) (lf 13355786375)) (node (lf 1417381) (lf 8560280120191559106574) (lf 1417381) (lf 1417381)) (lf 1549291054145634328) (lf 140204578824383)) (node (node (lf 14161207443) (lf 1144050654458658936) (lf 14161207443) (lf 14161207443)) (node (lf 16845873339) (lf 122056126218266) (lf 16845873339) (lf 16845873339)) (lf 6510338141) (lf 3490079)) (node (node (lf 1302559) (lf 1008923977697722454) (lf 1302559) (lf 1302559)) (lf 11806492703664705601592) (lf 8121032805) (lf 3539303)) (node (node (lf 55528088969251) (lf 122055186694156) (lf 55528088969251) (lf 55528088969251)) (lf 1794255) (lf 7852433461) (lf 878300893987373086))) (node (node (node (lf 92919001391241) (lf 774704907478728732) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176664227982) (lf 127554087092256) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 68725987057749) (lf 8658067553)) (node (node (lf 1253401) (lf 9150341751067296202780) (lf 1253401) (lf 1253401)) (node (lf 35738221977629) (lf 122056528871456) (lf 35738221977629) (lf 35738221977629)) (lf 141302345490593) (lf 3359031)) (node (node (lf 122608365609119) (lf 76974940848136) (lf 122608365609119) (lf 122608365609119)) (lf 581699) (lf 1117020816129425576) (lf 3391869)) (node (node (lf 125905424130181) (lf 120955675049996) (lf 125905424130181) (lf 125905424130181)) (lf 7449862223) (lf 141303956185273) (lf 109964250415148)))) (node (node (node (node (lf 1335443) (lf 1135014320964337722) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 103363622961166) (lf 57727112224777) (lf 57727112224777)) (lf 121510330785989) (lf 114852675792889672658288700)) (node (node (lf 774704907479523460) (lf 864785696119324716) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1515577) (lf 127555966140476) (lf 1515577) (lf 1515577)) (lf 9298167940976811344028) (lf 1157564758855778496)) (node (node (lf 981886983952621714) (lf 1008916278968844328) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139101174472861) (lf 107764756545596) (lf 139101174472861) (lf 139101174472861)) (lf 16443580645) (lf 3211591)) (node (node (lf 123705863954589) (lf 84671522357256) (lf 123705863954589) (lf 123705863954589)) (lf 12027736546106338197510) (lf 140203773452463) (lf 117660831580246))) (node (node (node (lf 13221798021) (lf 136352865214584) (lf 13221798021) (lf 13221798021)) (node (lf 11745468579) (lf 108861181181966) (lf 11745468579) (lf 11745468579)) (lf 122060220711062) (lf 16980353213)) (node (node (lf 927837191354318991) (lf 123158725263456) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12953526425) (lf 127558247841886) (lf 12953526425) (lf 12953526425)) (lf 140202699612375) (lf 3326221)) (node (node (lf 103914386186381) (lf 9150539925943575281722) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 8560172059089269456956) (lf 12953575599) (lf 12953575599)) (lf 128108608413863) (lf 3162463)) (node (node (lf 7084274890716363292816) (lf 78074720927756) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 110514207752328) (lf 1859795) (lf 878288799225069596))) (node (node (node (lf 13356032135) (lf 1144039662764933220) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 9445777878926756741134) (lf 103915460010125) (lf 103915460010125)) (lf 6376087579) (lf 1153061709118423230)) (node (node (lf 5838675991) (lf 900818891721572376) (lf 5838675991) (lf 5838675991)) (node (lf 1126004373065261210) (lf 8191237158922709663770) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6510338081) (lf 3309861)) (node (node (lf 52228882915343) (lf 1144037464077221984) (lf 52228882915343) (lf 52228882915343)) (lf 141300197744801) (lf 13282196222757368004648) (lf 3457393)) (node (node (lf 55528894341157) (lf 8559982881516640485388) (lf 55528894341157) (lf 55528894341157)) (lf 1679557) (lf 16712114357) (lf 1144021518340046878))) (node (node (node (lf 6198790635083801870468) (lf 109961632940060) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103916265447589) (lf 108862657576996) (lf 103916265447589) (lf 103916265447589)) (lf 12839492374438441861204) (lf 8658034753)) (node (node (lf 101715631349897) (lf 6862999529118679597084) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 8191237162221244547104) (lf 68723839311901) (lf 68723839311901)) (lf 1153045214564941984) (lf 3359035)) (node (node (lf 122608365592719) (lf 8117197971152999383048) (lf 122608365592719) (lf 122608365592719)) (lf 1859779) (lf 16980418733) (lf 3359103)) (node (node (lf 8412526040113757855906) (lf 8117414146134136815628) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13893165199) (lf 136905574121656) (lf 109964250431534))))) (node (node (node (node (node (lf 155655) (lf 878307492533633076) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 8560181039900245147660) (lf 1368103) (lf 1368103)) (lf 22549364814) (lf 17114833147)) (node (node (lf 7379454317793767399556) (lf 1035913685866692636) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 134152768102564) (lf 1540156) (lf 134152768102564) (lf 134152768102564)) (lf 139103053766869) (lf 141304358969569)) (node (node (lf 101165808427144) (lf 9150593952646429409308) (lf 101165808427144) (lf 101165808427144)) (node (lf 106115557187765) (lf 8781650066171335786528) (lf 106115557187765) (lf 106115557187765)) (lf 15504023779) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 6051171642093026263048) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 117111747322053) (lf 15302492332) (lf 107212585435160))) (node (node (node (lf 872488965) (lf 1008913531800387648) (lf 872488965) (lf 872488965)) (node (lf 128104447402149) (lf 130851414065166) (lf 128104447402149) (lf 128104447402149)) (lf 134154714497220) (lf 141304224768189)) (node (node (lf 1171471) (lf 1008905282241953844) (lf 1171471) (lf 1171471)) (node (lf 4362543145) (lf 127556503011396) (lf 4362543145) (lf 4362543145)) (lf 69825498701911) (lf 3547567)) (node (node (lf 33537051025421) (lf 7084360466799689891884) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298023808194401697964) (lf 130855037943876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16443547845) (lf 3195211)) (node (node (lf 123708011454623) (lf 108860778528776) (lf 123708011454623) (lf 123708011454623)) (lf 127008023044231) (lf 1144045712428351662) (lf 138551552508028))) (node (node (node (lf 4764803079) (lf 1117009268907638868) (lf 4764803079) (lf 4764803079)) (node (lf 12483674284) (lf 7231970431693979353102) (lf 12483674284) (lf 12483674284)) (lf 8120967255) (lf 141304358985967)) (node (node (lf 88520417976457) (lf 1008922874427998292) (lf 88520417976457) (lf 88520417976457)) (node (lf 9150449853405299277976) (lf 90170288537626) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 9371954918371161194702) (lf 3326223)) (node (node (lf 121508719763613) (lf 9371954901322555981888) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114325179) (lf 8560289157077627813956) (lf 17114325179) (lf 17114325179)) (lf 1044962122311188646) (lf 3342687)) (node (node (lf 8265006124671490523280) (lf 87970325725196) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 876623) (lf 8121131093) (lf 878307490923020316))) (node (node (node (lf 1188972293469052932) (lf 1144050657881211000) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1360147564766552102) (lf 107762474844186) (lf 1360147564766552102) (lf 1360147564766552102)) (lf 14967070931) (lf 70927023841345)) (node (node (lf 14429659287) (lf 8265096191712208519192) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 9445777885523826507802) (lf 68723839311931) (lf 68723839311931)) (lf 6510321697) (lf 3440943)) (node (node (lf 88521357615247) (lf 9150548947436481200212) (lf 88521357615247) (lf 88521357615247)) (lf 869299194305118368) (lf 136904835915945) (lf 3424633)) (node (node (lf 125905692565667) (lf 90169349013516) (lf 125905692565667) (lf 125905692565667)) (lf 647239) (lf 16443547829) (lf 109964250382376)))) (node (node (node (node (lf 1106053) (lf 1116999922052169780) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 8560289126291302236172) (lf 11745435815) (lf 11745435815)) (lf 14698602707) (lf 17114816699)) (node (node (lf 1155085) (lf 1116979578671136798) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 1818718) (lf 1564857) (lf 1564857)) (lf 139103322218709) (lf 141304224751809)) (node (node (lf 102815008792731) (lf 8265006123018195828766) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916399599773) (lf 120957285662756) (lf 103916399599773) (lf 103916399599773)) (lf 1876069) (lf 3178821)) (node (node (lf 35736342749213) (lf 84671522357256) (lf 35736342749213) (lf 35736342749213)) (lf 8412670172896167502018) (lf 7449960551) (lf 107213927612460))) (node (node (node (lf 4630618117) (lf 1135014321366990912) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 87970459942926) (lf 128104447385737) (lf 128104447385737)) (lf 6376054855) (lf 141304224719069)) (node (node (lf 96216999387271) (lf 1008908580776837178) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120639529) (lf 122059079008326) (lf 8120639529) (lf 8120639529)) (lf 105785658228184424664121374) (lf 3227913)) (node (node (lf 51129505521677) (lf 954873083708735532) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362592315) (lf 130855172161606) (lf 4362592315) (lf 4362592315)) (lf 1892455) (lf 3244369)) (node (node (lf 106113677893777) (lf 130851011411976) (lf 106113677893777) (lf 106113677893777)) (lf 8486466154191170060422) (lf 202318730346600) (lf 878307490654584856))) (node (node (node (lf 9597689991) (lf 1135024766928781398) (lf 9597689991) (lf 9597689991)) (node (lf 33538124849165) (lf 8191237152325639897102) (lf 33538124849165) (lf 33538124849165)) (lf 6510256153) (lf 141304358887615)) (node (node (lf 87970662154376) (lf 1135030261064368224) (lf 87970662154376) (lf 87970662154376)) (node (lf 105016045559963) (lf 107762474844186) (lf 105016045559963) (lf 105016045559963)) (lf 9371954918370892693662) (lf 3195163)) (node (node (lf 990895282853224602) (lf 1008922878186094676) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1581121) (lf 9445777921807710224476) (lf 1581121) (lf 1581121)) (lf 57731273498665) (lf 3359079)) (node (node (lf 1368227) (lf 107761535320076) (lf 1368227) (lf 1368227)) (lf 1679555) (lf 8389566517) (lf 1008913529384468508))) (node (node (node (lf 110511187370119) (lf 109961364504600) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452239) (lf 1310752) (lf 16040452239) (lf 16040452239)) (lf 16846119067) (lf 8658083905)) (node (node (lf 14429708439) (lf 9150593950447406153752) (lf 14429708439) (lf 14429708439)) (node (lf 33539064438813) (lf 107762877497376) (lf 33539064438813) (lf 33539064438813)) (lf 8657838113) (lf 3424565)) (node (node (lf 122606352326807) (lf 9298276029010826690656) (lf 122606352326807) (lf 122606352326807)) (lf 1153027620231119008) (lf 128108474212521) (lf 3187075)) (node (node (lf 125905692598437) (lf 9445471633052583362572) (lf 125905692598437) (lf 125905692598437)) (lf 6375989319) (lf 8658034793) (lf 1135014319756378152)))) (node (node (node (node (lf 1204359) (lf 109964250529850) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 87970459942926) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 70926889361469)) (node (node (lf 9887652997285959254020) (lf 1116985076229275688) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564823) (lf 107764756545596) (lf 1564823) (lf 1564823)) (lf 139103053717661) (lf 1157564759124410560)) (node (node (lf 981871590655615122) (lf 7822257249148155150376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472885) (lf 8117414159328276348964) (lf 139101174472885) (lf 139101174472885)) (lf 128108474425541) (lf 3293509)) (node (node (lf 10625756967207516225564) (lf 120955406614536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1630279) (lf 7449927727) (lf 107215269789760))) (node (node (node (lf 13221568645) (lf 123158725681248) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 8191093037137563779086) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 122060220809414) (lf 141304224522429)) (node (node (lf 783713206245908614) (lf 1144019868133081152) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416622745) (lf 127558113624156) (lf 12416622745) (lf 12416622745)) (lf 140202833862863) (lf 3244301)) (node (node (lf 88521223397517) (lf 9298023803242437673012) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228243487) (lf 127558247841886) (lf 4228243487) (lf 4228243487)) (lf 131407277777123) (lf 3195229)) (node (node (lf 123705863905425) (lf 78074720927756) (lf 123705863905425) (lf 123705863905425)) (lf 128106595147913) (lf 2007251) (lf 1008913529116033048))) (node (node (node (lf 11208351879) (lf 1144037463741677664) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 8560289127390813863950) (lf 12684992653) (lf 12684992653)) (lf 1794139) (lf 140203773386943)) (node (node (lf 14161240211) (lf 900805697581842456) (lf 14161240211) (lf 14161240211)) (node (lf 12819325083) (lf 127553684439066) (lf 12819325083) (lf 12819325083)) (lf 794719) (lf 3277089)) (node (node (lf 18144022454287) (lf 1117010368754810966) (lf 18144022454287) (lf 18144022454287)) (lf 96718788228421268288241696) (lf 7047258153) (lf 3342697)) (node (node (lf 29140078370853) (lf 127552744914956) (lf 29140078370853) (lf 29140078370853)) (lf 1794243) (lf 16980582645) (lf 878307491057238046))) (node (node (node (lf 110511187435657) (lf 810733704497758236) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 1343524) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 53332555767837) (lf 8658067521)) (node (node (lf 2214797321) (lf 6641602571436743295004) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311925) (lf 127554087092256) (lf 68723839311925) (lf 68723839311925)) (lf 141302345474209) (lf 3408183)) (node (node (lf 122606218076311) (lf 5682227753418909384712) (lf 122606218076311) (lf 122606218076311)) (lf 1614019) (lf 1049465172316979368) (lf 3416479)) (node (node (lf 125906229502117) (lf 122055186694156) (lf 125906229502117) (lf 125906229502117)) (lf 6375989263) (lf 140754200461544) (lf 1026927928967725100)))) (node (node (node (node (lf 1597587) (lf 1144021520219095098) (lf 1597587) (lf 1597587)) (node (lf 10920940896786378440740) (lf 107761669537806) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 134705007206597) (lf 14020102025499227422780)) (node (node (lf 918820095555379332) (lf 109962706681900) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4362543157) (lf 140750105870396) (lf 4362543157) (lf 4362543157)) (lf 9298167940976811278492) (lf 1157563659344150720)) (node (node (lf 1286173) (lf 1026930677478359080) (lf 1286173) (lf 1286173)) (node (lf 139100905971885) (lf 108864805060676) (lf 139100905971885) (lf 139100905971885)) (lf 15638241477) (lf 3227975)) (node (node (lf 106113677910169) (lf 6936669400828223897608) (lf 106113677910169) (lf 106113677910169)) (lf 127008023060679) (lf 140203773255855) (lf 123158389719136))) (node (node (node (lf 882795696314450053) (lf 138551888470140) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12550791341) (lf 120955809267726) (lf 12550791341) (lf 12550791341)) (lf 999917328870719638) (lf 9445872513900345000124)) (node (node (lf 927837191354310790) (lf 125357748519012) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711688377) (lf 140752387571806) (lf 16711688377) (lf 16711688377)) (lf 122610245099679) (lf 3162383)) (node (node (lf 121506572230797) (lf 954873085050912832) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 8560280145480326545468) (lf 12953575583) (lf 12953575583)) (lf 131407143526599) (lf 3211615)) (node (node (lf 8264866511433774596240) (lf 7231763265011608305676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1044945627757707400) (lf 137455329886418) (lf 878294296783290396))) (node (node (node (lf 1122313) (lf 1117019164512288870) (lf 1122313) (lf 1122313)) (node (lf 12684992677) (lf 87971265249306) (lf 12684992677) (lf 12684992677)) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 5838725143) (lf 963880281621315608) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 9445615755937240875034) (lf 1548349) (lf 1548349)) (lf 70925010329633) (lf 3375401)) (node (node (lf 52228882882575) (lf 1035953272043389028) (lf 52228882882575) (lf 52228882882575)) (lf 106115557171361) (lf 136904835916005) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 6051252709085342334988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13758931085) (lf 16980549861) (lf 878296496611885096))) (node (node (node (lf 7379382255801213173892) (lf 954848892573876252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702859460773) (lf 120957285662756) (lf 134702859460773) (lf 134702859460773)) (lf 12839366271999406669852) (lf 8657838145)) (node (node (lf 87971199107208) (lf 7084360458003596869660) (lf 87971199107208) (lf 87971199107208)) (node (lf 33538661785629) (lf 8191345248612301635616) (lf 33538661785629) (lf 33538661785629)) (lf 140752589668512) (lf 3506491)) (node (node (lf 7010483411371519295630) (lf 8190984947447971807240) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1613893) (lf 15369609389) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 8560136003903971360780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16040845519) (lf 140754200363192) (lf 954870335063883822))))) (node (node (node (node (node (lf 286727) (lf 109964250480692) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 8191345237617185357836) (lf 3154452519) (lf 3154452519)) (lf 14430150867) (lf 16980599003)) (node (node (lf 106507) (lf 1116978479159509020) (lf 106507) (lf 106507)) (node (lf 134153036538020) (lf 1605700) (lf 134153036538020) (lf 134153036538020)) (lf 121510733455517) (lf 141304358969537)) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 9445732852826087604256) (lf 106115557187757) (lf 106115557187757)) (lf 15369789603) (lf 3440961)) (node (node (lf 8191210140077751713934) (lf 78074452492296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125908377215173) (lf 16913105068) (lf 107212853870620))) (node (node (node (lf 2483101701) (lf 1026927930309902400) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 84671925010446) (lf 128104447402121) (lf 128104447402121)) (lf 1098999269653364932) (lf 16980599005)) (node (node (lf 9961593097067773902854) (lf 1135006071808557108) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543129) (lf 130855037943876) (lf 4362543129) (lf 4362543129)) (lf 53332690001951) (lf 3383707)) (node (node (lf 51129237069837) (lf 9297969755648862617644) (lf 51129237069837) (lf 51129237069837)) (node (lf 9298023808194401697948) (lf 120959567364166) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16443547813) (lf 3244363)) (node (node (lf 88521223381137) (lf 120955406614536) (lf 88521223381137) (lf 88521223381137)) (lf 8486466157489772093634) (lf 909417) (lf 139651064135806))) (node (node (node (lf 1543626759) (lf 1135023667417153620) (lf 1543626759) (lf 1543626759)) (node (lf 12483657890) (lf 8560136005003482988558) (lf 12483657890) (lf 12483657890)) (lf 6510272537) (lf 141304358985951)) (node (node (lf 79724123619464) (lf 1135023663994601556) (lf 79724123619464) (lf 79724123619464)) (node (lf 1414197357364871227) (lf 6936714446720102334490) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 8265145767599913156766) (lf 3391763)) (node (node (lf 121508719730829) (lf 9298276011418640646208) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 8781650087062056714310) (lf 12819226783) (lf 12819226783)) (lf 1071983720075411622) (lf 3514795)) (node (node (lf 11208532131) (lf 90169349013516) (lf 11208532131) (lf 11208532131)) (lf 876635) (lf 8121131061) (lf 109964250284060))) (node (node (node (lf 92918464454791) (lf 1144052856904466556) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567594819598) (lf 120956614574106) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16846151899) (lf 8658083961)) (node (node (lf 10671546515) (lf 9150539907251877609496) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504365) (lf 90170691190816) (lf 33539064504365) (lf 33539064504365)) (lf 70925010313249) (lf 3506479)) (node (node (lf 105014166282395) (lf 9150593983432754987092) (lf 105014166282395) (lf 105014166282395)) (lf 1153027620231151800) (lf 128108608430249) (lf 3449251)) (node (node (lf 125906229436579) (lf 6936714439023520940044) (lf 125906229436579) (lf 125906229436579)) (lf 778319) (lf 16443416757) (lf 963877533915988008)))) (node (node (node (node (lf 1204357) (lf 1135014320561684532) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 9445732841830971326476) (lf 15503532199) (lf 15503532199)) (lf 14430134419) (lf 16846119099)) (node (node (lf 1206980094170578948) (lf 109962438246440) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515687) (lf 1900648) (lf 1515687) (lf 1515687)) (lf 123709890928797) (lf 141304224555201)) (node (node (lf 102814874558611) (lf 9150539910550412492830) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100906021037) (lf 122056797306916) (lf 139100906021037) (lf 139100906021037)) (lf 57731139018789) (lf 3195205)) (node (node (lf 35736342749209) (lf 90169080578056) (lf 35736342749209) (lf 35736342749209)) (lf 7822338331541218279556) (lf 8523735147) (lf 107214061830190))) (node (node (node (lf 4630814725) (lf 1144021520621748288) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 7231844330904412749838) (lf 128105521160329) (lf 128105521160329)) (lf 122609976631495) (lf 141304224719037)) (node (node (lf 96217938927759) (lf 1116994971833925690) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639513) (lf 127556637229126) (lf 8120639513) (lf 8120639513)) (lf 140202833862875) (lf 3326217)) (node (node (lf 51131384602653) (lf 1008916279237279788) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362592303) (lf 122060555403356) (lf 4362592303) (lf 4362592303)) (lf 61029942616135) (lf 3260753)) (node (node (lf 123705863938193) (lf 8117414143935113560072) (lf 123705863938193) (lf 123705863938193)) (lf 8486466157489704943750) (lf 1007733) (lf 109964250251288))) (node (node (node (lf 10134560903) (lf 1144031966183538774) (lf 10134560903) (lf 10134560903)) (node (lf 12684992677) (lf 8560172033800502018062) (lf 12684992677) (lf 12684992677)) (lf 8120868889) (lf 141304358756543)) (node (node (lf 1234031379621265427) (lf 1117018061578109028) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 138001528627387) (lf 108861986488346) (lf 138001528627387) (lf 138001528627387)) (lf 9371950412022486253726) (lf 3490077)) (node (node (lf 990895282651873420) (lf 1117009269243183188) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738356260897) (lf 9445777922907221852254) (lf 35738356260897) (lf 35738356260897)) (lf 8121032807) (lf 3408231)) (node (node (lf 1859747) (lf 108861046964236) (lf 1859747) (lf 1859747)) (lf 1794253) (lf 7852564565) (lf 1026927927893983260))) (node (node (node (lf 92918464454789) (lf 1008889889079164952) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384938639) (lf 103364830920736) (lf 131403384938639) (lf 131403384938639)) (lf 9224371956933029675162) (lf 8658067577)) (node (node (lf 14429642887) (lf 8264898035527627112476) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 108862389141536) (lf 68723570860061) (lf 68723570860061)) (lf 141302345490653) (lf 3473717)) (node (node (lf 105014166282383) (lf 9372063005305799114848) (lf 105014166282383) (lf 105014166282383)) (lf 1153027620096901280) (lf 136904835670185) (lf 3219847)) (node (node (lf 99517145063557) (lf 107761535320076) (lf 99517145063557) (lf 99517145063557)) (lf 7449731143) (lf 13872528070710125199416) (lf 1144021519011135528)))) (node (node (node (node (lf 1335431) (lf 1035935129162006586) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 90169483231246) (lf 22542605918217) (lf 22542605918217)) (lf 51132995625029) (lf 14020102025499227619420)) (node (node (lf 95117487743109) (lf 1134999474738790440) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368215) (lf 120958896275516) (lf 1368215) (lf 1368215)) (lf 9298167940976811344076) (lf 9482770506747171569856)) (node (node (lf 981886983952629915) (lf 8265006128515753967656) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115557073053) (lf 8191345250811324891172) (lf 106115557073053) (lf 106115557073053)) (lf 15369789637) (lf 3342661)) (node (node (lf 88521357631633) (lf 127552476479496) (lf 88521357631633) (lf 88521357631633)) (lf 12027736550504854511682) (lf 8523735087) (lf 13423370384))) (node (node (node (lf 11074117765) (lf 125357748936804) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468488) (lf 9445471634152094990350) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 122060220809366) (lf 16980549853)) (node (node (lf 927828394321764486) (lf 116561655496788) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16711622837) (lf 130856648556636) (lf 16711622837) (lf 16711622837)) (lf 123710025097375) (lf 3260685)) (node (node (lf 103914654638235) (lf 954873084245606452) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341871) (lf 130856782774366) (lf 8523341871) (lf 8523341871)) (lf 128108608643271) (lf 3277149)) (node (node (lf 123708011454617) (lf 5903597691702104670220) (lf 123708011454617) (lf 123708011454617)) (lf 128106595131529) (lf 2056419) (lf 1116999920173121560))) (node (node (node (lf 13355835527) (lf 1117018065000661092) (lf 13355835527) (lf 13355835527)) (node (lf 1548461) (lf 8781650056275731136526) (lf 1548461) (lf 1548461)) (lf 6376104027) (lf 1153061709118554334)) (node (node (lf 115459056910483) (lf 900812294651707416) (lf 115459056910483) (lf 115459056910483)) (node (lf 138001528610971) (lf 130852219371546) (lf 138001528610971) (lf 138001528610971)) (lf 6510338081) (lf 3326241)) (node (node (lf 52229017165851) (lf 1117015866312949856) (lf 52229017165851) (lf 52229017165851)) (lf 11806492703664705568800) (lf 66527500738601) (lf 3285391)) (node (node (lf 55528357437477) (lf 140746884644876) (lf 55528357437477) (lf 55528357437477)) (lf 119860593524930) (lf 16712114405) (lf 954870333990141982))) (node (node (node (lf 110512261177481) (lf 837755302262030364) (lf 110512261177481) (lf 110512261177481)) (node (lf 1387172460931514421) (lf 103365099356196) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 68725987057693) (lf 70926889394241)) (node (node (lf 10330428900450345598984) (lf 6862963500321660567580) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221912093) (lf 130852622024736) (lf 35738221912093) (lf 35738221912093)) (lf 140752589668572) (lf 3424567)) (node (node (lf 122606218076303) (lf 76974940848136) (lf 122606218076303) (lf 122606218076303)) (lf 1630403) (lf 1117020815994978472) (lf 3441021)) (node (node (lf 125906229436549) (lf 127552744914956) (lf 125906229436549) (lf 125906229436549)) (lf 14966972615) (lf 1153058410180968632) (lf 1116999921515298860)))) (node (node (node (node (lf 1597603) (lf 109964250579008) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 120955809267726) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1098999269653364932) (lf 14020102025498824769596)) (node (node (lf 918828891648401540) (lf 1008900884195442732) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3825639465) (lf 108864805060676) (lf 3825639465) (lf 3825639465)) (lf 9298154428528259072156) (lf 3195139)) (node (node (lf 18143888236557) (lf 1035937876733116456) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100905971869) (lf 120959433146436) (lf 139100905971869) (lf 139100905971869)) (lf 15638241445) (lf 3260743)) (node (node (lf 123705863954585) (lf 9445426594857286320136) (lf 123705863954585) (lf 123705863954585)) (lf 118210990497927) (lf 139654017630414) (lf 125357412974692))) (node (node (node (lf 1006706695) (lf 139651400097918) (lf 1006706695) (lf 1006706695)) (node (lf 12550774947) (lf 122055320911886) (lf 12550774947) (lf 12550774947)) (lf 6510272597) (lf 2089087)) (node (node (lf 79724190736521) (lf 136352864796792) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 130857453863016) (lf 12416524441) (lf 12416524441)) (lf 140202699612319) (lf 3211535)) (node (node (lf 121508719730843) (lf 1008916280579457088) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 8191345268403510935620) (lf 17114341567) (lf 17114341567)) (lf 131407143297191) (lf 3244383)) (node (node (lf 8265006124671624773784) (lf 8190993956846249820172) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 127556839325832) (lf 2007157) (lf 878297595318222876))) (node (node (node (lf 1188963496369373188) (lf 1135033563021803622) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611185293) (lf 90170288537626) (lf 11611185293) (lf 11611185293)) (lf 14832853203) (lf 2105473)) (node (node (lf 10268893331) (lf 1008916277895102488) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026805) (lf 8560280126788628873242) (lf 35738222026805) (lf 35738222026805)) (lf 794717) (lf 3408169)) (node (node (lf 52231030431759) (lf 1117018065336205412) (lf 52231030431759) (lf 52231030431759)) (lf 141300197728441) (lf 128108608659657) (lf 3252619)) (node (node (lf 95119098552483) (lf 87970325725196) (lf 95119098552483) (lf 95119098552483)) (lf 1810637) (lf 16980549845) (lf 878300894658461736))) (node (node (node (lf 7379454313395251101828) (lf 963856091828633628) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103366442524836) (lf 122056797306916) (lf 103366442524836) (lf 103366442524836)) (lf 12839492374438441861148) (lf 141304359002361)) (node (node (lf 101165808427158) (lf 900818891990007836) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723570810925) (lf 8560280130087163756576) (lf 68723570810925) (lf 68723570810925)) (lf 140752589652128) (lf 3522875)) (node (node (lf 8191075032088930599054) (lf 8559919828922833928200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1459212463387459588) (lf 16980222125) (lf 3408255)) (node (node (lf 8412526037914533249156) (lf 8191237151226128269324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14966972559) (lf 2056315) (lf 1116999921649516590))))) (node (node (node (node (node (lf 548883) (lf 954870335466537012) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 8560280119092047478796) (lf 6912548903) (lf 6912548903)) (lf 14698586323) (lf 16980598971)) (node (node (lf 122891) (lf 1134992877669023772) (lf 122891) (lf 122891)) (node (lf 516135) (lf 1622086) (lf 516135) (lf 516135)) (lf 139103053766813) (lf 141304358772929)) (node (node (lf 32437673631771) (lf 7822176178857304195102) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472891) (lf 107763145932836) (lf 139101174472891) (lf 139101174472891)) (lf 15504007331) (lf 3522881)) (node (node (lf 1318945) (lf 6936615357632695353352) (lf 1318945) (lf 1318945)) (lf 125908377247941) (lf 138553767592108) (lf 107212988088350))) (node (node (node (lf 4630585349) (lf 1035935129564659776) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 7231817309306648477710) (lf 101716168319113) (lf 101716168319113)) (lf 134155184283844) (lf 16980598973)) (node (node (lf 9961593105863866925062) (lf 109963646206010) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8120705081) (lf 140750642741316) (lf 8120705081) (lf 8120705081)) (lf 105785658228184424664186958) (lf 3178761)) (node (node (lf 51131384569883) (lf 7084387488397454164012) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298023808194401632412) (lf 122059079008326) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15369543845) (lf 3178833)) (node (node (lf 106113677893785) (lf 122054918258696) (lf 106113677893785) (lf 106113677893785)) (lf 7896134315035445444742) (lf 1056879) (lf 878287699444989976))) (node (node (node (lf 2617368583) (lf 1008923977362178134) (lf 2617368583) (lf 2617368583)) (node (lf 12483674274) (lf 7305793436785970806798) (lf 12483674274) (lf 12483674274)) (lf 8120885273) (lf 141304358985919)) (node (node (lf 87970662170764) (lf 1008923973939626070) (lf 87970662170764) (lf 87970662170764)) (node (lf 11585104751533025091610) (lf 8117306067439661121562) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9371954918371161194654) (lf 3490073)) (node (node (lf 846764701413228684) (lf 9372062987713613070400) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325167) (lf 8560289170271767347292) (lf 17114325167) (lf 17114325167)) (lf 1908841) (lf 3391845)) (node (node (lf 1351843) (lf 1146892) (lf 1351843) (lf 1351843)) (lf 12175328519692063621130) (lf 8389566565) (lf 954870333855924252))) (node (node (node (lf 110510650499207) (lf 702645114417414168) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452263) (lf 127553684439066) (lf 16040452263) (lf 16040452263)) (lf 14967070875) (lf 70927023808609)) (node (node (lf 14429642899) (lf 8265105198911463276568) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 6936714450018637217824) (lf 33539064504349) (lf 33539064504349)) (lf 1056865) (lf 3375413)) (node (node (lf 122606352326811) (lf 9298167936022699835476) (lf 122606352326811) (lf 122606352326811)) (lf 9445602264933595545760) (lf 136904835899593) (lf 3473785)) (node (node (lf 99517413531813) (lf 8117306059743079727116) (lf 99517413531813) (lf 99517413531813)) (lf 909391) (lf 9298276040562678857908) (lf 1026927928699289640)))) (node (node (node (node (lf 1335429) (lf 1144021519816441908) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 8781695091172493295628) (lf 15503515811) (lf 15503515811)) (lf 14698569875) (lf 1144052860663316666)) (node (node (lf 1206988890263601156) (lf 1008898685172187176) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515671) (lf 1949806) (lf 1515671) (lf 1515671)) (lf 139103322218701) (lf 141303956119745)) (node (node (lf 120409073901723) (lf 8412724190796216795166) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557138605) (lf 130852890460196) (lf 106115557138605) (lf 106115557138605)) (lf 13134604255219359170596) (lf 3227973)) (node (node (lf 53328528793625) (lf 1114120) (lf 53328528793625) (lf 53328528793625)) (lf 8412634141899923931268) (lf 7449960495) (lf 107214464483380))) (node (node (node (lf 9463472261) (lf 116561655914580) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 90169483231246) (lf 828755251310133384) (lf 828755251310133384)) (lf 118211661586583) (lf 17249050845)) (node (node (lf 113810124972175) (lf 109964048859200) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953526453) (lf 130855172161606) (lf 12953526453) (lf 12953526453)) (lf 140202833862871) (lf 3178765)) (node (node (lf 51131384569869) (lf 9372062976718496792620) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 127558113624156) (lf 8523358271) (lf 8523358271)) (lf 57731273252903) (lf 3342673)) (node (node (lf 123708011454621) (lf 8560172030501967134728) (lf 123708011454621) (lf 123708011454621)) (lf 128106595147973) (lf 2056437) (lf 954870333587488792))) (node (node (node (lf 11208302727) (lf 1117015865977405536) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 8191246159524894654478) (lf 11611185293) (lf 11611185293)) (lf 8120967193) (lf 140204578824415)) (node (node (lf 10403111059) (lf 1135043455203901560) (lf 10403111059) (lf 10403111059)) (node (lf 12685107355) (lf 120956614574106) (lf 12685107355) (lf 12685107355)) (lf 1843297) (lf 3440927)) (node (node (lf 990895282853224588) (lf 1144030867007455316) (lf 990895282853224588) (lf 990895282853224588)) (lf 70922862567457) (lf 7047274537) (lf 3424615)) (node (node (lf 1351717) (lf 120955675049996) (lf 1351717) (lf 1351717)) (lf 1695939) (lf 7852564533) (lf 1116999920441557020))) (node (node (node (lf 92919001325701) (lf 756690508969213980) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458745999) (lf 120957017227296) (lf 131404458745999) (lf 131404458745999)) (lf 1810525) (lf 70926889590881)) (node (node (lf 7895918115861830975622) (lf 8486258964412544385052) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738221977645) (lf 120957017227296) (lf 35738221977645) (lf 35738221977645)) (lf 123710025212065) (lf 3506485)) (node (node (lf 122606352326799) (lf 9372081032898448162936) (lf 122606352326799) (lf 122606352326799)) (lf 565315) (lf 1117020816129425608) (lf 3375485)) (node (node (lf 125906229469349) (lf 108861046964236) (lf 125906229469349) (lf 125906229469349)) (lf 5302181903) (lf 141303956283625) (lf 878300894926897196)))) (node (node (node (node (lf 1597575) (lf 1116999922454822970) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 1163278) (lf 31338833158153) (lf 31338833158153)) (lf 6241820741) (lf 14020102025499227619388)) (node (node (lf 95118293082253) (lf 810742500590780460) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954029718) (lf 122058407919676) (lf 104465954029718) (lf 104465954029718)) (lf 8265136760400524181660) (lf 1157564759124213952)) (node (node (lf 981886983818403986) (lf 954873083440300072) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139101174472877) (lf 9445732855025110859812) (lf 139101174472877) (lf 139101174472877)) (lf 15369789605) (lf 3162439)) (node (node (lf 106113677910173) (lf 130851011411976) (lf 106113677910173) (lf 106113677910173)) (lf 12027664488512300269574) (lf 69826438291503) (lf 116561319952468))) (node (node (node (lf 13221601413) (lf 126457260564582) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962452104) (lf 107761669537806) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 118211594469526) (lf 16980549821)) (node (node (lf 927837190414786694) (lf 117661167124566) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12953526441) (lf 140752253354076) (lf 12953526441) (lf 12953526441)) (lf 140202833862815) (lf 3293453)) (node (node (lf 121506840682651) (lf 1008916279774150708) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 130857453863016) (lf 12953575611) (lf 12953575611)) (lf 131407277777095) (lf 3342685)) (node (node (lf 123708011454609) (lf 6051171644292049518604) (lf 123708011454609) (lf 123708011454609)) (lf 127556839325892) (lf 2056403) (lf 1135014318682636312))) (node (node (node (lf 13355901063) (lf 1135032463510175844) (lf 13355901063) (lf 13355901063)) (node (lf 1417357) (lf 9445732842930482954254) (lf 1417357) (lf 1417357)) (lf 6241869851) (lf 1153061709118554302)) (node (node (lf 2080579607) (lf 900814493674995736) (lf 2080579607) (lf 2080579607)) (node (lf 16845856923) (lf 8560136011600552755226) (lf 16845856923) (lf 16845856923)) (lf 8657838175) (lf 3227941)) (node (node (lf 52229017165839) (lf 1135030264822464608) (lf 52229017165839) (lf 52229017165839)) (lf 106115691421857) (lf 8121032745) (lf 3441009)) (node (node (lf 55528894308389) (lf 84671790792716) (lf 55528894308389) (lf 55528894308389)) (lf 14832738501) (lf 16712114389) (lf 1116999920575774750))) (node (node (node (lf 110512261243017) (lf 864776900026302492) (lf 110512261243017) (lf 110512261243017)) (node (lf 1387172460663054372) (lf 107763145932836) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 68725718556701) (lf 8658034785)) (node (node (lf 88520954929289) (lf 7084324429206577840156) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723839311917) (lf 8560136014899087638560) (lf 68723839311917) (lf 68723839311917)) (lf 123709958095008) (lf 3522871)) (node (node (lf 122606218043535) (lf 7231754255613330292744) (lf 122606218043535) (lf 122606218043535)) (lf 1728707) (lf 16980418765) (lf 3539325)) (node (node (lf 6641602578041397330052) (lf 130851279847436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 16040714439) (lf 140754200461496) (lf 1135014320024813612)))) (node (node (node (node (lf 873787397950718084) (lf 954870336271843392) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920940896786378440712) (lf 122055320911886) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 120960574963908) (lf 17249050875)) (node (node (lf 918828892453732493) (lf 1135001673762045996) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 120959433146436) (lf 3825639449) (lf 3825639449)) (lf 9298167940976408625308) (lf 3252619)) (node (node (lf 33537319477275) (lf 1117002670025932840) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905906333) (lf 122058944790596) (lf 139100905906333) (lf 139100905906333)) (lf 134705812644037) (lf 3342663)) (node (node (lf 106113677910161) (lf 90169080578056) (lf 106113677910161) (lf 106113677910161)) (lf 127007083520135) (lf 131407076245678) (lf 126456924602470))) (node (node (node (lf 1543577607) (lf 963886881576763476) (lf 1543577607) (lf 1543577607)) (node (lf 102266259734690) (lf 127552879132686) (lf 102266259734690) (lf 102266259734690)) (lf 8120885333) (lf 14093889002893577404478)) (node (node (lf 88520417992845) (lf 138551888052348) (lf 88520417992845) (lf 88520417992845)) (node (lf 16711622825) (lf 140753058660456) (lf 16711622825) (lf 16711622825)) (lf 140202699579599) (lf 3244303)) (node (node (lf 103914654638221) (lf 9150593972437638709312) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 8560280149878373056580) (lf 12819325103) (lf 12819325103)) (lf 1071984270166999238) (lf 3277151)) (node (node (lf 8265006124671624773776) (lf 8559928838321111941132) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 127556839309448) (lf 8389599349) (lf 878300893853155356))) (node (node (node (lf 1188972292462395396) (lf 1144040762276560998) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12684992653) (lf 1261594) (lf 12684992653) (lf 12684992653)) (lf 16846135515) (lf 8658083965)) (node (node (lf 10671562903) (lf 1117002668952191000) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026797) (lf 8560289133987883630618) (lf 35738222026797) (lf 35738222026797)) (lf 6510321697) (lf 3424553)) (node (node (lf 86441664369572614550798358) (lf 1117019164847833190) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197728417) (lf 128108608659625) (lf 3375481)) (node (node (lf 99517145063587) (lf 6936696424625011425292) (lf 99517145063587) (lf 99517145063587)) (lf 14832738445) (lf 16980549813) (lf 878304193193394216))) (node (node (node (lf 7379454317793297612932) (lf 1008892088102420508) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1098981675520925860) (lf 127554355527716) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 12839492374438441811996) (lf 141304359002337)) (node (node (lf 101165338640520) (lf 7084387479601361141788) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570810909) (lf 9445723845626832846880) (lf 68723570810909) (lf 68723570810909)) (lf 6913040483) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 9445363544462503018504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1459221259480481796) (lf 16913301708) (lf 3441023)) (node (node (lf 8412526040113556504708) (lf 8560172032700990390284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040714383) (lf 8523849851) (lf 1135014320159031342))))))
set_option maxRecDepth 524288 in
private def p20560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b32398c75b0e9103363b980cc8e4b1dcc3b847238ee61d1a390c7550e611c6e3ae871a8d8b1dac36246f58ed61ce21e3c725078d1bce39183c68d8b1c841e342898dea0a2234ec6f30511033636280cc80131a740044b6b87de021c5b54c0580660e3a19ac335180930262068c0897a30afc5e843ad86ea0eb21d2c37507492d3e1ba8b4e88230ddc208438d86e60e321d5c37507550e9e1ba83a68a130de4284438b86e60e2a1c8c37307210e3e1b9838e80a70ffc0294c8984a22ea25cec56917392d6e1b98b5a8e7f1d5439f4c878e1a1aa2642c3f707a930e622f8c38985f00c4617451f8a26147c2dd40a78092021c1b886a90d7a1c6402e805f014a029c1cb80d9066608145b64c838c0e0912640c0870d521af402e80a501e205440dd4c7f809a013c14b4b6d985601741548b6c8dc70a2437a87650dc6098a637c02f01352e5e220805c8d5b1bfc356413787ae2e5a041c13717410206040800b010509b60218c6e840308a414b41f98402003c0fc405380a609b405b4c3988ba16ea34fc02b0d3d08b611682968def0a2438486f68d971db4365424f849e30e22b9c50b0a560ee42b94c7d8d521ac63b686b098f70ddc1ea47358e6a1d543884c798c121962364c0230d9131de1a082d898eb09ac5af4c7384d60902638c6b10eda1aa4637c0f300b931b61278c6b838e09123a7c7650e9d31a600a81fa98ab09ac62a46d18e8a1b4262fcc5f0b75137e26f847a98cf11ec632c7330e5131860a5809a80c70f5c630406180c600040304c63882e2f9a630c37307a9317e1bc83d498bb073400f4c5b85820a5a62cc04b017a02da62bc26b0b412ff622d8bfc8dab1bfc36a4c55848e005405d4b4587ce0f945a24c5388ca0f52628c4670229313e0e68246985313c46144c4d8ca61322625c6490b4130fe01a8c3e98930de42dd4c47849e2ea2622c1c703ed31060998c410135310e15c836298830f340894c3d806a071c61e46b98dfe1ae261fc24f01411b4e3aa86d28e671db43994c33817e30cc00580b4987b093c0fb4c3b88b6192427684c8987309ac5d44c37809602f405a4c358096030405a4c3387be02fc0a0809a9863008c047434782f20d1c05d4c2f838e007a616c5370b3d1b2604686af0d621dac3b686c90d520424001805e9857008c02f4c298c921322316c6230c5a16ea613c05107620ea2612c5d71745308e12681c703f530861ac8361052d307e6068b5e983b13742748afa983714dc1d783a8983309ac05b4c178c921a4260ac4e709a613745a44c13801a30461f080a0981f0f741ea4c0d82d205b414b4c0b840e07a2265c3db0141040615e8100898f132c1e884c69813039c21a46f186861bc2603c2bf046930162ff865f0b2a18fa601c2b3050130064ee812515dd2ffe147828b03092ff6277849a97f70dbc015840306fa2fe6386872897ef00ac5fac08f08062fce35c86ff0e5d1aae3ae86aa976f2edc13a4acf82562b3a3bdc107058d1de63bd877897e30afc2fa4bef88b205640844bed85260daa5f5cbdd011d1c363b6870c97d32d943574be786de2f7e0158bdf01192f962b688e897c703ac5f0c405086d2f7e1be8bdd8d721bfc38a4bdb8e361d7435f4bd98e721dac39347078e0e1c243bb46eb8eca1baa37cc77b0df1298e0928a6297af08342a14bd58a2216ea5e9c2bf17692f462b485f4979f0d1c2cf4b6d84360a245b686da979b04bc54c46558c0619525e5c313055e2f262ef8280978f056452d46e18eb61b823b1c7650ec52f162ed863a97871b843ad876697830abc14041818dd21d820bec17d05260602530ca61024a2a525dfc5df0c751a8e3518706977b0cf41b54add95ba281c08e8afc9777176415a85f49773140c2a14bb78e061ba63b986e88de3182c32c46a58d4a1bc414446df8eca1b7a3a5c77b0e952ed62e985f48eb31d6c3ac4bb38256296a5d8c5e305051b1e092811d14dd1a8635086c6975f182c2dd4bad8c020b125d5c6030cad2ea60e38240974f037407f4ba581c603fa5d1c40508452e862308112973f038c2028434973b17544724b9b85122db4380436d841e141c2a041038b5e16dc21040fb82060a3c07d436986da0a2c1b44b998c5e1a6c24a82bf0bae17e25cbc141172b00dc04d4b938d0e2e4619e8658971f0af411a4b8d84ba0f8401a809c8e1f1d743874b8b856e08d414883648bf70aec2fd4b5b806e2d6a132c26505121b8c3b286f487530dd41d448eb806e0f6c04e48e9857e17ea213c2b7057a070220fc41f0b66109a11bc0e516c508ce119828d046d239615f85f891c7238c47288e9087a23aa473c2c10bf1238e47088e7087e238a470c443089223825c4c5d50be51a7e04786b30d3e1c3c1bf4b87855e0d9a5c2c6b517071d5439a4741804a086402f46d98e821b625c0c4630b752dfe12b858496fb119c1ea46d780521b5c047c085011d2dee021805e96f3174c2fb4b77810e029a5bac07d00f62dce15e823096e30ae41b547178ed61c5a5b7c2890dce2db63bd86f096d701240534b698d5e1aee3b586ba96cf03dc14b4b658ed61b2236bc1db0d661d7436b4b63841a0a5a5b0c3430c160b625afc3ff01752d760f081f1003d2d6e1ed838e96b316645abc2110a892d56106854096a7152427f850e96a3038c21a4b4f80ae0eb20f4c4ff0a6107760ee81e9003d) (ReplayFast.packedGroup 6 0x3c1224c4f893225a622e842292c7313c61c49618b321a42471c1bd07a2120c315868b0d0216746e3874791c61d1c4b08445088225924b0c963089625a23a3c44d0e8e111c4b0495d9b92154c2ab895c9b93247c2a8891a9b8f117422d8c390a7610ca6e2c6af011d31560de82d918a9370e09a8dae9b832f7c0844b85970a11ea6aacd550e5136fe1228241067e099c14b4dbd88aa0f9437944df88ae048426f4dbb97e6368a6dcc6b30d621c3c394837d0806104c26784989b6f01241cc449f89a6100a24cc499079a127a6dac4dd080536c635886bb1b6202326d9c02b1aed30d603d807d04162dca615c25704891dce1ff8c348e6b0df439a847a8d83008c01e8c2f014a30ac02e833301ae08143b946b78d6e1b040478db1800202926d7c3cd059e36b608b8dab803209126d4c043072d369e26e841708062fe41be4da5824a368e015808c98b30ffc62c4da1842215026cfc2950a852e4e30184af1725367630283d49b37002c00a81fe97330ecc0288b989b330f7c0a084969b2f1a6434b85d311c91a7e1b7869e85b30cdc16c4d9580aa0fe405b4d938bfe18fa6c8c5df0c0e0b64145833f191209fa1a9c663065e0d4a6c7c31d180536365ec84a69b17180c32c4d8980160ea26c3c45b1b0b0fec1ea4d838256359434e4d7f8692196a370c6e10dd9143e10d8d7f0a1d360623084969aff1c8c36e4d7d9ada100a653c51b194d35ee6bc8bf30d3935e60118d77825602326bac0cd0805329e65380a099470fec6514c9d993a1a9a6b9c6b11ae61ca42014d7380861abc35987170d560e5c222805c9ae332743934d6f89c6054c6b5c3e91ad6100a6b6c6c30e5d35ae39386bb18ad1a762718402819b1ab439740098012033434e4d639ac60e626b4c62f0929359e38d872a9acb2fcc0464c6598ca11fa6b1c54b16f514161ba85050a06007c1d583a907ea30226b0c3f5173d357e1fa83a89abb119c0c14d518bc63542389c37f0e261c5436c86ad03b6001402f4b5b877a2d6a64bc025192d33761f08cdc9ab7140c2dd4d5988ca118c6a24d5780920fbc05242c58df20b126aac73309bd354e3618d2e9aa307cc13f4d19876a346261bcc37068a31626a7c2a10bd90d0e30583430cad353639286169a970b5c3074d49880a10826a3c46b08d2351628a85230b75137e20b84de845b03ac21c4225844a08b26a1c45b181d35065ee80929a7f09bc05d83490b4533b60e38cec82ef05dc0bc8296992f09b402183eb192d34f635486b118c534ee21684109a73079400f4d3782aa1164084452d86da0eb21f6c3ed0a5931c601e8c708edb0dc43b646db802a07f2352c6a50db6087a69ac42f082132161ba8c849a6700c4063807a9a63016414b4d2f87e6055c0524d2d814a2da40464d2b80320902694c21916f5349e5ee808c97330fdc5cc4d1d87c23472692c03704ae132a691c241001e0282690c02f0186026a68fc3e1187d347612b80a09a3707342844cf58bb233d268cc3d90a36301268bc5d905011db620b876c9a2b10242104d1382de0ff461a4c0d81820ffc0298c0d186934460608d0f809630661ff8c189a1b13cc24d4d0b811e2f765ee837e9a131af4358808e9a0f0f742c14d0597d632e2681c1cd0a5134060fb81fb0a4a0a0267fc62f0b0933f61cc82610a56167a23cc61108f133ee61c83d499f30dcc1ec83d499ef0fcc6174cf5856a17da679c01903f533c615a828099df1aec659ccb316d52f6e1cc8bdb16d533b612881fa99d730c463e8c2a8daf001436b4ce98492023a673c1630175339623485ba99c709ac6444ce187ba15fc63dc6350c4a30e463d85ba99bf0f8401780c319bb095c04e4cdb87fe30da65fc251197d32960198ca499b318a42dd4cd787ba3356317857e99a70f641d885271809334601e805e999f18442bf4ccd8072149c1c84ccb8d361a64301865a99930d0c305865a97ab14645ea4cc78a061502662c67d0c75330e1e485829983142c2c14cbf8072149c0e38caf03fe07ec158828096cf03e45b34cbd886203ba65dc6b9011932e6286837e996f07541bf4cb58a160dfa659c261191132c619f82d8995f0f6429185870bba0e42656c7190d620232655c7170d4d32a61ec851b0b05329e2c38493072132961d8805100f5328e32484c298ef183463b4ca1852e327e07280e9003d327635d80a496fb0fec5be4c9b84c22dda64ccc8706fd325e21586a70e2e0e5a5cac3db1729325627a81ba992700ac20b837c9923119c3ae4c8f8c921a5a646c03300a20ec403e4c8b882611ea296c52d0731084e109805e98c7008c0464c2d87ee30b262bc03d014931361fb83a6987700f402e4c2f807a2dda614c3f900aa02ea60dc073074d2fbe0248be788560e5a3aac1590eaa2f7e00180a4973314dc1d44b6d80920e5a5a2c3f900aa02d2470c05106ea30ba3b9c02316d91dc61ee8b988edb02145ef476b810a318a3b2c08517cd1d761fd8c288eb70fec626475581122fba3a4c5e508451d1e22788e086fb0dbc1be438186de0e021bfc36f06fd0e561b8839487330dc41cc410981120422054c0870151029604380a4872f0dc41cb408d810a0232048c0850121024e04280928e8b0ffc62b473987c62d12384c3f718351bfe1fd8c3a8dfb1c2437e42898eca0a22361c6ff0d851bce3b686f280131db400446cd8e8a)) (q (ReplayFast.packedGroup 6 0x1092706c0e301f9166e2cd83d486a717fc70683528c33180430c4e1b8b8e180430b4e198bca300a70bc2090b2607a22aac5c10aaa385615585ec830b03ac0c24bad8df22eb2709c5bf0aae17b2708c2050435383e2e582749c1b1c1c30b4e0b8b8a09ca13fc5df04fd382634582bb16f118ce319849a9a7b008c01e8d3d00bd0a0e15885e303de0a0a703c5d91c0d011e02280470511381e15a85f899fb0fbc67e4e058c621612620c6390b090f1e38783c68f371e6c00f474382c604cc620809b00260f2405a46c38d861d0a701c31506d131661358c589c0300c413c822703ed026601780c3013118ae129862a9bff118c26148f587e623d212cc03504b20282619c3fd02de30ca13ec2b304f937f621588c69bf717646014c69801631a26fcc01506da0ea2694c0251a5132ae02883a896f7140c29f4265865a09921f6c04316f632ac1f64df787be04ec6374df5819e05840894099827e02626f9c221038a07da6eac25b1ba937c629285170b7537be1e685829bdb0acc07f4deb87fe015429d83a89ac7009c39487270e561c3438b86ab1ac60dfa6f4c2cf0485379e27480f312c137961288c6a9bc70f746c38de198f20f526efc51d1bbb0f8412e858299fb012435d871719fa2dda6a9c3e104be027a38fcbef0092354c38f4ddb88ae04840844dd9804e0df26ebc4e7080537560e382cf04890e6602183989ba314542918dcf987212526e6c0eb086932ee28e85808e6f11f465d87369b8f119c21680d3082136062ee842097d32fa40464d698c6216026afc45b09da35a2698cc3900c52e165c280909a4f008c4b04ce980ae34c264ec13b1b01326624386ae98bb037c2624c55836201cc07d4c3f806e0e4260fc72d08052ffe3588ce896db04746d14b4f80aa0fe41d34a0381c610da4b1c88510f610fc43e4961807a0fa46ba805c8db7002c36d495f910a112443f495187ae0e42498c3e3124f13a4201492187de2db247bc3e9080523d60ac8c5691e70f5c1c5469587be050404f462b87be0514050449f886e357c21a4485886a1d1a175c1c507a600c4027801e85cf0bd417d82eb126103a607482e111e60b7447b42e181d20b8417389228713257c48f854d12390e0601e8c9d00bd09a61f2849e81d323d449082f1124d00ee317803a80db009c64c88e280770f3401d8bff090a18ac230845f12c230fc074806d0702095c6e3406d86be2d3a01dc62b140625845ff862b071201b422f8461079a0e042c2825112a217844b180950d2a09a401d8c5c92c318ac4b0806c969f094c19443898c5601b462a84830712258615c869a871331546e683890016349c3158483083612145a7806d08be118407f829501be30e468d896112c6307c1c080c506be06fa6e6cc550836120c5a7862b00da1a6c1b080ff012a3172693cc5509061214315806d172a06c434d4c5d87a6037607080dd003d2d3e5a78c558c5e2ffe315806d0932069c34d4b4f88c2117403680f701aa00cc07c862b0906106c34883d30c96025463f801e92d32fe420148e3804e017246fc02b011d1d561f48b7684d3099c13482968c5718ac03682c10bf208f44a8462b8c5617546e5469584ce09a45b3448796ca1aec1f9875487032d8416c869480db01b424381410236271c6e5845d08be0d646a28a8486b3142c11c423d8a2230e211cc02b1a4d07b6073801e812b073461c406d88be11841e8806d04d6025462a862f1b9631dc4a98962812b01b412a809481cb14ec1d6409584d611841e88241048600540e680b716be067c63b8633065212642f28c3880db118422d88e317fe025403680e518ee0d7c319832911be12640f680e98bca0a0a072c06d079a09140e68c390c561612036c09508b61184471806d070208e43158359093101b65ff83d318ee0d04182823d049a06140e1829501d20394117806d003d0256471846108b60f4c04a8969169e0d0411e8c9f03092d3e4b4809511c608e43158b4f093108e6230845b07a637340c280e901ca258c11c801e969f238c04a896909060d661ac85d70d350d66230845b07a60d640c280e901ca007c11c896312a6372a4b4c09511c6118422d83d111be31dc1228243002a0734134818501d630e431584990836175c4b08b4f0d36067c03c83b911b5237e230845b07a60d7c3198329064e12642f28341030a03a40728c5d1871025622d846111c62ffc0078381048a31dc1af86330652070c24c85e5012a3744141438192a2254c61c851108b6238c230800f11be06144a98c390a060f440758dcf0a1609244b4845d08be167c130862f04ae351424c841300420e024a9c62b0bc212624a8c3cd19a9237e1a28341048d236e46d895111ba110c46f4951888e11144aa48db92a2236c227895292d325a431784989ba300c40624dcd868a258a4b4c8e30a8e37344b48dd09ba70fa40544095879a30fc04a8283048a0ca463b4dd18906116c230869b0d2e17e4325828f030925a66e6848311c6118422d83d306b2061407480e51872073400f89690712372a6e7c53b169d37362418dcc94070d7c34d48e391c612645018dcd8bc2372e1e6857e9407238c5014d4f8b8a353a6e4c7630ead313e37c876e94070f342bf845f08ba3514627495f8aae153c4af438195460e0438587150d761ae40478a2116d6280a5f5c02b17d60df26e3c3cd0142) (q (ReplayFast.packedGroup 6 0x2c1a074c0e905c223fc47c82df11f523fe17782e511fd03860708943127e19ac4b649438cd219ec4a340e18cf219dc3328942816b037c07080b499470a5414680fe97c709ac61646ff88b6328c5f186fe9dff0dcc1eb8d86896729c4559812b13a512b625984ad07a93bf601881fb05623a2c63f80ce9df70f7467f4ef9824a023277bc3e31af5039e20680e701a9387e01e8e1e9deb0cf419b860e9de704fc68f4ef187d230ba777c6790301312e1fd8c4a9ddb0f746c34eeb846201e2774cb771dcf1aec772c7271b6901be1ec851b075e0e3a034c06f00d2007a6dcc02b0472023c08d8db89dc7105c1114ee187b2146c2bf43c187821cd26d8c7291b621c9a0c7c023031d3b7e76f87271c413b7e35d8b6517bd3b76222840288b30f641d7845897d30f8c5f44edb87ba321276cc72711ed3b5e12f8c109dab025c0a74e798a3239e2030c21900c13b4e34d86970be2193414b4ed189ee1a5a767c5e30b7508f628c823c9d3b0acc74e4ecd8c2211fa5f4c02304d9249e2858e768fe735cc04746c587fa350a003c4d9000d116628d838a84db13a413643ed804a08641f6421b8556086a1f8c6b10e5209a2003c45902aa047404283f117d2023400386af0dea1b142c684aa8b17162c1ca47ef924e023a39ec3d709351b2e3f781d70fe512a64e58109805229da001c42b02aa12a422c811f0e761cf4365871b00060422765c9fb023e2782764c3291cbe0522530ca61024604bc5324ec780561c347614eab97620c8a6edceab1cb532d63598cb50afd2d262718b489abb357408b4a9b8b522a6a5efc15317be376a5fccbf91c7d3b167228ab29d870dfc285858092cb19b44b24ec187c6100a001c00317cd3afe0958a9486b30f742c08e7b06b2126a75ec4af0759320e6418cb09ae70f8c6b9486b917a11344354a5587ce2952309c61308fd0d6608d83589d7704ac3b54eb988c6133275bc3b3074d249e3588729124d2fe65fc88f69d6b1cac6eb4eb3887a2482758c33d0b413abe2748bf69d5b123420f4eab97e636ca6cbcb6b0b26364261dc12b14f5063e04786b10e521abc35d83e91876315c0c788f6996b1c3c65a4ccb8d1233d2472cccb1b2e23942d7865a9a3714ec68d4ea98bc6300a1d5c05107553a9e674843107592f365e68ab298fb04bc55b4c3b986231f461d4d0b8a16342a628c167026a0b3c62841bf8386037c0df4ea585e6225a751c02b1c893a86672811897d7105c5f5439780860e5a6b2c11d1ac9303602580c11d36303269bc3e509a62fda5f4c11d17d2047469b4b45855e0a5a3a1cb450e8505be1fe816f01753a7e2cc8570972f0f9c6d34b458016003405f816302662e5a0b6c437099905a66b38be681030fe41d48b450a7205b40b4822516ce020274ece190502177c24c4e9b806203e47364e99841608c274bc33906c93a567118b2c9c571c3c7154d7589d2009c1f1826d9aea09b2738c53d07591d161ff826b0e8a39c405d4e938c9e183a36ac6d50325033e067801e9d230f8c1f28b269d1f00b46d34e8d97f238fa745c22704420a5a744ce2313e53a1e06f8296983b136460e41f7803207da0bcc1791d0b09bc6144e838c921d12111c4570445348e1ef814504a6348a111c12108f5080611182008953055422c84a89d0330244704e5987be396273fc12903252ece1a781928d8f1b1c5d98a649a7307d469c4cf3801a33ca73ec37507761e5273dc3cd0b0929b6537812f14d92c1626884e1160939e61ee8cfa9cef0f742bf4d638086358a73ace571c451b161f284590d8939ce1f38a8e969313642758b489ce3054431e84aa9cdf071c6584e6d844e01e2672c46b19c932c61228cb1048132460ff8c910b0d39ae1f28da69c9b0f747264e6987ce38ea733c3fd0175399613c81f89cc716bc2da85289cc303ac14b4e5f8646042c1944d03848a37946814bfd87ba18e40a18bfc9cbb0dfc38fcbf91c69198e06f80fc86a7198c1a942e787de1c7a170c2e705c1396e1f1869c83030a840c04e138cda384a5f7c3ef17dd00ee279803a9c7f00b465c4cbd804a32e202bc057197908ae128822a859309541644e1787c238fa6f9c5491c2d36de0188df28e8702fc3a14d9187de36da072c3f701c932461848d909817059c648454b8a96302a1a3c3fd068d30fe1ed8c3e9b1f177c6c74be181c62f825e8c5d517a139662308c849caf2fe41bf4e5587ea0dd46a14e53867209c2728c7291c9f13a447b4e4d8c72161a725c3dd0c72392612a858498830f746204dab859e36ac0884e478b2a12aa5eccbd9095539161f48da6979f2f3c2ce4b558a06157c5aa44cb806e132a602c3b11809238e02188e29c870f8c1cc4e4182ce119c09a811285930b241214e3f84be0272115c0310456071c28e81fa9c7b0fa46da4e3b8056369a71cc3f507a92e5e08983d101690e5e5cb8396990300f46404e3789020f5271ac3e509a2100a711c3e51c4531261bb8c489c6709742c348c790da111c4634e318bae17ca717c3e3004635cc0474e2d8d561cac6da4e2b8e56249a714c25711d5389e0218be6983f2e0c60f4ccd87b23332712c03307620e3264ec3df193931de0878c769c4713642014e2187d21a7270fc3f30149382e202843289130fd41fd853e870712241c1841e8303382c0c08d4e97cf0fac5f34e1d87b214a21c3c38707ba) (ReplayFast.packedGroup 6 0x2b7417589d902562b02175cadd024204944f042d985d611ca163c11106260c3c2c041e7956e04944ea419b9e52161a088c2d90222066c10581e704f9066e5e5819a847f11243d0419b8566345c163819b05660444148836303620b6445682b302220a441b181b1036a0b6422488aa83370b1c159811105220d8c0da823f06ca19740cd861d08ee172417686010c321dd43b787630df20a042f186fd0eee11244848555121d1dde159811105220d8c0cd81b111151bf6198877a8c3b0acc088829106c606c40da88cb058e0acc088829106c606c446742c78566044414883630362386446282b302220a441b181b51c3206c4461823f0566044414883650cba0d8c0cd82d91c3211d430e890d12720cc408382ed0c020b1c37e8777050216f430c461d847e11d4159811105220d9432e836303360b6470c85bf0c3a155c0d8865d08ea16fc70a87610e4a22a430cc2ed0c31187648389130662041c17686010c3a186211fcdfb02220acc14883630362069c0da8e19047e21fa3e2c7c5003d02ce02580b2847f08fc43d47818f0216aa088c1111c322b5c1b481b50362069c43d8cf512bd08fe224888483cf077c0f3823e95af3084795491b87c215fa088c2b315ae04420e4c1c90b75044608d8b4506763b2c16c891b02220064123491b82363a7413e8c6d12090bae08d891b05d5233e22488ce9e530f241e684c89d970ce45a24e7185662b5a57bc05907ee39c256bc1b501f907ee0e281fa94c30f2c1e98496920b298479489c886db0eac1d383f706d923c64788ecb13b123c64788ad702522b02478c123023a2bda477c8f10aae153447748f191e2153c4824d5d867635740bd495b8a1615444ad4f2b856603f2794ca611382049c4e74d5d9aba04424adc7e90aa6215216cc2d904f9247623b84751081246e23b8475118515262a4891b0a9e256a48dc91b0a9315242a9891c85b30acc19b82d906c53c9e0118bf485b3094416c447385d621fc238887a85d7221c462847311950b6619b82b3050216bc16c85e3038e0bac00d8efd01fd0bae0cd81a705660a0419b8b450b5e0b6408982eb01fd3c76746826882cf059c78e4c71804631c25eec02b17b9391e0168e449a5f055c22a83e909c61af439d8e47015134260008f0e97bb04ac1e04ba78276347247dc02b1a1234ba43ecbcf1b1521d61288de5038e160c2c285250a2e320c3038c490b7611a41ea4867804e2f7461845f38be62e242e9857e8b8300bc05e809c894b0fa4385870f0d761c5c395839f9aae2484252840284ff079c13f42c5910a0b142e08880858b22141cf886f0d9223ec2ab888710e617b42d685c310f60b141598867089e21e443f83850613122c20f42c58bbe2f2c140887705b60c2443a832b06a20b14380439f910a1e1414188731a9e151c2a68879110608345dc850307360e7c43e8963088e17841c288670a520af403b8ba716b917062e085510bd90f0620b83c11b4d32b61ee845b0c5e250c24d84131959353608d8d1c983f0ffc1ea447f983e11fa632c4e318ca1a722e2c5c51a9e16e66a687608963183465843eb96162cbc10c89a480070fac001422d896208b22dac5b90b6a11b2792c15702a62b7a2b1c56317ad1e063ac87809dbf075c53f4eb386e635641ea4e1b87d23b7a494c7650d6224a43948ec0995b046c3b24c4f804632b46c84b5f87f633e2499c3d91c49094e129814a92533acc357492580320462137c26f16bd248e66886a90e1a32f217ac2f512460c0417d893292470bd449482ff12450bd617a82f905e22492383c67305c60d443838e1a8c3b313c163427f856209fa30dc61b0b5a1872791c2b1052d3c8633e86549e3f06dc1b14f1d80a20ec40198ca500fa2e7c5aa83aa9e1f388c6b68d2e9c2700dc12b8d1d11d605040644c6f87b602f4637416f80aa36540b780ca9b5700cc1d8805100fd34361ee8d0c983b061c60e4d9984aa36aa582c4e3160913be2778d989af3145c7874d5f87c2357a084c02b02111b261558e12814f0fbc053408981121b22638cc711af13b9e77388f49e3725b478cc6b10e5236d278bc0231ae6318a136c3e304d9366622d8d989d671c5c7594f15894a2a5a5edc0490c920fec2d0859d04c214ac5ed4bef87d22fba0b4c3eb0086134c0b44bf397e638f2283c26b02ea141a633c41318cd3c4e1248db89a2b071c018804b06e6149c6668caf003e341c68a4f11817a2e3273cc02f1a3914462888e7880df00dc0374f0f839214ec2844cb7804e1aac3878cb719a102e61ff80b88e131c24005806e98f3104c22c4c198b3a2f3c63c40b9983209ac00a801707aa02e463b82469e1b009c785c3e31b4d31ae1268c6a9e132b2c58f8159146d298e5318a9e92df19e44b749458cca19ac32f894492df19cc4b74f0787c234820b4c169080504de05f81369acf02f46fb4bef89a6100c6b38bee9a1b18bc6864d218266348223ccc3f0afe104c23c4f0584ae39ea781c4671c730dd471c416787ea01441d48b5500f9020e0b380829e03008c3588ef89ccf02740078cb0991f13c46474d5b88c611941fd86490b0a160c2ce86291ab5357e12f8e04963300bc70b496d824a318a12cc13904b1250e1ee8d5e8a0f012c733420f841e141c2a148ff82a6355a47dc5571a9d23e615d85d50d1e17da10ec2730dc20872170cb190496)))) (q (q (ReplayFast.packedGroup 6 0xea620f8a9f0c8213742ab8954874300c40c180210aee142c1bf870b0e1e1c5c3958417132616947218269156a2aa4558891f190a11946f842e5922e155c4a6418383e20ea417284390712145c2ed85770a3a30e400883d509120e840f883a905ca10e41c481830062145c28e85770bb630e42478c850901123e2a18ca311b512066d08c8888730b940c184ad075218bc1378031006a14740628abf1172230433388bc87430e846cf843883071244008848f0c72003c0068579030612d45d08c82830718e400785791906122c2488481095a0ea4317800d0a3a044c0c181a1033a2e2430cc86b1169060e2bc848109222ea408b833f0226122c30c818301d6104230cc6251be112b6317851d17120ea401881f1095a0ffc1fe83f916f60e2455684bf932a05a455c44ad8022145c2bb85db19f50ea628e8527068f00c41df42e58c5e14742bb85f284df09bc0fa803103e2004428b85270a3a15dc2bc85db0a160d1c17283a907a212b43788d02895b18c443a43a9990a0eea172c603006a003433e86551afe196c66486310c5e1a0475089f9029a241407488ef16720b944fd43478ede18641ea42e58c5e18c43018035001a35fc6648ea1120a08e2137c57705ca180c0fa81f10a2e14742bc85db04de37c2172c6030a2e15dc2ed82e50ca6192432b42e58aee00442568031006a002c28b851d0bb619f41728bab068e1dbc1ea80c5097e0ea445c467d8cfa2ed41458baa85cb18bc3188577001a145c29385db05ca2ebc3b78875097e166e20f841085cb149c28e85790bb6340a137c603006a00340e7826f1e4219546bf865b19921974318862f0d023a844fc814d120a0e24172426f806200d400881cf123e09bc32e86310c5e1a0433e859b0b3232222cdc1cf071232242cd8469029a2d8448282e5920203a40c088fc84df180c00586570de22e44148828b069209bc2a18bb5018a0e2445088a7117a22bc44d82e51ddd247e00583f7074e102c64246579b16004432b876f1b091bae5af83d9071d190648f8917089224622d6c66b05360d4438287010dd61de413a85ad0c8127e6148864b0a81277e3388bac938706c4621424d838e0934700473f94da270a067c0cf1d7e317c4fc40cf94da277a026c04d019d1b8615c83390e7e0a5c07184cc84e7172c0e982730dc238422c5c2730b162d4a5d6c4710c3503fe339835081bb2eb43af4069857a037403480fe84ff0c6c13f4f2b834e310a76ac55103b20602765c55703a60602187c2af061e0d8a656c2b918860dac16d8cac9d3b33a41d6473d8b6e16bc081873d0845383e14f8e0e9d0f11dc53247cd8f761efc0eb87cc9ce30a7c13a4e4983622dc271bc59d04221682697c3d90a4e160a62fc12d13911b0e014824b011d1a966298c5e8b1f0f641c6458d841e150c1bc801e815311541f4808709c634bc6de858f0b1a02a436184aa8c270cb410282a30d49139627286129c63144460f4e1d89ba0fa45fa4ac1958237c2319c4f30c65386645b8d0c8a0b0f5c71284190836301402883b10066117c28285ba9bf72e2471889509bdb0d7c64748b7847a335a1d4c8b7088622f21c5c3d708ba117c28f838b08360f4461c85350a1200541d44deb8e5209247634dcd8aee0f52288c3d10a2135663188e4896bf35645af4dc588b613b437f84949b330f2c12f8d530b0935c630f86291891354e313863718911c4e01387128177095c1ff826b0482090c00a801d017631dc56b4d179baa00e2685c291051608d2660c2491981165e0158639188215fc1248d0a897712ec6e6421b840a086a0f4c2090b2e07a249ec92d126e0bbc49e4cf1826a366265bc3e91c8a36d40008d70995b19740c0426d804a09b2396cb830e5a38d2650c3fb19fa1c2a648c4ab04c231fe31e85a082cf00cc0b34c6b84d605ba5d8c3bf1bd524be1f0892e968b102c25c846c95bb320c2c24ad787c20f52117c2b7041608ba560c2d118d52ade21683ac93c313b465649d9807a32dc35f87549383101c67c403987b237940e385270072324202cc0590a7a0ea24afccfd1b8925262ee8407084124e62858cd6925f095c2c1491387c2095c2e046e381ba03f2154c2a90dc5243e31385ba921b13dc62584fc92130cdc346830706cd123e2478e36920f19f46c548cf857617d2462c34519411cfe1a28e868cc306b476a427d861e09f20f6c5d919e103b607681ec8b171cc4376449f880a127a1e2cd1f07be149c66684931c6505160a28d52878710ac1e283c309a6162c39f858d094d162e21583c30e3a162a32cc48b083913062a888bc858f00f41634499928a25bc4a442d9827e2e52163c6bb0ea90a0e1308754822313041a480eb0cb216dc21d406b9bda39c4163811106220c4c1598f2b03620d5c5d8828303ea0b6424c806b119d126624c81f50506178c03e838508460ddc2048d3885b30b1c1598f2b176207d414181b102220b6433088c5009e01f216cc11106223cac73881b106260b6454448cf98fe01f2462c385083d22b657884d115dd22ae1bb83730796126c21248a98c1e3122445c3cb0b091dee19c836a8eef048453547758a5238741c646c7867a1a141b5461d8d8e18744e7476f8c122e02330c35716cd07ee01881fa8c3b270c09089c08c330fd41dd45c98cde19844974303860631aa0fdc22103f511ce0178c1085d7) (ReplayFast.packedGroup 6 0xda416d8205043e1b743748e0e831319b4431413182220aec08385fb06f20dd409888fd06ce0a4419e8337157e312467a880f103615142de85d505d220f45f281888263044415d81070bf60b6c09885f317ca15842b38cf50bee16f4363818883ab07543f387dd03b21f6a0c4c7ed10be2164407829d03ae162a098c5fb107a044415d81070d8d044636585cd0222200c2e5881d0be62f942b385470ac21f844128827053a075c10384ff0a1d04462e68cf5105204444108749129904461bb83790bf61734416829f175e33d44148a910cde208c10187c306ea12bc0888b510fa604c40c487aa853f17340838cf510522a44337882304060f4c1e585e5093a13f2101c5cd0bf620b4101881f105224a449e420386e60ddc2468424820f17340838a91040619c44114203820e17343a686e50bf620b44948821175a207c22087aa820f1d341e983cb05da1b940d781b7093a0cec08385fb0f49041e1ab82db035e006c37281b5036e068c15d8017125203bc14b8203053e1e4467a8106853f00741828dbf0685041e00d83d302260a7c3e887bf100e041c743429f80360f4c0898331087611dc3d7829f0fa910ee53281070f0d0cc63dc87a7053f0cc414f80d716de383a19dc1af003600441e581b701360f4c0d18113099e241442e42ed8e9a17ec1e98377079e0dd41768293067a0cec19b880d06ae214c40d87d90992176421d880f109a0ba478a46cd86e60ddc5bd42ed91161d3415d836515220f4c1e58315093622ac33887cb123a2a22098c5cd0fa6204430083730f860bb437e81070df61b34098846f08ee107c40f474d8e9a19b4548485d90ba06bc0db878490bb0074008801700361f2c0d5879a8e9b2a442e6882910ba23ba2fdca910bf61d3242ec1b70f41215e22687b6901b0f4c19b88a88e930dcc1bb87488fd706dc1b5474d8cca197c43045fb952222f45b486e50fd633d442b880d0ba217ec47c874d1075215e32f8a908e9b2f942b0874c8fd7197c422474d9522197c42b880d0fd6217414e81d70b22152c3a686e904ed2da632f866910a122f62e68a910cbe20aa2e6c34b152222f45c385cd1076159c2f945cd970e215c37288450b9a20ec2f98be50a8e15843f58cf510ba0a8c103880d09fe075c28746e586e60ddc5b446d18da21b92212c5e508492e5e5d48b9697db2ea44114bbf91b62a425d6c1b30f252eae2ee841d86e60ddc20e4ba98cf619ac42948a78cf6229a5cbc669105924a61bb837512512e1e3398a9096f7175c20e4b698bae108a5afc5dd084522ae1e985d7115519f600e80110bb619f24a7c01d129d2ce61898b86957f0f3c3fbc3391d611fd63fb866d0fe92ac625b86f092b724143c2465792b6195a556ca6313952a5600e8255048920261b9837507711b2e45e8a9083ab1b2c0e981d5101129be1e5857e94db0f2c1bc83730b0a15fc12d891694cf0074008851d03f9283e5d782448cb3177432c4a0386e62a124fdc3cb0ad215fa4fcc2551115253e183831704891ea622387a8925724ac3f5494d887e207a4a5cde50c0e2efa49ec43f104124ee00e8e9706ca0cdc123492b8cda1fa2494c4af086524963018c4892470dcc1ba80750775247e17089ec922f175429447fd8ffa19b43ff49019072155c3f140a7804630c435880a691fb0f4c15d8ef506cd23be477884f0cda2142477c6710cee218246dc8db0cd619e443148db905a199441448bd917a20ac3368828917b19e43398860914f19e4427489b8f4219b43d1486b82ae34b242acbd70f3d110e41c84431061113e3d6844f107105d61bb83750f42113c221878314061e6208cc17507a60462421c6bb0e2e365a40cc54d0a9e1fa239fc70f1c7d1a9610685448cfb177c0fe465b90060ba440846578fce155c42a465590521eac2238820813b0f2c008809d062a026a320c9291b4518962a383b70f2918161b9837507721e522f9c37506e60eda2d6c3731cf9145e415880d05ba206226acb69186112d64208843095b0ddc1ba844f08861ebc501883e812700ac08d83cb04920c7c65a8092847f08fc3cd42ed8f862044176882a891f0f64759418d8432248a07ac0d7031a03d2244c28f17d912060288eb68873118476d43a988b60dcc20d84190d490c2e1678255124a091208cc01b02260c2c08c43a1859e09546d643478a3a274a172c2d71bc909be26a80028423009c72e40d381a637c20c1c51d0a4e0d1c0c141f18b522a420c1c1f103060b94137868904220e22067c73f019e04a409689ce84df060c0f8851d0aee08442f983888423322428b851d1b4208441d48bb883070b9426781830042149c28e850b04de0e8459f8b4706fe0f944b4426f830600d4010800d0a4e1474285826e85cb0b940c1803500420034293851d0a1610e4137c26f156612044ff8b97141d12065598aa3047212cc0928bcd1c82299a21ccab307432a8c1bf871f157109be137843907410ea62bb891f190a18146f843a187f61672172c51d0aee0b942f9863104de38242938183083e07d40188035004215e428583a106fe1c5435c83a9152a264c4e7893d09a613a463185a5156229bc4828c0b15690ea620b892b126a252c4a7893b09a20cbc17785ac87432a7c54984dd12790b962938183083e07c41c4852b05ca0e841d444398022145c28e857709120f546ce84631be1)) (q (ReplayFast.packedGroup 6 0x5c2ba8835055620ec1878a910cf2199440e883d036e0cf459c880503fa3b7a187c65d0cfe155441e80dd0ebe0c3c41b42ab8796333a00bc0171522041c332883b107a05d62ed8924802f1f8c32e8175103a1a34343883b107a16fc36485ff0ebe1d843bc8725066a1fe419c883b0c2e20ec04d81b707960074008801700360b6c4e18f1f00fe0abc065880505fe161404b87c482eb1f8c0ba8d71107509d62f685c306aa20ba0bac34b055617a41bc83770c221b2434987610ed21ba435184791026182c5d7822f0bc2201441782f304e9026e20e8a9102ea026c3c9843d0cf21e84256c5d3124910f620e8a9102ea1e4c33587a4886f177c2dd44258c06174c662409d81d62eac04e441d9ae2026a1c3c8a7104619dc4144367870e2fb211fc9050f8d05d61b3809b047e1e5c2ee8011003a005c00d841d09161e6c0ba8425051624ea0bac01d0036004400b8175013510961b3809b047e1e5c2ee8a9106ca0aec49287a10cce1e921b3c94f01350d561b983770cb103761bc837501ba14fa11fc09b06f200740088377002e006c11f8a9106aa180c1b3879b0cee16ec2e987a086cf026c1aa8b930f32180c1bc83770b76174c21f87a086ab08fc548809b0f4a199470487a0847f026c00e8011002e006c346868b047d05d6346868b02e9062e2ca84ba8137062c04d430f8e9616442a54305879615fc6a88584850f06d45b8409b81361e2414387a284fb00ac6a041eb83d6145a0c5c09b14de062c2ea8011002e01f403c856711cd062e53785ad0ace1e5206ec011002e0f3c00d83751c6e16342ce409b879615fc2c289f901360ac46a8409b83160f2c2c2823b0f460f2c2bf820d087a026c0c581070d260dd41bc8b5901b908be1bc83771d9d03763d0879f0a9a03720f5c4ad0cb50376083865d01ba1e4a04dc18b041607ac15b82310a8e08bc3d181070cba0f2c00880170afe16144fd856b0f4201ec13e878f01360b6c18285c50c021e4204dc3390022005c03d809b07a6006c1b18f2b0476045c686895a83d71e8c083865d06f20dd40e78a6f041a07ac0f787a10f161e3c17e81810a8e153442a418b879e062c2d0832d0f461e943c6879f020e197c19a877f0e9e1d8c6f9879d041a1a4c34887a10b7e15342f68d4f055a1e3c3c185e3036a222c1f7830e841b15a4212418b83160cf42c5864d06aa1a0c3d1820d0f250d560c5837906ee0cf42c586470b76192c3d183670f19062e3d1810703161a1c34285bc865b0de41ba86a483171e8c083801d0022005c1e7801b0f261e341aa818b041a04c4341859f0f3e1e6c2c984d9166908363c6832d020e19741bc83cf06ea1e842df82a7086e167c10685430a8e15942af85ed1b92143a21bc2a70b7e041c32e8cc90f220b8c38383510f3a1c145aa87630f3e15342f6418b86e61e4c083837906ee192432285bb06ce1a0c25b84af0f421e1c3cc818b0f0a3ab421f879686ab1e8c0838355086e1e521b3c10707a60f2c00e8011002e006c34d879b0262175c3cf84950f2e164c2388b3086ab1e343c9832d020e0f3c00b80b707a60f2c00e8011003612d41aa869b0f3604c42cf879f1992164c3c88b3505c61344541836716610d56083865d06e60dd434187a10b7e0a9c1aa87050ec618942f644b594262bc41ba8bef15d910de1b9801700360dd41db83b9086e089403b84b7095e03ba21bc37306ea1a6c2b683b688670a3c14a823486db12d41b6844d0896213a1b6c7b306da1ed204ec4330f6202743d744338866027422288408867211c225883e81d70f4c1bb83cf06ea10cc21b80eb099110f62e585bf10150276220843d0f65026e1e580110136027479545bd803a004400b801b02e903763d08791054e17b419582e301b905d60ba879a8b171734083882a8ac7041c2fd8864884b0f2c212854583d61612287c547020e19741bc83750ade151427fc5890b550a1e3d086c90aae1d7c3bc8287043e016c3024287820e19741bc8375050e081410384ff0f1a1e7c3d28b570b12364a27fc37906ea0814103878d16b21e7a10fc2ab043d12ee2c9885e895b0bcc1718800891b0a8c246870508f212b440b821f843e2f0c3644479854611e2256c2a3050e081c07f82e3102912363b186df0d92087c103885a88f30cac17180fe8893151c083865d06f20dd45ab85890f0218fa21dc32b05c60d42212c37906e6245a1f7c33d10190e1e2678b9686db11242564367828618ca13ac5d104e9086e2ab821a86870f84719433b80a20db219bc66b12dd0cc6015837e85db096c68b42e985822e9201cc25100710a7e15d86c6853b102c25d405987ee0162083c611020d09ce1f08478843b0fbc5ed4203879a356a0ecc28f1d4d074e27686fe831317841c3413186f20dd42b14111860a045c30e4107952219b40888a910bf604c40c4833d020e074c3fe836906d60b6c1468299056e0abc495880b04060764139805b0fea226c12f80ca84070de41ba85471032150c42d41d382620444548810706d2074c02d889b1b32032a0e9c13102222a442fd8189067a041c1b582af1016172c1ba837916b2216c15b892b040e0ae43da881905320da416d8489003608740e987f51c060c143e788170c02383c37386f90dfa1f5c44d80ad1ab907660988111152217ec0c4833d020e0dac157880b05721ed415b892b0532) (q (ReplayFast.packedGroup 6 0x32dc5114097803a026c1e98377062a025c0a38d4b17a903ae00e83d30796046c24e8a88814301cc04d801d079616140db8257019501ce00b809b03aa01ca04ec7cf0f4e11343e34073803a0f4c1e5849506da00742b1837306ea2024039809d0bde0eda04ec01d05760fbc1b183cb14da159c2bf40738ac6026c1e9801b01860d7c0d5819f0226241411f885d08961e9a036c567002d0076075801d00da01cc1b38a9080e70074075801701362024039862f013901b60368319013606ac6b8836880db00741b9837700da2d7c530406d802e026c1b9837502ea0074075809c803b35c400e8ccb00da0c6c5e48a91003a332c07582af11b501b600b80eb003a01b400d81e900220d545e583cb01420f4c46d8a9101ea0b7c3038621022e08fc48287a7089a1f3a07ac01d179603ac46d8a9106f20ddc316406d892201b404d401d81360074248806d835a35c427e401d802e07a41b98375040a01b400e860706121f1c3df87c30f4e17440fe829b1ce21bbc350880900b603d422087b9045a1f2200ec06d003a083454886230c42086e52f8a83024e2a22106c017040a03ac1e788db0b4e17cc2b0859d151d01b610280eb041a35c45df401d840a026c1e9801b022e044c30381a1041a007411d830d04ae03ac00b809b019601d42bc88db152201b431780ce80db195c3df87cf0f761f343de8d4f1786086a00ec3d30036026c08981a10796004405083d30036044c04d801d00da031a106c5d31891081604d83d3003606dc3468205022e0c1c1b44205813606dc34682050c7213f2102c09b036e1a34102801d1905081618b836883fb0bc416e87c081d7005c04d837306ea03ac03a83b883d3026c0eac37306ea05d603983b881d705d41bc801d06ee03ac28c8579141d03ae0f4860305be0f2c1bc83cf03aa354c63d80eb0f9a2a0c544812f04ae271a075c09b063e025c330814f035610941c380ea83d3180c16f817514ce29ca0bac01701360dcc1ba83bb124605d430182df189219f4256865714fe075404d86290c6a354c54881e90f9a2acc54c8bcd025a274c0618a7083d3026c04b8661029e06ac1c341d7803a283a09cc1391dad05b61e98377079e0dd40b641b1851a0a4478f4131844a15d207fc09b0fd6162a06ec5bf054e16e42f6406d815a090200bc017106601b440e867b152203746b8869681bb01b400b8833103a19ec54883cb06f20ddc06e883b0d3615fc10685d50fc62ebc151881305c610ec381872513be186c417846f0d990376036881d002e20cc33d80ea80db005c419806d01ba01b441e8017106619a4075cd711521037634089251522174c33b883880db005c41980dd00da1fe407583cb152a08ec2c240eb9076041c342833d01d6026a036c83b020e0374342833d002e20cc04d806d01d7270c227406d9076041c06e8685002e20cc1af844f01fe20ec08380dd0d0a20e400b83cb067a20cc1e9837501e22f8407180eb105e125403587e3120211c44028205164a32b40eb821f008601b207fc83b020e0374342801701fd03ae04d83cb00e206c462180cb04be161206ec01707a60f3c07584c31062037441b883d1066128c04d83cf0b3a164422284e90f5a06c458140dd81d60f2c07f80dd0ab615fa07fc4431065005e00b80ff107204c40f482a7055a0a8440e87ad100a1d24035882f01c610fc41841e9907220f43328a910556026c0f4881d036e1a3415b883b0b7e17fc2f6875f0ec21de439283350ff20ce41b182db0c2d07a641c883d0cca2a44155834b0d2609d43af87690e961a8c0fe827f1026181c0f482df100907a613f8813107a0f3c17787f1047615e42d087f9106a0cb40f4883685bf0de41bb843684ff0b7416f880504fe1fc20fec32f0cca0d42098c01701fe20e415581310cba19fc343883b103a16fc15385ed0ec21ba40fe82b1057a20143d682f31c1d0aae1bc83750a8e15345eb883683fb005c07f883901360de41e78375055601c40fe8bd7171e20dc105854d0b3e1fe42c98b3683fb005c07f883902621a1c40e82a70cfe20ec2df865d06f20ddc2a385ed0ed21a8c0fe8519175e10ec40941fd907216fc15385470bda1d9c3ac81fc855703fc41c801702621a1c40e82a70cfe20ec2df865d055620bc17c85470bda1d9c3ac81fd01fe20e400b81310cfe20ec2df8687103a0a9c32e85470bda1d84392837906ee17845d788130c020b8c30b42f9907616fc1e5837906e60dd45eb88370a9a17b43af87670e961cc417c88350bc2151429442f986ea0de45eb88371be62d4c3fc81cf1d310aae3d6844d107107f62a3856f09fe0cb2098c09b152219e440e81b7056e2ef207fc0ff107a1a0c08384ad107503fe00b82bf01fe20ec3448b7881ff005c09888370b22133c30881070cbe17fc106868f106a20742e3832f1b261df4391872516a6185c30a802d05f20f0200bc7e3002e20e40fe883b020e19743478683103a20f419780ff01ba20dc2c8854f0f02364a07fc017107207f441d81070d1e2074341883d065e17fc3f182a30cba0aac07f87010ef20cd431f87f90b22112441b42ab8fc607f441d80171072041c347881d0d0620f419782ab100a17c416d830485570a8c2e582f3176e03fa0fec0171072026c00e8689152212b441e866b103a06dc15d877b1212091a00bc7e30136007400885e90aae) (ReplayFast.packedGroup 6 0xd6409d8461143e388c394870d06fa104c64e849d0c5e13ea1acc02d031605f450f84d91c4639d4394850b0e1a0d6466b84fb069e0da4485815514210dde53f818b14290dd662c89ae86e726545108053817a014a1b6c3df05590d9e0c58a30866b062c4c142fb843e29f2137c2fb1c9d05d6088826f02ea0cd4104c3df04ae082219acaa5066a0cbe0518e1282eb0444137832f14d605d4727432f94d62a0418fc26d06e50bee6b688fe84df0f7c535825706da33fc12b826f05f60cbc1b3831f13290cbe197899085f7095c1ef8a6b00b603ec27480f31a0e16146208635050a0bec01b84cb06ce145424983bd0ee90bee1dc88d711ba236427d849105c6234c17d8a4284df095c5358d7504de0b441b9850b19850db653f836d14ee0d9e1ef836686db35d41b64373805a395c498434f95220d3c541436d87be28542e0898c86cf00dc653426f84de13ac26c8a57122626c2137c02d1d821ca4386826e86b318e412f862b00423b0a1aac4eb09b22c5a1a8c3fb05560caa196c3fb055e0caa137c37f04db142c4974213944e09bc5254111842629ac196811104da0d4468c89d286a3084c1968111139509b64e2826d12e10d2e27e886c8223044419cca851a322a3219acd1915790cbe4898a1a822329ac0888a7f04da2652088ca6b07c61a74394873309c629cc13689a10a360442196c9f1165e03d458e421395120f8c7478a72828f29ac1098e5b028e25d2109cd7512f1051e39586ab06f6010c0138213028d0cae1fd8b8105110c9670d8aca863f244c510431b87f60aaa18cc4d317e90c5e1fd895e862b0f64187ccaf04810c36241857e83a70f5c0e9838c809b16840568f2880230044026430980223732034c01100d10c160088c9e85ff004446240ed802203b217cc0110dc50bce0088ad685e3004460f42e380221b1216fc0111df90b760088d3885a300446a142c98022378a157c0111b390ab60088d868557004462942a780222df2151c011181d0a860088b5c851300441ea41dd8022077200fc011003d09fe328860e84eb192427b4241802209546ac83ff183e09ac164824304820b440e6820f0b76168c231809c848f004402583ff183e09ac63a8c77048e08fe107859e8477094468a422f8c720892116cb0515fd08961f182250492249c6dc42259d8e1ca476084cf06b103fe0688df0812b00441ee8c1f01fe14442d88533012a142210fc0111dd90836286824b04f9082e0168f0a8413169c2c2862f15210816677872683fb35b471a41eb890e1c9a0f4c21d1521075e2318bd482ff12c412240b580220f6c60f818b08ba117c6a28b5a80a700446fb83ff186e012c0178cdb00a62e34776817f051e02d40c58eea83ab1154268847c8163105c26e87348157004401a8c891bca071c6ee80b101562b5c00f860d0363103c6f8418b80220f8460f83ff1dda03fc28885331236335c43e859c82eb210c393405f810e009402183e306e21ca4393872b0d761c5c3558b6b1aae390c6d4805f04120ccc06d821705121bdc36787510a6214043798dbd08ae057a0b6c8431dc9051e013805b0e521c9c386871706fe15cc72141199dba36a208bc2571df5044612b8c3f08260f84265858702363b32083ce3f190e34a2066c0cd1c6903fe00883ff07ba38c467040f584ae32a2075c61f19b102ce06080b281bb18bc1ac8249127236e206cc15907e6049469640bf817e0b62054ca89082e2a12050c2ff05f6227a04ec0111bc1026e4ae8bb90711024e039811d159d01ce6008a5a80db0ec45a7401d96660864586401b825621aa00bc15701510046501801d079615fc1bc801b0bc20ddc0368baf06e602742a3801d0022162c1ba801703d20ee42b585670aba016c34d89290126026c24680730fd1026e008865481270074050406d813a0074008858b00da1a4a00dc01d0022162c04e837906ee005c2b585670aba1a6c34981e91252024c2f1822f175e17f404d801b01ba20a43f487b51092205c42d82a301b211e419582071735037604e801d002e15ac2a380110b16197407587e10fbe0b8c06e40eb8b7e07cc2f1801d013a151c008858b0cba38543b087250c2e0b6c142409b86f20074008858b013a005c2b3869306ee024c2f181d68127007400b80110b1602742b3869306f20ddc0498519175d024e04d801d002e00442c5809d0ace1a6c26786930ad6142c1bb837514ce024c5ea86450c861ce420187290e1a0dfc0168a748137004400e81ea812700741e58585013a005c2b58a670022162c2b3869b0d26133c04d825f064a06b404980c701d6250c00e809d0a1600442c5837706ea2f54321873908061ca4386837f005a2712075c09b035a052408c84f6813b0dcc1ba83b7002d00461e5801d002202742f0857e813b00441b98377084501ce3d487e480230074008833d00e6027434382871252041c050c84b10c2111c3db409d80e60db400b8c55013501ce008801d0d0a041c42282bb067a026c07f8e4900e5006e00e801b10c1025e105859e80e71edc225885080230dcc1ba801700220eda00dc85710890046039809b003a158c347801703d206dc1e983cb0022006c2bf85850a3215741f780a1012e127404e80eb01ea3b5c08840f5813601cc0db801d09ee0f3c2ce83630362033c14780bd02da394c0a880f503161ffc23b87fa81eb))))) (q (q (q (ReplayFast.packedGroup 6 0x1941c9804e8107019402180030276022c1c98083026e347c0ba8a8f131e0fb453940838042285a032c0210086000c23083df05e2285a010c043000604ec73c83930086000c051804f0086000c09d8e790086000c09d8d1f01160e4c032802100cf29ac10d805280430194021800308c20f7c153804902760f8c12b8d1d0d2a304c0108ba102a2068405284970d7a1afc209870d0e360df4490842b163d01961978042809f04ec1ef8257009e04ec230825705e6304c0418400809f032404f4043815602e405e804304ba0f842e08a3a808702ac0a380bd006a028c68f8043038e32246f2810d05a6007c027827080870e4c0558147008602f401a81391a3e2e3412e8547038e311c6f28267021a007c0338065013630f415a8d008157010c2a38147017202f41c980bf07762e3468f81330156088a05fc147017e02f2021c147017a022c1c98107008502e608880bd07c63c4405c8a6b0d3a1c9c35d8cb3142d044605e8111017302f405c81078266347a05fc3db04b232fa05eca89017e02f40018107027a082c7838a6b12260f8c34e87290e1a38fc51b420b827a000c1f1820b0e8629ac34e87290e561c343558e3f1a522642105c13d00060f844c2826f054e093a09ec13d1226285209ec00307c628bc3a18a6b0d3a04f44c641078006022c1c980431e0e041a0b6cc0b1479041e10580bf817a02fc4898a16817f29cc08383e302da29ac34e872b0d5602fa127cd290d561cac71a8a3c820f000c0458393020e010a05ec08b072602f4535804305b2093c58582e785f62c72127c3e30d3a1ca438685a5049e2a0471f8aa4849f0f8c34e87290e1a01242d28f0f0006093c71f83e1054e2c7a127c0491e1e000c1f0824e85b302f4535804900063c3c1c9808b0086169454783db04e70a9c545424f95020a9c53e413d9ac629da05ec0030266349405e813d151105b60838002827b016c10540bd800602f4083c0370266347205ec3e10006348410589928007297c05e8037028e18ac541816d027a13a4001824e817b041c09e816d04e62e3405e8147142e0124787824f8b4a093a139c16d028e086c09e426f8b4a2902129c50d1ce9086e5428a73005a16942868a8f1cea086a083c16d027a041c0c38110849f2a3c10dc21f1515041e542898f020e29ca09ec13d02da061c1c9808b00a60f140a3413d82da061c1c9808b00a6086c5c6813d017a285a09ec16d030e0e4c04580531bbe04f4590421b84de05b653581470282051c1ef82571a3a003c6208adc828f02e4544413f81a23a2a061c13f1dad02e605c80c30b4a2a3c0a3824f142d051e06185a5151e297c0a38a850172386c53583db006a347c12e8527023604fc657834306b20b9c54540c38172051c01c8ddf154502e60a3808b072605b405c8a6b0086030c5428a1707b631bc12985c081870f8c34e872b0d5629cc05fcd29131d02e60b68147043602fc0618a85142e0f6c16c85a5017102fe5428a73131e285c1f680bf063d086e0b6814707c62a1452f8a8d142e115c05f821b04e502e605c8a8e84e700dc1ed851b072213746338db482db05b45358e1b14bd05b60b68cdf04e50d660f58e3484e701242d283e314e6297c4c78a8f004a08643a083810d4e056467e83fb151505b666f8187028e09cc1ac83e302d90d661f18db500be29dc07a8a7e84e726444ca898b08ae146c26e8e3d0e521ccc1394147828e2a220e4c31b07f6161c144831d0c6e118c0e481fe828f0e4c1ac808b008616941ac837314d60f8c34e81470e521ccc27183751e223b8c508437581160e4c1ac804306e629ac1f1869d1ac6051c4c0824f132d0dce544808b07260d640218a6b07c61a743948d630e1a38fc52e898d1c3600bc50a80bd07c2385c630436d8b4a2a3a1acc35915110d9e12b8adc86b33c3466f898e8697087c5994335843e2c7a18fc0bb151d082e5428f0d04162632088cb8d0222032217dce3f094a169471f8b2d19422cc2173c21d063618ea111c0c9171a08cc1f5888c840b054464a418b899e32020a3c2051cb5010e0218053028e0f8c53589f10d3a1c9c35d8cb31365051e546822b01922e32021ca6b05f6138c029818b0222051c021831f05ce346466680cb1c16088a18fca0b1a3225ea021ca6b05f6014c0c581110086396c393871717ce274217dc053022227c2111c4f71bf9062e0298111139e051c0c5822305cf08ec4be422394d6138c1fe83e31a323334209869d0e521ccc11189730427119c67c418b828e29ac0298111139e274c72d87290e66016c06584e307fa3334209818b025a11ec2298cf88317148402d89c901f6096c6b480f30695051e53580530222062c0a389ff045625da0a3c0530222274c1158146831735d44e5413d9aea2652088c0ab171902d623080b480a7014c4e340b5827a0e82029c11102ea0db417d8a6b00a602d453582e703162ae205ac2e71541014e1b682fb14d60c7c10983351442014c05a433594d60bec1b6831f0426062e0c5851b1a323b840648c3f09262e52109c213149a2d0c64b837484270cd464b818b131200bc3158a43174e084a19ac18b14950c7e53f836709d20c7c1ac8d1906690d66215803701e6389c38e872108a2104c28d8950863f062c51942fb94d60d6418f80491e1e0bea1acca6b06ee0db41ac8d7506e50d6601683df0316) (ReplayFast.packedGroup 6 0x95410d858308d211ac5ea421b826a0e82107cbd5125d082e1ff8151015a31fc25542079df235dc52d41e98186032470b40db80660f6406d41d39cc616d423685b30a51063e3788de48317180c33f863a82eb148c4e0842082db19fc6c541199a8e0a22081c8910aa2224a05ec40f01a9026e1f082f107fe09ac05d8c73048237a400a820f0b6616bc2368c75097a168a033c36d1519013e2d38a908007000c010804e80bf0f7477d83ff18320bc2027ca8500be013c04d870d0662142c35888df0492341c033409b87c61aa438c87290232238a02fc05f131d019e0818b1d0206013c05e8067013504f63b784c68207040c7868a888207013c02f83e31c76269205ec09b017a013c5318dd5000502f604d8a890006013c02f81251e1a37544c5409b817a026c78b804e817b013c6d186b30d561abc38b805f0eca00ac1f183970eda264a04dc99100bf000c02f822b1519017e2d2805e810704ac55a405f80be020c547800307b2346466685270062013c09e809b19ae37ec5418a91017a048c52f8bef04e502f62bf849309162a342f584e71205026e09e8a83009e026c0978a888137000c666810307b2149c027857f0bba18ec10e8d2f0492024435880bd1515020e00183d9199a149c0418a8f142e0c3417840838006020c11d8a408107000c666841307b2149c02783e301062a0c04d8a6b181a28ec2bf812f09ba184423f409b999a104c1ec85270afe184404d8a888107000c02783e30106303450b4169884217742bf413d85da000a041c3d90a4e096c2c38611199a00c4657841314d6026c50e8421080e0bc2033c12f1525017e001822b0106019c001804f164604f402f8a36827b0f7460682f1043e29ac22f845d08c22c7c6f88acb09b2388c66b8169023a0554397834f0da9020e0338a8d009e089431781f080cf2a140338a8d151e2a240f88003009e19040978a8304b608746b480831515019e09e8a6b00ce2a3a09ec16d02ea04f451b4175809e000c6ed8ce3147505b6552804f1bb62ad20b4c25b1c99057e12d8d68828f372c314832c827b338c00141378b4a27d2010c2511a5d000e0018021138d036e06d8246822309546f4410787ba18bc66a84f30a4614541c28dce81b70f6412a830e817f39d44de40bd87c61af438c8729073d029e2d48a3480430084539405382c61dca010c39300a600841f182191a521a9c355872b0806016c2a383bd0e2e36a41cc852b0a8e08cc1c485490baa239c22288d480a70f8c010802900a6360c05385a51c7a2fbc39487270d621aec38b8ef916d6355c6c8892101b60ccc29780b984c61b440af40a787c6008401480531b0629ac1b6898f00cf344450b40539512019c0108029014e02e453585a915223bec124805281730f642a385a9152218bc66a84f30a46145461c8495016b10646a286430d221a5c1b085f8814f0db40104067804216a42d280290726029c71f87150d721b0c541822f00cd029e54880a7163a1ca45ff8efa81571cac134406785ce019a053cb1d15222c8c1ee82690c5e371458f409b82563192041c4a50a160cc2033c0210a8e0e4c03382490136020c4d5898507fe09ac11f8c7281370f8c010824b15060924014800314d6026c6c18b1d147609ac2868de9012608e204dcb311bb62c8a041c0831a2228ec51b8e3f0a1a1c3c11c872b024a16a471a8a2502da2a42041ca4116622c8c6898e3f0e3e2cd2033c3e30052023c5fa86b30e1e38fc4d08b1d146e138c2688a6b1a262c7a032c0b5159501261ec85828043013c539802100922a240158f0a80930f8c11286390c5e2a0c548824b09ce2fda010c003138e00845478a7306720124546851b0b4e2a444c78e2f0492092c6b48a8280bb146c2d38cd71521014e1f187ee8093000c4f68b0700520ce44d08be902d238bc6b98a6b163e247c0468c5117fa298a010c00307c6013c01080491642014c04a8b1c80a72c1c01484dd17ea100c124891f0e521ac41358ef91bd22b2a024c3ff14e600a4029805d00ca087c67c8b3308be11740248d450492092c7268a8280cb00cc1da806480bb025410f84be80a729cc01483e30726014c0198d19165e13745fa824904960c545414053951a00a41f1805d134a13740298bf48043013c01083e3072628dc5178a3f0052014c717804917ea261451e84e709ba00cc1da8a9103a628ea032c3d707fe0e341c7841b0a2634c2024c3e30631010e35786f50e890086010804316422fbc77f8b3280870084001804300ca34645838bef00522c7c024831680cb008400189ed17de0f5c156800313a1010e010804f0086017e5f783348087017c01480530fe6010a02fc99f00a6029a021cbef008501760118d731862014e1248ca8809f000c4e340498492310448f40218672012401089a51342267c4d48ca90052092470e402180420126024858907c6014c011804f0236318c69e8c4f1a5a1abc35982070d761c5c3558b771b52017419980db0551013e02980230006028c062858907c6017c58e8b2f19520924027405f9c7a3bdc1f187270e56017c35d86ab0d81014e2c4800307c60e4c029818713c627c402f84031c6a13840f489f2809f30c40c78bf50d62062c5354043862e269a010c9710007010c0018021009e359c50b404f8086000c09d808b0726020c68f804f0e86019a027c0430006)) (q (ReplayFast.packedGroup 6 0xa9c084ca2f04a628f2053c2d3000200bc5cc80a70c56087c08481170271047e1a78369023d04e621c8ad3166607ac541411782120b4c05384390002087c017862b01220f846428453022d047e27d890a822f0fa4541811715a22c340a9811f1c7e1c2c35d8b651b81045e71187290e4e1c3471f8ac3023e121a084c03b05a6029c000821f01222e640848b0109a62e64017843914b6087c5808ed91a9a121a084cae51e3a2bc2053c09105a62e6405380bf94fe00b476240a7814e024405f83e9021213a409c8b0a8213386c7108e8d158502fe04880a700020b4c1f08c8508a602d41538a83017e2cb41298b0a817f38840968d54814f0fa404882d3173200ec0538a7f1d1e2bf2053c09105a600041f08c8508a600ec0538a5b15de2b9401687770161029e048800107c200ec1538aef15ca0644578409185a6000405380911435029e169800107c232145cc80a70a0a2c842d481171521029e01d82d30002029c04880bf064a2c7205fc00100760b4c04880a707c232141fb83e1054e307405f87270d761bd458f83e908a6055c6488dd2817f38f458e4091805e0dd404840a7805e029c1ba8aea814f2bac048c3e1190a2e640288e250762101c1738c4c80030b4c5cc803b000210e40488109017e28ac0538a2916da1ac43948e23043e294a053ca25023a08e413e850d014d02fe084809105a600045cc83f700760b444db89bf0a1a00b405f89b482130424048c001043e083404882d3000210e401d824f04960ce45cc84391e4a0fa44788db11c462cca125c3dd0b2e0fa412582ad02a604746d8827d06aa23da156c3e9158a2b2409481571b62388a127c20d01220b4c0008439173200ec52d8af307ba165c1258ae915ce048c64c8da2849700ac1f4850d055a3bec3178f12841b000410f809105a6000421c8b99007605f44ee820d14fe282c792802d09b2031c44484fb127239d2106c03b012227740c989e283d7388c08f81ea832700b42868e7513e50246000821f05a600041c3837d06f20fa421c8b1f15963c24711811d1b61000600080910326083475d8a3a841b00044d94193807629aa0c8c02d06e504261bc8a3681230b4c048800106ee28da048c00100760bb44dd8a2d146229245258029008f0f946c1400185a62e641c081090002011c0c98191165e0fa40488eaf1c9e092439486b11b462db408d8ac71b5e0a9a0c9c4e317ba391c4e2404785a62e6418b8b2f05a62e641c08109062e0e3c60e88f70e521ac43868da31c7e30ea000c10907020fa41698b99008e00040c8819314fe2cec1258eae83270e44728419193ce024450340019732138c5ee80011c8e29fa000ce210e4e1aec394870d0e6638fc722841713ca0004096875509ca098462589ea808f04241c082d31732162418b838f041a29fc5a38b3b04961b0c0ab84d911f604a435a86d3049e06440c985ab069a0a940238756841b0e443948e23152e2c54094820c87231ac43868da31c7e04a4589438f93ce281c5028253805a094a18bc1090702138c5ee8e4713d2055c18b410986f22c741c08379070e0fa40848d82870f0de44e5438180760df45778e471d46276a1bec03b15d60de61698b9900760ec402c80c7194a2dcc646437780660dd61d886ea81571c3c055417587ee0f64712817518090dce38f8cb8865f0f6408c8c04863f138c09083c0830b342473a414387b2356209cc02d12d232e205ac02f027102462748bf88077337c05a82d301222e641fb803b03e228fa05ac2d301222e6402880b5063e050c0c2832f06730f742cb432f83e22c820c2c32f028718e40a18bfd0872335c279835f12a61a5c34d852911ce192c072818503790c7e16983f7012200ec1f48b99016a0c7c19781f114fe041c46f86b10e5234dc10f8dd716990cbe0f889d2807700ec151431f93da087c48f8b1f09520fc404742ad86723412048ca1701220c7c169832f05590d0e5698b33024a32646d2432f97323a8c597802b14f632e438781f10e5609cc1348b2c861f2bdc14b42ad863e024405a8b1d055a2c1c0148bf31df22b2a156cb1d1c7a1c9c0888cf10d7609840a88dd2828f09840884091863e0b4c5cc80b501220ab41974091973202441f483f71d460cd446f86af0d661ac435d870f0e520c3c69b8dd70d3e2fdc5a38b4b0a16133c625864904c216746e9853b028d0c3e0158cb91615024648f8090855b28ec156830f14fd0ab6156810714290ab650a82ad14310ce61258a9a866b041c585432f863e02d448f8a3701232c745f9808f012200a40978b10865b39144f8431f816a27b44f189b91c8e27c218bc9e7196e26da18ac2491882041a0a3c1510eba3ca40a3430f820e2faa05ac2ed016a0c362828eda816b0bb400180331a3202d417dca910b522ca2083c24b150502d666b810709e618bc29180b50b1d0bb61ec82d3076201447128c05189a148c6a442e780b208c65cf8dab04620a3c21a42d980062732169c003150d049e093835884fb335c77d850b049209f2156c12f0559080e1fd820305110ad61828296855b143413e42a986be13d2139c6311bd909be12d8e6484c70f7423082f084b3115c058421d84aa370c10e424f89b62eca123c6430d2109061f08257047f0c6c5ea8582847709ac69180ba845f097c620422582ae2f1a080c4330201088e0b8875a843b) (q (ReplayFast.packedGroup 6 0x2b8a021c03b07ee010c030c5370b3a2f3c1ee8289116e0b22021c03b012a0fdc1ee80b906960a2410f845f08ba018402140b9804a087c058cab9031a28f204ac03b01260254055c31500870864021893903e1011e1248107008e2c8204ac3dd05e2117422f80950112029e6a28b2081130fdc0444093862a0fdc0128c310d661c3c1bf850b0113346c67040618492041c58f80479a8a3932021c6d719d500ee000803b131a00ec53d803b138a00ec0018a79007600040238043018a01841f284d11c6a35ec39487270d621aec631811b025e2a0c1f2802317ea09242508b07145e2b941ec8d271c3e3814078820480c32c345838a2f07b238f415387291e022b0a021c03b014e00045f18c6b07ee00741358d950086032a023c023007639ac01180471c8a28ba023c00118d62c32021c0551852339c0a88089159100fe01e88670aa633aa01dc0010076269401d8043007e011c10c8061012600f46758b1d03e2050c19a4093807e011c03083e500760b4c1fb8a3b163a33e4229826909a61c9c37a809281230f945ec840280c302ac65e4047808600ec1698047007628ec169803b17c62cba01fc04300760b4c01f803d008e1d0435386bb1de209845968c4b03e1011e0238b2f0e122c72023cb2f185a0984058403f80762cb40488a3a807700044c7803f008600042c480470a8e08640628233142e0fa401e8d3d1af600ec67581f100c2041c23a86311129029670284f4808f010c01f802905a602941f284d1151a30b41308047017235f461740b98052100c5fa8729020e1ac45158ef9043a2892052c4dd014902c677889d909a9029601f804305a61624052818701621c2405c8061146d02e60c3858900c22fac3b58107024a28f46288a248163061c2c48061147d0296021803f05a6029438480b115d631c451b40b18ed604ac53540a595e6010c01f80291aee1ac43948e3d147d018601483e9007a258447b87290e4e1cac35886bb0d563be40528b7719a2035c19982150171010633688c8807f010c00080b1007e13441f2802917ea100c12481070e521ac41358de91df2266201fc0b108aa13441f282d30002162406d80cd043200ec201803f008208cc39586ab00c209ac0518d951852032c0d0819f12222454152826481b70f9402a83f70a6e16741d6863d0852363420140cd85a6010c058800104d6365461480cb02c613441f284030e523c0456940b185a6000406680b105a6010c0008c6b04d600046ca8c29185a032c0a88163003a022456f40b185a6000405880cd98d6269a058c4dd016102260928457011102c6021854705a60004119826b04323654614816f019606840ca816311da04945684043808627c2048c00118d60b4a021c04305a60244053c3e509a238d439386f508aa024e1358d95041630a2048c04305a6000463589f280870b4c04989b90086029c0128e450121029e38489f4808726cc10c802507d200f4668803b03e21a9c02189f2812700044b8409193760fa401e809113fa024c4ff8c2d04c23ba2049c03d0e8216a43538a010d760a0c6254091807a0fa401d89ff185a09840fe8b76810f086401283e91c5a3342039c0031345006e01e801a80db00f401d405382b213446b5400986de009401e808709a238d46b587290e56056c0ae870d0d5637641bf8cd1082a085c10a81d10011010e35d8c9b189500ee066874080030004489803b0002000c58489e300862b0c0298b0700da087c5868d1115ca04746dd8e2280db2c1c0158ac31616049412c405387fe0242021c3ff00a6098c1978ae516163aec583403b8002244c01d804300da01cc0538b990052024c2868ad3023a2db427486b107821ca45978e230695024e0c382391cea024c08e821f15a1029e03680730002010c01d83ff01222e64590802907fe029c2d48e831521029e0488b1f159635941344073800201cc6898a6a80e701cc0008043173234445788f1d15e501ce021800100e6344c1bb8aea812333e4282817480e701cc02180011a222bbc1868aea80e701b4021803b000211bc0148d0f0182296c1038aeb00e622b422b86b507b238945c18c8a80db010c5cc803b012201b4058821f13e200b40c384e3014e38fc3888b8309be275a058c06d0122010c5cc819313a5029e17583c080db010c036837713d901b6000804317320ffc03689ec8123000468889dc80db0f6471283b119f201b402c84070461010e01d80030086024416c80a7043e29ac0168b250126138c1e040a78002010c53582d9012200ec0018acd01622db404a86b30e7e2ca2048c00301220002021cd11000100ee0008507008600b401d800104c6036c0848b99009627d45978b3309c635dc1f280a6821300b465c87150e1e1ae43958e951aee3a2206dc0430076000413180b18006012c5928b271d2202c45928db313dd010e00085070076000402583ff01b60cbc1318b1f163a27b41f284d908aa04ac01480430119036e0018091812202d65948d19163502c626c80a788aa010a048c54701b62c6a01dc00100a629aa000c2d3173200ec04880a70002087c5158109147d0006053809105a600041f08c8508a62e6401d8a2b022e29fc528802d016a28a409080b0816b2e6453f802d07c2321422980b5148a04b405841178076000404880a71456045c5178a3b144a00b418f411787c2) (ReplayFast.packedGroup 6 0x4b403c40d7822e0fdc090800102c6035c0c8818b029a063400086890042036e20f80da83231a041b08e370469062e06b8d0b0866058c08b83f7024200040e781c30cfe1a2471b8f2300420efc04a8139098222ea06bc1170242035c0c5814c831b03340e0418b8c520fdc0008d7919ca33e420f83bf015222d206bc163022e048400080d7038606065e5817584a207e206bc11702420004344802102b2035c09c41638cba04841fb8001039e033c0a7888102ea342c04b82bf05620adc442887310ee15440c082ef02c505d6440816f90de154c546416384a221c20aec09d046d056e48684f705fe1924036400f80b2003a0acc3bf10f1050e34b869b0c96316a09ccbcd13a50486090811700020424018812d844e048e5e480b882430424000811d806233b208cc001006202e208bc001021f09442c0410b87ee027474240ad89ee243432480ad00d90426000810599c60312081c10312d619e44a041038ce619c4336893e81eb24dc49a844b11b103c62328e9281d3015c27a40e59162199445940db877e186206bc1030aae154c46640cd8216379205dc69b0c86336205cc1c704a207fa058cb2f13ea2c841a18a3e81570a5c1df8058812f10cc04b8234814f0fdc04e865300d902761a483450b41025e5b1809681370944000409590e6220443b85cf053609dc37686e90e621d845a988830a7a301c4428679058901ce672811280db0fdc2ce839b0999017e1df83a680a731f44ea4049932a0d1c6318a3f058e1aba021c04304722a9a021ca0d14022824108897e8077251424c83370cda251a00ec01d09ae13445a082391411007600e8a0504722cf200ec4e11575003e7308ce9189900265a4822c8003000c543803b001208bc01d8009003a00041f08c851cb2117c1f0825702fe399c00780c90282347200ec03b0476002653980430076002412f801d00a6357c00182fa8087002400e80490076097c021805387c20fec1448463047d012601d825f07c20fec2478582808700ec1f0801d07f60a2418d800904be00042c28637065614ec2ce84b9004b0efc1d2401d8002263c001801d1552007401d800904be0f8400180251952160c2858b2704222a72012c01d0076002412f8001004a00dc04d81e8804b0074012800300bd007601d80091abe0f84642801d07ee14dc60c401d952216a45464009803a00240008072801300ec00483e107f60a242318241007600241f083fb0512118c18d8043003a000c0298d4504ae0122029ca39004a2ca40c68b1a8013010c00e800300a62c9401d80f5000600ec0368b2700122c6a036ca47149e09b41084053964a2c9c51c806d16510026029800880bf2c945948b1b06e62c9a00ec03b00be0fdc00e8257091e012200ec001008600744d289a11c8e261202fc03b0086027404a805f006e00740008d1d0236029c4d68987152e0d644cd40a7934a26644c28127134d02561f08c8507ee14dc04a859d002a2d84615409d808600ec000809d00be018612b806080bf0074000805f134902761f08c8508d211ac107405f934226a40c889a6803b00ec1f08c85003a0c6c12b805e811305c432984c680bf080c044401d800200ec04e806f006e0f84642801d00860fdc05380ab04ae337468e8e7b02fe06ac0d682af178a0054236840b075a02c434c85e900be0f84642825702fe0fdc00a8e7b055e11b420583ad0a56029c2858025017215643a986ad19a2285a05cc06f151902c62cc8b61048502ae0648c60814f30fc4a4891a813b007401d83e1190a027404a801506cd027600e803b07c232140e9892e812b0fdc29b859d075a18245a240898b062f1473d406191d6132c09980c880bf08645464043817600ea00ec03b07c2018400e85db16fd007600e803b07c232141fb846900c2017c021811b08ce00046728503179e167404e80890af21a040c58c11013e002c06480e5050a2d440de810f01d22a0a044c3e116fd007601d83e1190a11ac234806117aa142c02f804308ce1d0c04485db0b0a092400e8a9f150604b45754089807600041f08c8508d611a40308bd500be2ec46724061925e00ea02fc3f707c20464497404387ee00ec1f08c8508d211ac2338105000202242c18e7b0a162f542ed861119ca140c2cf82611762017c021806113b228ea044c2570075018638982190e260fac51f80091665007601287130432007473a8af280bf04642348ce517aa140c2cf826100be0fa401e8b770d7a1afc39986ab0e822d0c0ea8b3e80bf2924525872d03a9010e012837f0e222e0c30881d5016100fe6728c848077000c0218a79008627141fb803b00c2010c000898d008600ec01f8b0714fe02540f8403f8076010c21c805f14fe0f742cb8a83158628bc091803f198208e202fc21f07ee0f74044850b06621c5435c88df0492161402f853b18f5010e00080a7008625c2053c03b00860004053821f134d029e72583e50052041c18c40438086271a04accd70a461454023cc391db5010e01d80030086025402380a707ca009458d8ca904920c62053c3e5004a0f742cb810717ea133c26b80dd15210256021803b000602ac5944047808600ec001821f1555010e01d83f7012a010c030804681272b4c47a8a3e808f024c05584391db6117422f804708ba117c1f280251862029c5fa86af19ae135c35d8a5911ea)))) (q (q (ReplayFast.packedGroup 6 0x3e000800b04b60fdc00786270aee18c400e804386262e440fc8e37056e08d200ec0010016003c318818f001e002c31884f5003900ee1e68cf318d210441c183a6803b0004005825b001e18dc2bb863100760f8400e80cb01ca2a4201dcbbb17e207e200ec00b001e18c400e8bb500750076005800f07ee00041f08e370c6215dc1ec825b05b609bc13c8bd3171e00740e1811b182a0384021889d11923b54451401d80020f84082401189c20072007c0010016003c1818010803b135c59640118002002c12d8581001e07d40f282790a160f641f083cd00220074034c6430c9637c4674801f01a21034187401d8016000412d83cd07c20f642c0850b001e09e400886f117760c9c08d84f50a160072008c3f71c6e16840088ed109f22eec01dc0e1152100460088e070d2500465dd803b0022046c0f38327067e0a5c6fa8aad14ca26741088ae08083010c0f38a68801f0004005825b0b02142c1fb83d907c2003c0878d0b012e0ca419182bf057a046c00886f100d21a6c0d680da80231a4c04a400f8002002c12d858107ee0f6406b804101361fdc00880a106ba190c6f883bf001d0166442886f0aae2a32007cce900b2003c14b80fb01dd028614f84f906d612245c882b90b6e0624242401181360f8402080010016096c2c085250a160f6400884f706ba096c2c085250bf21a42008c0cb09f2233c008804300120124259409b87c20104000800b04b60ca4034cdd502910106000800b04b6035c2c0852507b20b6c020835706b60d7c2fa818f07ee38dc14b806903460a1c0744069877e026a008c0690021026e67483f7074e107c60a8ba501ea24644ac892d12aa255c32f8eca80830f641df800b0002096c19485810a4a0b6c1fb80410136322462285991b11026e0c386970d2606b42fc8299117e230445788a10b960d4a020c00b00020f841ec8040812b00ec021404189ea096c194811b0b02142c02040698cee19a446840499192155c4474041982a2e2405040118082232a005c001001609741f08c851a3e0044099804918d9004600080110a4a002c68f83e11af200fc0a54011925e002e1fb80950002149400580310136034c028806917821fdc0848e9b06ca00440da80310a4a034c5b381211b6d004600080510062149c03c81e11d1600440a68905083e03b44b14069812a002c04d8069019d034e4738051173a01e2034c0d301ee000401880510202078403b8c4d00d2103408e80d48203000429280511d360a04018810081a700040288e9b00620fdc2928d7900f208840f08123029a00fc0088ce5054215dc14b80d3021a09fa091c031037202741828e8a819f026c00080950a4e033c089c14f083e044a090c1e30af615e4123811980a200c400f81b11909026e00580950232026a05ec2dd017a321208cc00100a21494140828f03e6079416e81190002047617280d2823303542db8cb08137002c0008031013601c4080c2511889026e005810100a2000401880950a4a35e404d814d032a06b401f83cd0af6311403a82a1189a045c3ad8c08813700041fb8051013604641138075054232ac6268117081a057460480e71be2119c16a8114823300040188c44822f0144018807f189a07840768e8a821300c41b18c431cd904060008ce3018d01562928d7906a1014e34d82750d2501263068e6e8017000404a85250a4e35e41fb8053013601243fb8f2b029e05345e0810f032e06bc67280d71d420c2464482d7188a099c6f8800b150603bc61088cf00aa10b4262405580aa053c0d78b910202227c44e85c9152103be21780ee819b043c62240558356032a024c053000205340668001012a042416e852503de07b46bc8053029a339408d8527023a322416b82611be2166c02a839d07460e2402441099506025408483f7000235e42928053029a3394184809b0a4e04b4080c3bf11420bf445f401d803a0286081804280a70fdc00080950202000404d80950a4a014c5e081091506045c05088a50602225a08bc87310e20bf444340d7801a07da029c00107ee0254080809501ae3aa400081ef03da042404d8527023a2a0c09180cf0272070c0dc8053022e3222029c0531562039208bc6930b320efc1c440d78212000404d83f7012a040406b8a82821f342c15b8096820315dc43a40d785ea04b443b82ef10e503360868de4812b025402880010242033406b8bc9021d035e0188227056601e2066c119012b04041fb80011a16025c158811701ae23a45c58121012a053c0a680cd084e09446448d9b02860564072c0e50cf219ac468415981ae2a420a1c3f702da166475e409582020fdc0008d0b012e0ac406b8b8b0242073c04a81f1027104b644c8ea5113d048e43b888705ee21c208ecde50001040608b80d7000209444a581f881af000406b810100a2047415e822100ee31340718e0d1842040406b80010062047415e807700a2313470681230b02323c60481dc823b000408e8100822702a443d410181ae0fdc08082bd1a16025a080c0010202060408b41018002035c6bc8101029a043c3148d8f19ca07e42be8c848203000406b81010c52300c0ba41018242035c0808dcb0afe323c1ec812d02260efc0098c09189904b634d81bf02860ba457b4113833a044c48281588203033c0a78881020205ba06bc1210002045c06b803100a2) (q (ReplayFast.packedGroup 6 0x37c2c0831d00e6010201dc0010016096c007801103f60fdc028826f052e00ec0718c1a807700040078cd30022002c12d841f03f609bc14b802502be004c27c874700220004005825b1af210bc02f40138002003c005825b002207ec0af8cd31af2004c20f8095007601540298b67052e05ac02b80d100bd014e1fb865302e200d42dd842d1d7100d631382cd01e1004e000800b001e004412d81fb02be0fdc009805306ae2d9c74584f5006a014401881df062203b418283a700ea06ea02cc8c910da113446140538002002c008815f09ea014a02ac27b0c6e179a029c0011af2002c00780110026014c12d813500aa09ec0ef8ce505be0b2c0b2811480ab04d4018825b03fe0ca419080190c6e0b2c03981611d15014e01280130002003c01883f700a2334c01a81df003e039c1d38077083e1d1a01ac001001e00c400880b8804b003c0008031001600440af8bbb0171004e000800f0062002c6118011802602440088001001e004c005825b1c0a0fdc0128035044e00763fb836a8013007400440438086292c57c815315b1010e1128a2d02aa289a012c00b0026003c01a800103c20094000825b008500d6000800b04b6003c00980111c0a2e2401a404989f203f43a3403f81a2238201ac0011af21494018803f049a096c70284f900a2334c01a81e5017a03b420f82f90e8d004600980910021009631381188023002c00980250002096c0088584804b0004005825b0026381427a8024808707bc0f08323190a183408c403584b63112012c00b0026000412d85850c4e38140078c150a4a00942fa8c0d013235e401f850b19a62a440708c85023218f4378845303ca0c8408d8034804b2e2401d4013800214941fb800f0062002c1e68577004a004c021890d09fa192471b80490bf2014c3fb86e1022e071c0ad4049804a003c009800100160f342bb8031008613f4324852504b60a3c145827906ba014c06982c1022e01b40568058808714941fb80510062096c6bc8273171200ec02187f700d606dc0d1807b00f201b41508e8b0c9e03fa021c0510062010c0f782a106460ca40d48199035a01ec03680a7027e2eba021c0510062010c03e8079014e06745b3806d095e2bda021c051006206b40d981a106520c9c03f806d05ba2ebc05384af01a20c3a01dc22704f20d6c07c82c28027003c01285770002149400583f70076004c2fc80430fee305c1b54043800215dc1f083cd0a4a334c12d8d79009201540f7804280ab0fdc028803100f203f4026c43118b901261f083cd07ee0004063804d0c9e37c42168af702ee1312021c3290646107c76481491e52371c5d7403b879a0fdc139822300862e243278df1085a2bdc2628b67009205ac745829706b60b0a012c00b004a00ec15484f6807700042928097001e17e41fb80250fee00c42bb83cd19a601541b5869100d2190c01d40558002149404b800b001e17e4012857719a60d7c60a805480d703dc0358db716cd01561af8054812f0094000800f19a6002c15d835d06b6305427c857700ab2a4420f80a912ca259a012c001001e00c42bb83cd0a4a334c00985f9004a13d434980690c86192c01dc41f003207146f88d35052d00960008525002617e42bb869b182a040c548401380160004126800f8002002c12d80130b0601540008d790016096c009800f004a00ec02fc5810c6e243a01dc25b07ee10b457b82350075015600980010016096c13c8d9b07b2003c6bc83f70b0218dc31385bb085a017a009c001001e01540008527004a003c1fb857700261fdc04d80970139026e005802506b60d7427e401387ee00042bb83cd0a4e00940078013012e026c04ecce900bd026e04e86530999025e1fb80010a4e12bc216809b0b4237c419f80f0802700040058dd50002002c12d82790aee004c19483e10291004e00585770002096c13c832906460f342928527004a003c6bc83f704e604d40d4819917120efc161841f012e13346268baf0026104204bc3f7095e039c2ce83a305410096000800b04b600942c18025001e024602a800081130adc13740599cbe05ea012c3e10112032c000800b04b600940af8095001e0f346bc83f70b0218dc31385bb085a2bdc262809d0122025c14b817300b1024600783f70002002c012825b0b0218dc6bc86270b7610b41ec8090813710c40554095977623a40fc40898002002c012800f07b20f3412d8d7907ee160431b86270b7610b457b84c5011205ac14b809184f2366c02f40598c3a052402c404984f207940fa82b4804b002c000800f0086193c6f8842d07ee0f6464485990049010e1e683f7098610b45604011860e3792007c0110002002c12d800f1c0a0fdc02485870c4e010a024c0010016004412d83f70092060c18980cc80930004005800f04b61612020c61d10fd004600880010016096c00780a4806b00d47848091163d00d611c89c68023003c000800b04b6160c000800b002200d467181e880230004005825b001e01240088e050a4e142c02040498002375400540118002002c12d800f0b060004005825b001e381404a8ce30002060c293825b03d200445dd8bd11889004606280e51b16342c058801100910256000800b0a4e338c00080951de603141df88bf117219d4457409581922e340a4861d110e21fc33a8876803b13ac58284d715f5) (ReplayFast.packedGroup 6 0x1c3c395840309a62a2a013c62f07ba009c497850b06fe1c3c3958403099e3c1424a40259d8e008e09486391505006e01f8a90802b00045478019003a00340278001004200544e34019804a003400e8031004603240a280010032006c07d8a6b006e0da41a78868806f250c2098e2b1bb100c622d8001028213bc6198d0d082600645488dd90e1e3ad2012c001151e0074001800d1caa27bc4f0804e80470b8c00e402187ce0f9459a401d9512000400680271ce6369a00ac62f01ba133c2018deb17ed00461fa83e1055624bc0eb82f2801b263c5428001002a0034169801100cd00360068e13002900360008a17001a00544e3801d0032017c011826909a61ca43938bf50d621aec1248c6318ae23d467b811b02a200841308d2b1741007602e8a8e801b0054001800d1caa0072006c00d150d007659585a51651005600a8a8880272e8c1d3400d875e0f5c1fa801305560e34479800d003a147a00ac98f05a62a1400a800100ce11bc1d78b4f07b2116428d8405008e15fa00dc0f314d50056000801b002a0324714401b942e005401b806f01862a0c00d8021024e017c12b80528043009456a401b80c2005600080150032006c01080231e32081a010c9b913ae35bc4ee401b938e006400a801b1af628aa00dc9c7002a006c02a80231bce2bc200dc019002a006c5354015800200544e3801900423c6c5124021802a0084018851b08b20f642378a8b07ea33e42318168806300544e38019007200c459b8087161d00c60258125004b16945694021804211542688025148228944b681250d5e1ad435d8b830b4a024c63c847a804b008c01e80d914bd008600c89b91dce275a00ac001002900661f48030802b0f647818a8b09a2115400a802108b200642098a83138e04bc0128b84802b0f6402b80591506095400a405988aa13441f28023025e1cdc308858504923c9a02bc13713ed0056167821b19e209141e8829d002a14b202ac3f50425014e01b8caf07b60fd467c82ab08c605fc0e685ba80973c64631401984aa044416782450032072c0e682711ca60a2c1a2830b1d420f3431b8eab0b0d00d61d88051184e0eac24f805680630f9c520400b807e337c54880010016012c169400b8002002c689805307ea00c44e382d1006a0f9c2d28b211c762cba01ac0351645014e0018a3913de2c6c1f4802b13c201a2026c003155d00c61fa84f1076612040188caa8093142c2bf4031886210b429a8539184203ac769400f8a320162005ccdf000200c4024804d001e007c00589d4809b012416c404b801e002c00f4049806200cc68c800100962a44279862f0092106420d8cd7070a149c28a8d4518721cf415180530802002c007404b80623464000801f0e720134042836d166e2cbc59484d30095002e28283d91a3213cc3178d0d001606943b88daa80a7030402981a700a9007e1ec80331a320ec47128c050a46007c210406b852a08c2025c42b078601b2018c9c7000200c4031804b0e722a440358a8480db0dc422a8dbd0e321cec1ca8591094d01ae0358e19023609f2035ca8b00962a1c54783c315120dbc0428455078e324a034c0031b4e2c92025c04b01820ecc04040638002019a02fcb350b4a2cca018c03115222a14000806307ca017a031c4f301ba0fa452a405f89e60372018c00100622cd458f8e69165900d6015803514810156025805300aa01f461a8b7507fe02cc148819d11c900c6542803115110166098869b067a1a4200dc0230035007e0288409080a0cec00f40578792389202ac04b018230d405b40538096030403d404d80062c9a024c3d91ba239da008c01107f2018a023cd8108b1003e1ec8c05001e24ca020c13b08c20f74239809f182603245d080af05e500fe2d3803b80022a3a01ace45166100c60158e6a804b041c539401d88c634ea009c3d7075100461d7838a801f0e140b3400989ba0f02000c003150e0004004800f07ee14dc2ce8603179e14746bc801103b21924100857119ea174c36d8ab70b7500461fb8537179e167428e8c2d1af2362c0b689070d023a7c05d8229040210bc74e400f801200041288cba801706ac0db849a8013000400582511a0e0022005c001001214946bc8046801300041fb800b001e00440af801300120094044801c804b00040af84fd07ee35e40128653006a00c42dd842d1bfd00c612d827b0c6e0c8c1a0819a804b00040af84fd004a089c12d81fb1af20a5c2c086370c4e00fc2dd4025800200c412d81fb07ee01446bc826f03f233cc13d8025007601e407e8663086204f4026403b87ee0144063817902ee0a5c02b84311835009612d83e10392347a004c001001600440af8013001213e4007802500760a4c02080491192014c03b88c7086a101402c40538002002c008815f0026002427c800f0076010445c80498002096c03a807100a200042c1810b07c234ca020c03b05160a4c009800f00a20004018804101fa01e2020c001001600ec008828b052600940af8013001e334c020841f00910106000803105160a4c028804101fa01fa020c29300a20fdc1cd8435081632141f08d3f018d00ee000800b0022003c12d8cd31af200ec7458e810b0218dc31385bb01a237bc2cd403b8002002c008815f0026002427c800f0062096c0fd80511af209bc0fc8cf3052e09ec01d8b1900f2))) (q (ReplayFast.packedGroup 4 0xa46bb86af0d762d945ef8acb08ce007c0894011800a2a22007c00507d2003c0098a73005a0cb40088068802700142d280be801f1694001801b004a2c8400889ec800b004c0078005002a009c1f48e4b020e3aba002c5a7152218bc009800f07ba169401383e90036003402d8b07163e13a40148157000e01941708a830afe023c35b81290a161abc35a86d91a5a1aec3698005008a374c73f861303b5004e10480130b4e2a44317800f07ba009c4f980490309004e00780270146006c01789ec801f169c2d2801b001a2a444a184ed0c5e2a34169805107ea0ecc2408013086230940074015804e0fa400a8b0c805f13a4006802f0c56061c00d825700823bec021817d023d007e00f830a804f009c535403180362baa00fc151028e374a00eca850037000400e801b00990076001801f0037003468c801d07ae0ec42828e25180a334c20c8515001600dc00d8dab16aa0eac035803480370ec4019803100363834071828d0a8200d200dc01b075500de1eb8e38806337e46b0833a803f0dec012401d803a007a013c00b0019007600e837b0006009600685a50169007e026801d803e003200dccc7051a0be200cc0011569004e1fa8012802b055c26c8bf71c46092439480251b6100364c7801b0032003400e80150002008401384131bb2) (q (ReplayFast.packedGroup 3 0xc00c4005803a000c0028001003e290400882e30029000e001802709d2007c00e83e7001d000e0138003003e0f9c00940038016008400d8017003e000c031800d0456008c0148007004a0fe42d382a308c208f466b8ada8047006c5834021802e0b8c00d8b1e801700340058030803f003400b8913138d005e0028a16802b00040108012801f003c5fd4013805613a4757840304921ca43588ec700460232008c001001a002c57a400580760034002822b0b4a2a32007c01b0151001601d8005004e00741b78011002e391c5864005804e003c008812b0ed6003c0138011025600141f4801b0146061c04580c7160e) (ReplayFast.packedGroup 0 0x1f003a00ac0138005000600040418009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20560 : (runProg 6 (evenMask 217) (s20560,get4 s20560 0) p20560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h74 h85 h88 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6185 u10 10) u24 24) u74 74) u88 88)
  have u89 := (R (R (R (R Z6186 u10 10) u24 24) u74 74) u88 88)
  have u59 := (R (R (R (R Z6187 u10 10) u24 24) u74 74) u88 88)
  have u123 := (R (R (R (R Z6188 u10 10) u24 24) u74 74) u88 88)
  have u40 := (R (R (R (R (R Z7230 u10 10) u24 24) u74 74) u88 88) u104 104)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s20560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4424,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,Z7000,Z935,Z935⟩,(R Z2009 u104 104),(R u57 Z3112 57)⟩,⟨⟨Z192,(R Z4762 u8 8),Z192,Z192⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7213 u10 10) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2358,Z3294⟩,⟨⟨(R Z616 u108 108),(R Z5154 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1520,Z7479,Z1520,Z1520⟩,(R u57 Z2499 57),Z3614⟩,⟨⟨Z774,(R (R Z6731 u10 10) u74 74),Z774,Z774⟩,(R Z1737 u38 38),(R (R u118 (R Z2801 u117 117) 118) u120 120),Z3884⟩⟩,⟨⟨⟨Z35,Z4524,Z35,Z35⟩,⟨Z1018,(R (R Z7049 u10 10) u74 74),Z1018,Z1018⟩,(R (R Z2166 u74 74) u108 108),Z3187⟩,⟨⟨(R Z298 u69 69),(R (R Z4828 u8 8) u36 36),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z7252 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2382,Z3337⟩,⟨⟨Z675,Z5431,Z675,Z675⟩,⟨Z1547,(R (R Z7648 u24 24) u88 88),Z1547,Z1547⟩,Z2583,Z3661⟩,⟨⟨Z812,(R (R Z6819 u24 24) u88 88),Z812,Z812⟩,Z1808,(R (R Z2856 u117 117) u120 120),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z7116 u24 24) u88 88),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u44 Z2227 44),(R Z3234 u59 59)⟩,⟨⟨Z384,(R (R Z4867 u8 8) u36 36),Z384,Z384⟩,⟨(R u91 Z1430 91),Z7303,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2427,Z3388⟩,⟨⟨Z712,Z5736,Z712,Z712⟩,⟨(R u91 Z1591 91),Z7758,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2642 u123 123),Z3756⟩,⟨⟨Z828,(R (R Z6901 u10 10) u74 74),Z828,Z828⟩,(R u37 Z1879 37),(R u57 Z2948 57),Z4144⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4724,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,(R (R Z7177 u10 10) u74 74),Z1148,Z1148⟩,(R u101 Z2311 101),Z3267⟩,⟨⟨(R u91 Z546 91),Z5021,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1503,Z7391,Z1503,Z1503⟩,(R u40 Z2449 40),Z3512⟩,⟨⟨Z751,Z5789,Z751,Z751⟩,Z1651,Z2681,Z3859⟩,⟨⟨Z913,Z6942,Z913,Z913⟩,(R u118 (R u101 Z1941 101) 118),(R u121 Z2980 121),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4448,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z954 27),Z7026,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4777 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R (R (R Z7232 u10 10) u24 24) u74 74) u88 88),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2366,Z3302⟩,⟨⟨Z640,Z5201,Z640,Z640⟩,⟨Z1533,(R (R Z7503 u24 24) u88 88),Z1533,Z1533⟩,(R Z2537 u117 117),Z3620⟩,⟨⟨Z778,Z6738,Z778,Z778⟩,Z1758,Z2806,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4544,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z7064,Z1030,Z1030⟩,Z2170,(R u118 Z3195 118)⟩,⟨⟨(R Z324 u8 8),(R Z4840 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1402 27),(R (R Z7259 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2404,Z3352⟩,⟨⟨Z685,Z5462,Z685,Z685⟩,⟨Z1552,(R (R Z7656 u24 24) u88 88),Z1552,Z1552⟩,Z2591,Z3690⟩,⟨⟨Z816,(R (R Z6825 u24 24) u88 88),Z816,Z816⟩,Z1814,(R u56 (R u40 Z2876 40) 56),Z4060⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4640,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z7131,Z1095,Z1095⟩,(R u44 Z2235 44),Z3245⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4886 u8 8),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u85 Z1475 85),Z7315,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2432,Z3441⟩,⟨⟨(R Z719 u74 74),Z5752,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1598 91),Z7836,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2648 56),Z3780⟩,⟨⟨(R u65 Z866 65),(R (R Z6906 u10 10) u74 74),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z1889 101),(R u57 Z2952 57),Z4160⟩⟩,⟨⟨⟨Z175,(R Z4740 u8 8),Z175,Z175⟩,⟨(R u85 Z1189 85),(R (R Z7187 u10 10) u74 74),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u101 Z2320 101),(R u56 Z3272 56)⟩,⟨⟨(R u91 Z555 91),Z5033,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1507,Z7406,Z1507,Z1507⟩,(R u44 (R u40 Z2453 40) 44),Z3564⟩,⟨⟨Z755,Z5820,Z755,Z755⟩,(R Z1656 u88 88),Z2688,Z3864⟩,⟨⟨Z921,Z6954,Z921,Z921⟩,(R u40 (R u37 Z1962 37) 40),Z3052,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),(R (R Z7037 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2112,Z3158⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4793 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R (R (R (R Z7237 u10 10) u24 24) u74 74) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2371,(R Z3311 u120 120)⟩,⟨⟨(R Z665 u69 69),Z5333,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1538,Z7512,Z1538,Z1538⟩,(R u118 Z2568 118),Z3637⟩,⟨⟨(R Z799 u8 8),(R (R Z6754 u10 10) u74 74),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1763,(R u56 Z2811 56),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4560 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z7085,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2214,(R u118 Z3199 118)⟩,⟨⟨Z336,(R Z4856 u8 8),Z336,Z336⟩,⟨(R u91 Z1422 91),(R (R Z7278 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2415,Z3373⟩,⟨⟨(R Z694 u10 10),Z5587,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1565 27),(R (R Z7676 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2616 u59 59),Z3729⟩,⟨⟨Z820,Z6877,Z820,Z820⟩,Z1848,(R u121 Z2932 121),Z4092⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z7159,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u44 (R Z2245 u36 36) 44),Z3252⟩,⟨⟨(R u65 Z447 65),(R Z4902 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1482 85),(R (R Z7338 u24 24) u88 88),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u40 Z2437 40),Z3465⟩,⟨⟨Z724,(R Z5761 u36 36),Z724,Z724⟩,(R Z1628 u24 24),(R u56 Z2658 56),Z3792⟩,⟨⟨Z887,(R (R Z6912 u10 10) u74 74),Z887,Z887⟩,(R u101 Z1895 101),(R u57 Z2956 57),Z4204⟩⟩,⟨⟨⟨Z184,(R Z4753 u8 8),Z184,Z184⟩,⟨(R Z1199 u88 88),(R (R Z7198 u10 10) u74 74),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2341,(R u56 Z3278 56)⟩,⟨⟨Z565,Z5085,Z565,Z565⟩,⟨Z1512,(R (R Z7429 u24 24) u88 88),Z1512,Z1512⟩,Z2471,Z3572⟩,⟨⟨Z760,(R (R Z6714 u10 10) u74 74),Z760,Z760⟩,(R u37 (R u1 Z1672 1) 37),(R Z2695 u120 120),Z3874⟩,⟨⟨Z925,(R (R Z6976 u24 24) u88 88),Z925,Z925⟩,(R u37 Z1972 37),Z3096,(R Z4332 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R (R Z7042 u10 10) u74 74),Z1005,Z1005⟩,Z2148,Z3181⟩,⟨⟨(R Z294 u69 69),(R Z4802 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1394,(R (R Z7244 u10 10) u74 74),Z1394,Z1394⟩,Z2378,(R Z3315 u120 120)⟩,⟨⟨(R Z670 u69 69),(R Z5375 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1542,(R (R Z7633 u24 24) u88 88),Z1542,Z1542⟩,(R u118 Z2578 118),Z3644⟩,⟨⟨Z807,(R (R Z6767 u24 24) u88 88),Z807,Z807⟩,(R Z1788 u36 36),Z2850,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4580 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1069 85),(R (R Z7109 u24 24) u88 88),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R Z2221 u108 108) u123 123),(R u118 Z3204 118)⟩,⟨⟨(R Z350 u69 69),(R (R Z4861 u8 8) u36 36),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1426 91),(R (R Z7283 u10 10) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2420,Z3380⟩,⟨⟨Z705,Z5677,Z705,Z705⟩,⟨(R u91 Z1584 91),Z7693,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2630,Z3750⟩,⟨⟨Z824,(R (R Z6889 u24 24) u88 88),Z824,Z824⟩,(R (R Z1866 u104 104) u108 108),(R u121 Z2942 121),Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4692,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z7169,Z1138,Z1138⟩,(R u37 Z2291 37),(R Z3260 u123 123)⟩,⟨⟨(R u27 Z522 27),(R Z4981 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1496 u89 89),Z7357,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u40 Z2444 40),Z3495⟩,⟨⟨Z739,(R Z5773 u36 36),Z739,Z739⟩,Z1642,(R Z2671 u36 36),Z3829⟩,⟨⟨Z901,Z6928,Z901,Z901⟩,(R u118 (R u101 Z1937 101) 118),(R u121 Z2976 121),Z4252⟩⟩,⟨⟨⟨Z188,(R (R Z4758 u8 8) u36 36),Z188,Z188⟩,⟨Z1344,(R (R Z7206 u10 10) u74 74),Z1344,Z1344⟩,(R Z2350 u38 38),(R u56 Z3282 56)⟩,⟨⟨Z608,Z5115,Z608,Z608⟩,⟨Z1516,Z7448,Z1516,Z1516⟩,(R Z2485 u104 104),Z3589⟩,⟨⟨Z770,Z6725,Z770,Z770⟩,(R u101 (R u65 Z1704 65) 101),(R u118 Z2797 118),Z3880⟩,⟨⟨Z931,Z6986,Z931,Z931⟩,(R u101 Z1997 101),(R (R Z3102 u108 108) u123 123),(R Z4384 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4428,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z7005,Z936,Z936⟩,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u121 Z3132 121)⟩,⟨⟨Z193,(R Z4763 u8 8),Z193,Z193⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R (R Z7227 u10 10) u24 24) u74 74) u88 88),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,Z2361,Z3296⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5175,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1527,Z7481,Z1527,Z1527⟩,(R u121 Z2516 121),Z3615⟩,⟨⟨Z775,Z6734,Z775,Z775⟩,Z1749,(R (R u118 (R Z2802 u117 117) 118) u120 120),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1019,(R (R Z7051 u10 10) u74 74),Z1019,Z1019⟩,(R (R Z2167 u74 74) u108 108),Z3188⟩,⟨⟨Z300,(R Z4831 u8 8),Z300,Z300⟩,⟨(R u27 Z1399 27),(R (R Z7253 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2388,Z3339⟩,⟨⟨Z679,Z5432,Z679,Z679⟩,⟨Z1548,(R (R Z7650 u24 24) u88 88),Z1548,Z1548⟩,(R u118 Z2584 118),Z3663⟩,⟨⟨Z813,(R (R Z6820 u24 24) u88 88),Z813,Z813⟩,Z1811,(R Z2858 u117 117),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4612,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z7118,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u44 Z2229 44),Z3239⟩,⟨⟨Z390,(R Z4869 u8 8),Z390,Z390⟩,⟨Z1446,(R (R Z7308 u24 24) u88 88),Z1446,Z1446⟩,Z2429,Z3390⟩,⟨⟨Z713,Z5737,Z713,Z713⟩,⟨(R u91 Z1592 91),Z7759,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2644 u123 123),Z3757⟩,⟨⟨Z829,(R (R Z6902 u10 10) u74 74),Z829,Z829⟩,(R u37 Z1880 37),(R u57 Z2949 57),Z4148⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4728,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1170 u21 21) u24 24),(R (R Z7178 u10 10) u74 74),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,(R u101 Z2313 101),Z3268⟩,⟨⟨(R u91 Z548 91),Z5022,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1504,Z7394,Z1504,Z1504⟩,(R u40 Z2450 40),Z3539⟩,⟨⟨Z752,Z5793,Z752,Z752⟩,(R Z1653 u88 88),Z2682,Z3860⟩,⟨⟨Z916,(R (R Z6947 u24 24) u88 88),Z916,Z916⟩,(R u40 (R u37 Z1959 37) 40),(R u121 Z2981 121),(R Z4276 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z7027,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨⟨Z247,(R Z4781 u8 8),Z247,Z247⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7233 u10 10) u24 24) u74 74) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2367,Z3303⟩,⟨⟨Z647,Z5261,Z647,Z647⟩,⟨Z1534,(R (R Z7506 u24 24) u88 88),Z1534,Z1534⟩,Z2541,Z3632⟩,⟨⟨Z780,(R (R Z6748 u10 10) u74 74),Z780,Z780⟩,Z1759,(R u56 Z2807 56),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R (R Z7070 u24 24) u88 88),Z1031,Z1031⟩,(R u44 Z2175 44),Z3196⟩,⟨⟨Z332,(R Z4842 u8 8),Z332,Z332⟩,⟨(R u27 Z1403 27),(R (R Z7260 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2406,Z3353⟩,⟨⟨Z686,(R Z5464 u36 36),Z686,Z686⟩,⟨(R u27 Z1554 27),(R (R Z7658 u24 24) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2594,Z3691⟩,⟨⟨Z817,(R (R Z6827 u24 24) u88 88),Z817,Z817⟩,Z1815,(R u56 (R (R Z2881 u24 24) u54 54) 56),Z4080⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1112,Z7132,Z1112,Z1112⟩,(R u44 Z2236 44),Z3246⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4887 u8 8),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1476,(R (R Z7333 u24 24) u88 88),Z1476,Z1476⟩,Z2433,Z3443⟩,⟨⟨(R Z720 u74 74),(R Z5754 u36 36),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1606,Z7839,Z1606,Z1606⟩,Z2651,Z3784⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6907 u10 10) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1890 101),(R u57 Z2953 57),Z4164⟩⟩,⟨⟨⟨Z176,(R (R Z4741 u8 8) u36 36),Z176,Z176⟩,⟨(R u85 Z1190 85),(R (R (R (R Z7190 u10 10) u24 24) u74 74) u88 88),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u101 Z2322 101),(R u56 Z3273 56)⟩,⟨⟨(R u91 Z557 91),Z5039,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1508,(R (R Z7424 u24 24) u88 88),Z1508,Z1508⟩,(R u40 Z2455 40),Z3566⟩,⟨⟨Z757,Z5850,Z757,Z757⟩,(R Z1657 u88 88),Z2689,Z3866⟩,⟨⟨Z922,Z6958,Z922,Z922⟩,(R u37 Z1969 37),(R u44 Z3069 44),Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4476 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z7038 u10 10) u74 74),Z989,Z989⟩,Z2117,Z3174⟩,⟨⟨(R Z272 u38 38),(R Z4796 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z7238 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2374,(R Z3312 u120 120)⟩,⟨⟨(R Z666 u69 69),Z5354,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1539,Z7516,Z1539,Z1539⟩,Z2570,Z3639⟩,⟨⟨(R Z801 u8 8),(R (R Z6758 u10 10) u74 74),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1765,(R u56 Z2813 56),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4564 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z7090,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R Z2217 u108 108) u123 123),Z3200⟩,⟨⟨(R Z347 u69 69),(R Z4858 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1423 91),(R (R Z7279 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2416,Z3375⟩,⟨⟨Z699,Z5606,Z699,Z699⟩,⟨(R u27 Z1570 27),(R (R Z7678 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2621,Z3743⟩,⟨⟨Z821,(R (R Z6884 u10 10) u74 74),Z821,Z821⟩,Z1854,(R u121 Z2933 121),Z4096⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1129 85),Z7163,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2276,Z3257⟩,⟨⟨(R u65 Z450 65),(R Z4911 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1487 85),(R (R Z7339 u24 24) u88 88),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u44 (R u40 Z2440 40) 44),Z3472⟩,⟨⟨Z726,(R Z5765 u36 36),Z726,Z726⟩,Z1629,(R u56 Z2660 56),Z3800⟩,⟨⟨Z894,(R (R Z6913 u10 10) u74 74),Z894,Z894⟩,(R u101 Z1898 101),(R u121 Z2973 121),Z4212⟩⟩,⟨⟨⟨Z185,(R Z4755 u8 8),Z185,Z185⟩,⟨(R Z1329 u25 25),(R (R (R (R Z7203 u10 10) u24 24) u74 74) u88 88),(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2342,(R u56 Z3279 56)⟩,⟨⟨(R u44 Z583 44),Z5089,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1513,(R (R Z7430 u24 24) u88 88),Z1513,Z1513⟩,Z2477,Z3574⟩,⟨⟨Z763,Z6715,Z763,Z763⟩,(R u101 (R u65 Z1692 65) 101),(R Z2696 u120 120),Z3875⟩,⟨⟨Z927,(R (R Z6977 u24 24) u88 88),Z927,Z927⟩,(R u37 Z1973 37),(R (R Z3099 u108 108) u123 123),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1011 u24 24),(R (R Z7043 u10 10) u74 74),(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2160,(R Z3182 u54 54)⟩,⟨⟨(R Z295 u69 69),(R (R Z4803 u8 8) u36 36),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u27 Z1395 27),(R (R Z7247 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2379,(R Z3316 u120 120)⟩,⟨⟨Z671,(R Z5376 u36 36),Z671,Z671⟩,⟨Z1544,(R (R Z7643 u24 24) u88 88),Z1544,Z1544⟩,(R u118 Z2579 118),Z3645⟩,⟨⟨Z809,Z6768,Z809,Z809⟩,Z1799,Z2852,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4584 u36 36),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1070 85),(R (R Z7112 u24 24) u88 88),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2222 u123 123),Z3207⟩,⟨⟨(R Z352 u69 69),(R (R Z4862 u8 8) u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1427 91),(R (R Z7286 u10 10) u74 74),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2421,Z3382⟩,⟨⟨Z706,(R Z5708 u36 36),Z706,Z706⟩,⟨(R u91 Z1585 91),Z7719,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2632,Z3752⟩,⟨⟨Z825,Z6891,Z825,Z825⟩,(R Z1867 u104 104),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4128⟩⟩,⟨⟨⟨Z141,Z4700,Z141,Z141⟩,⟨(R u118 Z1139 118),(R (R Z7173 u10 10) u74 74),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨⟨(R u27 Z531 27),(R Z5013 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1500,Z7361,Z1500,Z1500⟩,Z2445,Z3508⟩,⟨⟨Z742,(R Z5774 u36 36),Z742,Z742⟩,Z1644,Z2675,Z3830⟩,⟨⟨Z906,Z6932,Z906,Z906⟩,(R u101 Z1938 101),(R u121 Z2977 121),Z4256⟩⟩,⟨⟨⟨Z189,(R Z4759 u8 8),Z189,Z189⟩,⟨Z1351,(R (R Z7209 u10 10) u74 74),Z1351,Z1351⟩,(R Z2351 u38 38),(R u56 Z3284 56)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5116,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1517,Z7474,Z1517,Z1517⟩,(R (R Z2486 u104 104) u108 108),Z3595⟩,⟨⟨Z771,Z6726,Z771,Z771⟩,Z1712,(R u118 Z2798 118),Z3881⟩,⟨⟨Z932,Z6988,Z932,Z932⟩,(R u101 Z1998 101),(R (R Z3103 u108 108) u123 123),Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4432 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z7022,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4765 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R (R Z7228 u10 10) u24 24) u74 74) u88 88),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,Z2362,Z3297⟩,⟨⟨Z618,Z5184,Z618,Z618⟩,⟨Z1528,Z7482,Z1528,Z1528⟩,(R u121 Z2523 121),Z3616⟩,⟨⟨Z776,(R (R Z6736 u24 24) u88 88),Z776,Z776⟩,Z1752,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4532,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,(R (R Z7056 u24 24) u88 88),Z1025,Z1025⟩,(R Z2168 u74 74),(R u118 Z3192 118)⟩,⟨⟨(R Z322 u8 8),(R Z4836 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1400 27),(R (R Z7255 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2389,Z3341⟩,⟨⟨Z680,Z5441,Z680,Z680⟩,⟨Z1549,(R (R Z7654 u24 24) u88 88),Z1549,Z1549⟩,(R u118 Z2585 118),Z3665⟩,⟨⟨Z814,(R (R Z6823 u24 24) u88 88),Z814,Z814⟩,Z1812,(R u56 (R u40 Z2865 40) 56),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z7124,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u44 Z2230 44),Z3240⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4874 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7309,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2430,Z3403⟩,⟨⟨Z717,Z5750,Z717,Z717⟩,⟨(R u91 Z1596 91),Z7789,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2646 u123 123),Z3763⟩,⟨⟨(R u65 Z859 65),(R (R Z6903 u10 10) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1885 37),(R u57 Z2950 57),(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z173,Z4732,Z173,Z173⟩,⟨(R Z1173 u24 24),(R (R Z7182 u10 10) u74 74),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u101 Z2316 101),(R u56 Z3269 56)⟩,⟨⟨(R u91 Z550 91),Z5026,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1505,(R (R Z7399 u24 24) u88 88),Z1505,Z1505⟩,Z2451,Z3542⟩,⟨⟨Z753,Z5799,Z753,Z753⟩,(R Z1654 u88 88),Z2683,Z3861⟩,⟨⟨Z918,Z6948,Z918,Z918⟩,(R u40 (R u37 Z1960 37) 40),(R u121 Z2982 121),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),Z7030,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4789 u8 8) u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R (R (R (R Z7234 u10 10) u24 24) u74 74) u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2368,Z3306⟩,⟨⟨Z650,Z5282,Z650,Z650⟩,⟨Z1535,(R (R Z7507 u24 24) u88 88),Z1535,Z1535⟩,Z2557,Z3633⟩,⟨⟨Z783,(R (R Z6750 u10 10) u74 74),Z783,Z783⟩,Z1760,(R u56 Z2808 56),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4552,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,Z7072,Z1035,Z1035⟩,Z2207,Z3197⟩,⟨⟨Z334,(R Z4846 u8 8),Z334,Z334⟩,⟨(R u27 Z1404 27),(R (R Z7261 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2411,Z3359⟩,⟨⟨Z687,(R Z5466 u36 36),Z687,Z687⟩,⟨(R u27 Z1558 27),(R (R Z7673 u24 24) u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2600,Z3692⟩,⟨⟨Z818,Z6833,Z818,Z818⟩,Z1817,(R u57 Z2915 57),(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4648,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1126 85),Z7133,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u44 Z2239 44),Z3247⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R Z4891 u8 8),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1477,(R (R Z7334 u24 24) u88 88),Z1477,Z1477⟩,Z2434,Z3456⟩,⟨⟨(R Z722 u74 74),(R Z5758 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1609,Z7845,Z1609,Z1609⟩,(R u56 Z2652 56),Z3786⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6908 u10 10) u74 74),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1891 101),(R u57 Z2954 57),Z4168⟩⟩,⟨⟨⟨Z179,(R Z4744 u8 8),Z179,Z179⟩,⟨Z1193,(R (R Z7191 u10 10) u74 74),Z1193,Z1193⟩,Z2325,(R u56 Z3275 56)⟩,⟨⟨(R u91 Z558 91),Z5081,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1510,(R (R Z7425 u24 24) u88 88),Z1510,Z1510⟩,Z2464,Z3568⟩,⟨⟨Z758,Z5851,Z758,Z758⟩,(R Z1658 u88 88),Z2693,Z3868⟩,⟨⟨Z923,(R (R Z6972 u24 24) u88 88),Z923,Z923⟩,(R u37 Z1970 37),(R Z3074 u59 59),Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R (R Z7039 u10 10) u74 74),Z992,Z992⟩,Z2122,(R Z3179 u54 54)⟩,⟨⟨Z285,(R Z4797 u8 8),Z285,Z285⟩,⟨(R u91 Z1390 91),(R (R Z7242 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2376,Z3313⟩,⟨⟨(R Z668 u69 69),Z5366,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1540,Z7552,Z1540,Z1540⟩,(R u118 Z2573 118),Z3641⟩,⟨⟨Z805,(R (R Z6760 u10 10) u74 74),Z805,Z805⟩,(R Z1786 u36 36),(R u56 Z2815 56),(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4568 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),Z7094,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R Z2219 u108 108) u123 123),(R u118 Z3201 118)⟩,⟨⟨(R Z348 u69 69),(R (R Z4859 u8 8) u36 36),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1424 91),(R (R Z7281 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2417,Z3376⟩,⟨⟨Z700,(R Z5608 u36 36),Z700,Z700⟩,⟨(R u27 Z1571 27),(R (R Z7680 u24 24) u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2623,Z3746⟩,⟨⟨Z822,Z6886,Z822,Z822⟩,Z1860,(R u121 Z2939 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4684,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z7165,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u37 Z2278 37),(R Z3258 u123 123)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z4942 u36 36),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1489,(R (R Z7341 u24 24) u88 88),Z1489,Z1489⟩,(R u44 Z2442 44),Z3475⟩,⟨⟨Z728,(R Z5771 u36 36),Z728,Z728⟩,(R Z1631 u24 24),Z2662,Z3823⟩,⟨⟨Z896,(R (R Z6916 u10 10) u74 74),Z896,Z896⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u121 Z2974 121),Z4220⟩⟩,⟨⟨⟨Z186,(R Z4756 u8 8),Z186,Z186⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z7204 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2345,Z3280⟩,⟨⟨(R Z586 u10 10),Z5090,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1514,(R (R Z7432 u24 24) u88 88),Z1514,Z1514⟩,(R (R Z2482 u104 104) u108 108),Z3575⟩,⟨⟨Z765,(R (R Z6719 u24 24) u88 88),Z765,Z765⟩,(R u101 (R u65 Z1698 65) 101),(R Z2699 u120 120),Z3876⟩,⟨⟨Z929,(R (R Z6978 u24 24) u88 88),Z929,Z929⟩,(R u101 Z1995 101),(R Z3100 u123 123),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4516 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1013,(R (R Z7047 u10 10) u74 74),Z1013,Z1013⟩,(R Z2164 u108 108),(R Z3184 u54 54)⟩,⟨⟨(R Z296 u69 69),(R Z4806 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u27 Z1396 27),(R (R Z7248 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2380,Z3319⟩,⟨⟨Z673,(R Z5377 u36 36),Z673,Z673⟩,⟨Z1545,(R (R Z7646 u24 24) u88 88),Z1545,Z1545⟩,(R u118 Z2580 118),Z3647⟩,⟨⟨Z810,Z6778,Z810,Z810⟩,Z1800,(R (R Z2853 u117 117) u120 120),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4588 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1073 85),(R (R Z7113 u24 24) u88 88),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u44 Z2224 44),Z3211⟩,⟨⟨Z380,(R (R Z4865 u8 8) u36 36),Z380,Z380⟩,⟨(R u91 Z1428 91),(R (R Z7288 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2424,Z3384⟩,⟨⟨Z707,(R Z5710 u36 36),Z707,Z707⟩,⟨(R u91 Z1586 91),Z7754,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2639,Z3753⟩,⟨⟨Z826,Z6896,Z826,Z826⟩,(R (R Z1869 u104 104) u108 108),Z2946,Z4136⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4704,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u118 Z1140 118),(R (R Z7174 u10 10) u74 74),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u101 Z2307 101),Z3264⟩,⟨⟨(R u91 Z541 91),(R Z5014 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1501,Z7384,Z1501,Z1501⟩,(R u44 (R u40 Z2446 40) 44),Z3509⟩,⟨⟨Z744,(R Z5776 u36 36),Z744,Z744⟩,Z1645,Z2676,Z3854⟩,⟨⟨Z910,(R (R Z6934 u24 24) u88 88),Z910,Z910⟩,(R u118 (R u101 Z1939 101) 118),(R u121 Z2978 121),Z4264⟩⟩,⟨⟨⟨Z190,(R Z4760 u8 8),Z190,Z190⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7210 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2353 u38 38),Z3291⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z5117 u36 36),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1518,Z7475,Z1518,Z1518⟩,(R (R Z2487 u104 104) u108 108),Z3596⟩,⟨⟨Z772,Z6727,Z772,Z772⟩,(R (R Z1734 u36 36) u38 38),(R u118 Z2799 118),Z3882⟩,⟨⟨Z933,Z6996,Z933,Z933⟩,(R u101 Z1999 101),Z3105,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4436,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z7023,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4766 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1371 27),(R (R (R (R Z7229 u10 10) u24 24) u74 74) u88 88),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2365,Z3300⟩,⟨⟨Z621,Z5199,Z621,Z621⟩,⟨Z1530,(R (R Z7502 u24 24) u88 88),Z1530,Z1530⟩,(R u121 Z2529 121),Z3619⟩,⟨⟨Z777,Z6737,Z777,Z777⟩,Z1755,(R u118 (R Z2804 u117 117) 118),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z7058,Z1029,Z1029⟩,(R (R Z2169 u74 74) u108 108),(R u118 Z3193 118)⟩,⟨⟨(R Z323 u8 8),(R (R Z4839 u8 8) u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1401 27),(R (R Z7256 u10 10) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2403,Z3351⟩,⟨⟨Z681,Z5443,Z681,Z681⟩,⟨Z1550,(R (R Z7655 u24 24) u88 88),Z1550,Z1550⟩,(R u118 Z2586 118),Z3689⟩,⟨⟨Z815,(R (R Z6824 u24 24) u88 88),Z815,Z815⟩,Z1813,(R u56 (R u40 Z2867 40) 56),Z4052⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4624,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z7128,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u44 Z2233 44),Z3241⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4876 u8 8),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1470 u25 25),Z7314,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2431,Z3437⟩,⟨⟨(R Z718 u74 74),Z5751,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1597 91),Z7833,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2647,Z3776⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R Z6905 u10 10) u24 24) u74 74) u88 88),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R u37 Z1888 37) u38 38),(R u57 Z2951 57),Z4156⟩⟩,⟨⟨⟨Z174,(R Z4733 u8 8),Z174,Z174⟩,⟨(R u85 Z1187 85),(R (R Z7184 u10 10) u74 74),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u101 Z2317 101),Z3270⟩,⟨⟨(R u91 Z554 91),Z5029,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,Z7400,Z1506,Z1506⟩,(R u44 (R u40 Z2452 40) 44),Z3563⟩,⟨⟨Z754,Z5800,Z754,Z754⟩,Z1655,Z2687,Z3862⟩,⟨⟨Z920,Z6953,Z920,Z920⟩,(R u40 (R u37 Z1961 37) 40),Z2998,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4468,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z977 91),Z7032,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u121 Z2109 121),(R Z3155 u117 117)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4792 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R (R (R (R Z7236 u10 10) u24 24) u74 74) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2369,Z3309⟩,⟨⟨Z660,Z5292,Z660,Z660⟩,⟨Z1537,(R (R Z7510 u24 24) u88 88),Z1537,Z1537⟩,(R Z2563 u54 54),Z3635⟩,⟨⟨Z784,(R (R (R (R Z6752 u10 10) u24 24) u74 74) u88 88),Z784,Z784⟩,Z1761,(R u56 Z2810 56),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4556 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),(R (R Z7083 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2211,(R u118 Z3198 118)⟩,⟨⟨Z335,(R (R Z4849 u8 8) u36 36),Z335,Z335⟩,⟨(R u91 Z1421 91),(R (R Z7263 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2414,Z3372⟩,⟨⟨Z691,Z5507,Z691,Z691⟩,⟨(R u27 Z1560 27),(R (R Z7674 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2604,Z3696⟩,⟨⟨Z819,Z6844,Z819,Z819⟩,Z1847,(R u121 Z2931 121),Z4088⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4664,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1127 85),Z7140,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u44 Z2242 44),Z3251⟩,⟨⟨(R u65 Z443 65),(R Z4901 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1481 85),(R (R Z7337 u24 24) u88 88),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2435,Z3463⟩,⟨⟨(R Z723 u74 74),(R Z5760 u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1622,(R u56 Z2654 56),Z3787⟩,⟨⟨Z883,(R (R Z6911 u10 10) u74 74),Z883,Z883⟩,(R u101 Z1894 101),(R u57 Z2955 57),Z4180⟩⟩,⟨⟨⟨Z181,(R Z4752 u8 8),Z181,Z181⟩,⟨Z1194,(R (R Z7196 u10 10) u74 74),Z1194,Z1194⟩,Z2329,Z3276⟩,⟨⟨Z560,Z5083,Z560,Z560⟩,⟨Z1511,(R (R Z7428 u24 24) u88 88),Z1511,Z1511⟩,Z2465,Z3569⟩,⟨⟨Z759,Z5872,Z759,Z759⟩,(R u37 (R u1 Z1666 1) 37),(R Z2694 u120 120),Z3873⟩,⟨⟨Z924,(R (R Z6973 u24 24) u88 88),Z924,Z924⟩,(R u37 Z1971 37),Z3089,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4504,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R (R (R (R Z7041 u10 10) u24 24) u74 74) u88 88),Z1003,Z1003⟩,(R u44 Z2128 44),(R Z3180 u54 54)⟩,⟨⟨Z287,(R Z4800 u8 8),Z287,Z287⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7243 u10 10) u74 74),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2377,(R Z3314 u120 120)⟩,⟨⟨(R Z669 u69 69),(R Z5373 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1541,Z7560,Z1541,Z1541⟩,(R u118 Z2574 118),Z3642⟩,⟨⟨Z806,(R (R Z6762 u10 10) u74 74),Z806,Z806⟩,(R Z1787 u36 36),Z2824,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4572 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),(R (R Z7108 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R (R Z2220 u108 108) u123 123),(R u118 Z3202 118)⟩,⟨⟨(R Z349 u69 69),(R (R Z4860 u8 8) u36 36),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1425 91),(R (R Z7282 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2418,Z3378⟩,⟨⟨Z701,(R Z5610 u36 36),Z701,Z701⟩,⟨(R u91 Z1580 91),(R (R Z7683 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2626,Z3749⟩,⟨⟨Z823,Z6887,Z823,Z823⟩,(R (R Z1865 u104 104) u108 108),(R u121 Z2940 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4688,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z7166,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u37 Z2285 37),(R Z3259 u123 123)⟩,⟨⟨(R u27 Z518 27),(R Z4956 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1493 85),Z7349,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u40 Z2443 40),Z3491⟩,⟨⟨Z733,(R Z5772 u36 36),Z733,Z733⟩,Z1635,(R u56 Z2665 56),Z3828⟩,⟨⟨Z898,(R (R Z6920 u24 24) u88 88),Z898,Z898⟩,(R u101 Z1936 101),(R u121 Z2975 121),Z4244⟩⟩,⟨⟨⟨Z187,(R Z4757 u8 8),Z187,Z187⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z7205 u10 10) u74 74),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,Z2348,(R u56 Z3281 56)⟩,⟨⟨Z596,Z5091,Z596,Z596⟩,⟨Z1515,Z7440,Z1515,Z1515⟩,(R (R Z2483 u104 104) u108 108),Z3579⟩,⟨⟨Z768,Z6721,Z768,Z768⟩,(R u101 (R u65 Z1703 65) 101),(R u118 Z2796 118),Z3879⟩,⟨⟨Z930,(R (R Z6980 u24 24) u88 88),Z930,Z930⟩,(R u101 Z1996 101),(R (R Z3101 u108 108) u123 123),Z4364⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4520,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1014 u24 24),(R (R Z7048 u10 10) u74 74),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R (R Z2165 u74 74) u108 108),(R u118 Z3186 118)⟩,⟨⟨(R Z297 u69 69),(R Z4811 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z7251 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2381,Z3322⟩,⟨⟨Z674,(R Z5379 u36 36),Z674,Z674⟩,⟨Z1546,(R (R Z7647 u24 24) u88 88),Z1546,Z1546⟩,Z2581,Z3651⟩,⟨⟨Z811,(R (R Z6794 u24 24) u88 88),Z811,Z811⟩,Z1801,(R (R Z2855 u117 117) u120 120),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4592,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7114 u24 24) u88 88),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u44 Z2226 44),(R Z3233 u59 59)⟩,⟨⟨Z381,(R (R Z4866 u8 8) u36 36),Z381,Z381⟩,⟨(R u91 Z1429 91),(R (R Z7289 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2425,Z3385⟩,⟨⟨Z711,Z5735,Z711,Z711⟩,⟨(R u91 Z1590 91),Z7755,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2641 u123 123),Z3754⟩,⟨⟨Z827,Z6897,Z827,Z827⟩,(R (R Z1870 u104 104) u108 108),(R u57 Z2947 57),Z4140⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4708,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u118 Z1141 118),(R (R (R (R Z7176 u10 10) u24 24) u74 74) u88 88),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u101 Z2310 101),(R u56 Z3266 56)⟩,⟨⟨(R u91 Z544 91),(R Z5018 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1502,Z7388,Z1502,Z1502⟩,(R u44 Z2448 44),Z3510⟩,⟨⟨Z747,(R Z5780 u36 36),Z747,Z747⟩,Z1648,Z2677,Z3858⟩,⟨⟨Z911,Z6935,Z911,Z911⟩,(R u101 Z1940 101),(R u121 Z2979 121),Z4268⟩⟩,⟨⟨⟨Z191,(R Z4761 u8 8),Z191,Z191⟩,⟨(R Z1355 u89 89),(R (R Z7211 u10 10) u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2355 u38 38),Z3293⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5127,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1519,Z7478,Z1519,Z1519⟩,(R u57 Z2490 57),Z3613⟩,⟨⟨Z773,Z6730,Z773,Z773⟩,(R (R Z1735 u36 36) u38 38),(R (R u118 (R Z2800 u117 117) 118) u120 120),Z3883⟩,⟨⟨Z934,Z6997,Z934,Z934⟩,(R u101 Z2000 101),(R u57 Z3106 57),Z4416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20560 ok20560)
