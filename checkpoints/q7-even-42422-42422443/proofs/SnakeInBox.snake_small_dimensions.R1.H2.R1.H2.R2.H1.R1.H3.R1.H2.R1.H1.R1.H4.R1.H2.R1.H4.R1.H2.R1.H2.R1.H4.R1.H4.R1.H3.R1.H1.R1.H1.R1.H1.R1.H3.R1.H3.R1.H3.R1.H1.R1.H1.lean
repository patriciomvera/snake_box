import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 900814494748737576) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 8560280120191559106574) (lf 114912455614661) (lf 114912455614661)) (lf 1044962122311188646)) (node (node (lf 1188972293469052934) (lf 3391859) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 61027123585039) (lf 126455514972206) (lf 61027123585039) (lf 61027123585039)) (node (lf 6107619411) (lf 130855037943876) (lf 6107619411) (lf 6107619411)) (lf 131407411994799)) (node (node (lf 14295670937) (lf 878297596391964716) (lf 14295670937) (lf 14295670937)) (node (lf 12953526425) (lf 90169080578056) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 129754989428796) (lf 53332555767837) (lf 53332555767837)) (lf 9372081034554964132026)) (node (node (lf 10551960982613777399830) (lf 1117018065000661092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 129751768203276) (lf 8523341871) (lf 8523341871)) (lf 141302345474257) (lf 141304359002337))) (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 9371810772940340330536) (lf 92919941079177) (lf 92919941079177)) (node (lf 745551) (lf 130852219371546) (lf 745551) (lf 745551)) (lf 136904835915945)) (node (node (lf 9887652997285959254020) (lf 3277185) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416622121) (lf 1008922878186094676) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 130856648556636) (lf 134705007206597) (lf 134705007206597)) (lf 2056403)) (node (node (lf 10671546515) (lf 878304193998700596) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 103363220307976) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 140750776959046) (lf 139103322218653) (lf 139103322218653)) (lf 139105067049149)) (node (node (lf 15235080355) (lf 94568200896536) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268288241712) (lf 140746884644876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8634112179769926238370) (lf 3252619))) (node (node (node (lf 9463472261) (lf 3227993) (lf 9463472261) (lf 9463472261)) (node (lf 8560118009301034107016) (lf 9298167911833444024360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465223) (lf 1540156) (lf 5436465223) (lf 5436465223)) (lf 15906726115)) (node (node (lf 11879440521) (lf 774704907143184412) (lf 11879440521) (lf 11879440521)) (node (lf 1387172460663054372) (lf 9150593984532266614870) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 999917328870719638) (lf 114360215797796) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980549845)) (node (node (lf 85232590831888008332066826) (lf 13087801408) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538661785629) (lf 8191237149027105013768) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 7305793455477668479024) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872510601273245884)) (node (node (lf 99517413499043) (lf 7084324429206577840156) (lf 99517413499043) (lf 99517413499043)) (node (lf 680003) (lf 103363622961166) (lf 680003) (lf 680003)) (lf 125909316706469) (lf 3260687))) (node (node (node (lf 4764852231) (lf 3408231) (lf 4764852231) (lf 4764852231)) (node (lf 130304812916909) (lf 8265006130714777223212) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165199) (lf 129754184122416) (lf 13893165199) (lf 13893165199)) (lf 130307900350637)) (node (node (lf 1269907) (lf 1008913529518686238) (lf 1269907) (lf 1269907)) (node (lf 104465954029718) (lf 6051162634893771505672) (lf 104465954029718) (lf 104465954029718)) (node (lf 6376087579) (lf 8191345250811324891172) (lf 6376087579) (lf 6376087579)) (lf 136905574121656)) (node (node (lf 1279072875734867980) (lf 1026938375871692886) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 139101174472861) (lf 7231763265011608305676) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 8781587036667273412678) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1148555359906676926)) (node (node (lf 8412526040113556504708) (lf 1135017067730141212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 9445471634152094990350) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9003074085041038983332) (lf 3506479)))) (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 31339370061861) (lf 8412490009113151242280) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614601) (lf 8707863079980758712334) (lf 114912455614601) (lf 114912455614601)) (lf 66527500755045)) (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (node (lf 131403519221927) (lf 9298023803242437673012) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 122059079008326) (lf 14698602707) (lf 14698602707)) (lf 140203773255855)) (node (node (lf 954848893111255172) (lf 109962706640940) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622809) (lf 107761266884616) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 114362363281476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889492573)) (node (node (lf 105014032031887) (lf 16644137080) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575583) (lf 6493992581253686394892) (lf 12953575583) (lf 12953575583)) (lf 1153045214564942032) (lf 141304358772929))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 97318121808009) (lf 1035937876733116456) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328519692063621130) (lf 1343524) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 136904835670185)) (node (node (lf 1171471) (lf 878294296514854936) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430828) (lf 1135030264822464608) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653364932) (lf 130856782774366) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131109)) (node (node (lf 14429642887) (lf 1116999922052169780) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 120955406614536) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520860) (lf 140751448047696) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653533)) (node (node (lf 55528088969251) (lf 9150539907251877609496) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197744829) (lf 8560136003903971360780) (lf 141300197744829) (lf 141300197744829)) (lf 59930430971973) (lf 3211529))) (node (node (node (lf 1155205) (lf 3244381) (lf 1155205) (lf 1155205)) (node (lf 59926672416805) (lf 136350717116456) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 1802332) (lf 6375989319) (lf 6375989319)) (lf 1126030764565946594)) (node (node (lf 14026907785) (lf 109964250284060) (lf 14026907785) (lf 14026907785)) (node (lf 12685058213) (lf 138553498501216) (lf 12685058213) (lf 12685058213)) (node (lf 8120967255) (lf 129753378816036) (lf 8120967255) (lf 8120967255)) (lf 16443416757)) (node (node (lf 120407194837147) (lf 1638467) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557187765) (lf 8117504215927661133832) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 8560226095687728234544) (lf 140202833862871) (lf 140202833862871)) (lf 14093889002893577273406)) (node (node (lf 95119098552453) (lf 95667980976156) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 120955809267726) (lf 1728707) (lf 1728707)) (lf 134705812644037) (lf 3162395))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 13423181868) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 120958896275516) (lf 1712209) (lf 1712209)) (lf 130307833233580)) (node (node (lf 14161240211) (lf 878296496611885096) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 5682236760618164142088) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 114361021104176) (lf 16846135515) (lf 16846135515)) (lf 8389615707)) (node (node (lf 103914386186381) (lf 1135024766928781398) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 84671790792716) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 8191345275000580702288) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345)) (node (node (lf 6912548903) (lf 9371954881531346681884) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504854511682) (lf 114358739402766) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13208364209916567371814) (lf 3260721)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 98967321215016) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 90170288537626) (lf 128106595131529) (lf 128106595131529)) (lf 1621361843598311524)) (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 131403384938639) (lf 13423345728) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 140750776959046) (lf 1744981) (lf 1744981)) (lf 1144045712696787118)) (node (node (lf 954862087519273092) (lf 13087637548) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105016045559963) (lf 127552476479496) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890978005) (lf 130855037943876) (lf 123709890978005) (lf 123709890978005)) (lf 68726792364093)) (node (node (lf 122608365592719) (lf 17047249022) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325179) (lf 103363488743436) (lf 17114325179) (lf 17114325179)) (lf 7181492323) (lf 141303956119745))) (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 7896161319033439420456) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695883) (lf 108862657576996) (lf 1695883) (lf 1695883)) (lf 1117020816129196200)) (node (node (lf 10671480967) (lf 954870333587488792) (lf 10671480967) (lf 10671480967)) (node (lf 12953460911) (lf 15436677222) (lf 12953460911) (lf 12953460911)) (node (lf 52232641470535) (lf 140753058660456) (lf 52232641470535) (lf 52232641470535)) (lf 8389566517)) (node (node (lf 3825410057) (lf 13087752250) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860077) (lf 8117360100739585015816) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701911) (lf 140752387571806) (lf 69825498701911) (lf 69825498701911)) (lf 139104664527037)) (node (node (lf 55528894341157) (lf 7895918118056491204636) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 8117504218126684389388) (lf 141300197695665) (lf 141300197695665)) (lf 64328745918501) (lf 3195149))) (node (node (node (lf 1613957) (lf 3211615) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 7084360466799689891884) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 1949806) (lf 6375989263) (lf 6375989263)) (lf 68726792478765)) (node (node (lf 114358739894408) (lf 1008913529384468508) (lf 114358739894408) (lf 114358739894408)) (node (lf 466983) (lf 9372081019704308629600) (lf 466983) (lf 466983)) (node (lf 6510256153) (lf 7305703376888051138596) (lf 6510256153) (lf 6510256153)) (lf 8121032761)) (node (node (lf 8043618172539944263818) (lf 963886881576763476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399665325) (lf 9445723832432693313544) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612375) (lf 8781650074967428808752) (lf 140202699612375) (lf 140202699612375)) (lf 141304358887615)) (node (node (lf 125905424130181) (lf 7084387479601361141788) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459212463387459588) (lf 130851414065166) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 134706081079461) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 1062946280693858444) (lf 9371909854331165917228) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 184724396580942) (lf 130854501072956) (lf 184724396580942) (lf 184724396580942)) (lf 1957999)) (node (node (lf 12147990675) (lf 109962438205480) (lf 12147990675) (lf 12147990675)) (node (lf 3825541145) (lf 7231763262812585050120) (lf 3825541145) (lf 3825541145)) (node (lf 14967070875) (lf 129754184122416) (lf 14967070875) (lf 14967070875)) (lf 16980599019)) (node (node (lf 14832345229) (lf 15033524320) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 96766418878476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70925010329681) (lf 8781650092559614853200) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590881)) (node (node (lf 11342766215) (lf 900814494077648926) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 8117360104038119899150) (lf 127008023060679) (lf 127008023060679)) (lf 131407277777095) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 89464347790445215167578120) (lf 900825489865179176) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1044945627757707400) (lf 114359544709146) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 136904835916005)) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 9371954901322555981888) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7852433477) (lf 140751448047696) (lf 7852433477) (lf 7852433477)) (lf 2056437)) (node (node (lf 10268893331) (lf 1144021519279570988) (lf 10268893331) (lf 10268893331)) (node (lf 137451705696443) (lf 90169080578056) (lf 137451705696443) (lf 137451705696443)) (node (lf 121510733455517) (lf 122059079008326) (lf 121510733455517) (lf 121510733455517)) (lf 141304224768221)) (node (node (lf 999903581552459918) (lf 900805697581842456) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 122055186694156) (lf 1581121) (lf 1581121)) (lf 15369789603) (lf 1157564758855778496))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794187) (lf 129753378816036) (lf 1794187) (lf 1794187)) (lf 8255283307)) (node (node (lf 7600842271574514024582) (lf 1026927927625547800) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 864788446912544936) (lf 17047289982) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122060220809414) (lf 96768029491236) (lf 122060220809414) (lf 122060220809414)) (lf 16712114405)) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 8560136001704948105224) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451359) (lf 140753461313646) (lf 69825364451359) (lf 69825364451359)) (lf 9445872513900345131196)) (node (node (lf 88255274414894044227608580) (lf 900812294920142876) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231119024) (lf 6051225688587089690638) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108474425541) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511141) (lf 7084387488397454164012) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730831) (lf 114361021104176) (lf 16040730831) (lf 16040730831)) (lf 1639378441399517228)) (node (node (lf 114361021595784) (lf 1116999920441557020) (lf 114361021595784) (lf 114361021595784)) (node (lf 1515671) (lf 138555109113976) (lf 1515671) (lf 1515671)) (node (lf 1549291054145634328) (lf 8707655926492527198244) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141303956185273)) (node (node (lf 33537051025421) (lf 14228676692) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138589) (lf 5682236762817187397644) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 8560280149878373056580) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1153061709118554334)) (node (node (lf 6641602578041397330052) (lf 954873082634993692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111478853765) (lf 6936714440123032567822) (lf 117111478853765) (lf 117111478853765)) (lf 9003074085041039229092) (lf 3375401))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 120959433146436) (lf 15101206729) (lf 15101206729)) (lf 13503584176538450182222)) (node (node (lf 12147990681) (lf 11274838056) (lf 12147990681) (lf 12147990681)) (node (lf 12416622761) (lf 84671522357256) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 114361826410556) (lf 1810525) (lf 1810525)) (lf 17114816731)) (node (node (lf 1302559) (lf 1117015865977405536) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 114358605185036) (lf 8523358271) (lf 8523358271)) (node (lf 8657838161) (lf 9445732885811436437596) (lf 8657838161) (lf 8657838161)) (lf 14167680482238421467232)) (node (node (lf 11745419399) (lf 900815593589293086) (lf 11745419399) (lf 11745419399)) (node (lf 7896134315035445444742) (lf 8117450176030667472910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 127008828350631) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 7822194198753371848744) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 8707854072781503954958) (lf 128106595147973) (lf 128106595147973)) (lf 1071984270166769830)) (node (node (lf 1188972293469052932) (lf 3424627) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11142112670088899641358) (lf 138550143057966) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14430150867) (lf 140750642741316) (lf 14430150867) (lf 14430150867)) (lf 140203773485231)) (node (node (lf 12147990661) (lf 878300894926897196) (lf 12147990661) (lf 12147990661)) (node (lf 16711688377) (lf 1114120) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 130854501072956) (lf 68725987057693) (lf 68725987057693)) (lf 2072701)) (node (node (lf 10551960982613777367054) (lf 1135032463510175844) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 130851279847436) (lf 8523341855) (lf 8523341855)) (lf 1153045214564942032) (lf 141304359002305))) (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 954873083440300072) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 8117306067439661121562) (lf 876623) (lf 876623)) (lf 136904835899593)) (node (node (lf 11610988677) (lf 3309953) (lf 11610988677) (lf 11610988677)) (node (lf 35737416605737) (lf 1135023667752697940) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 140752253354076) (lf 14832804037) (lf 14832804037)) (lf 1859795)) (node (node (lf 14429642899) (lf 878307492533633076) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 107761266884616) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 120960238452816) (lf 139103053717661) (lf 139103053717661)) (lf 141304224719085)) (node (node (lf 124255955353763) (lf 9150359763266782461976) (lf 124255955353763) (lf 124255955353763)) (node (lf 11806492703664705601592) (lf 6936768482219049484300) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1876069) (lf 3318163))) (node (node (node (lf 1122437) (lf 3539291) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 9371954888128416448552) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 1605700) (lf 6376005711) (lf 6376005711)) (lf 16846266603)) (node (node (lf 14026924169) (lf 837755301926486044) (lf 14026924169) (lf 14026924169)) (node (lf 103916265447589) (lf 126458199326806) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 120957285662756) (lf 6510272597) (lf 6510272597)) (lf 16980549813)) (node (node (lf 85232590957988797898440714) (lf 1116999922857476160) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570810925) (lf 8560172030501967134728) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658228184424395685918) (lf 8191237171017337569328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2089087)) (node (node (lf 125905692565667) (lf 900814493943431196) (lf 125905692565667) (lf 125905692565667)) (node (lf 811075) (lf 107761669537806) (lf 811075) (lf 811075)) (lf 134706081112293) (lf 3293455))) (node (node (node (lf 4764917767) (lf 3457383) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 130853695766576) (lf 16040845519) (lf 16040845519)) (lf 139104127639725)) (node (node (lf 1728659) (lf 10603749406) (lf 1728659) (lf 1728659)) (node (lf 1515577) (lf 76974940848136) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 103365904662576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140754200363192)) (node (node (lf 10537361549) (lf 1035945575126450262) (lf 10537361549) (lf 10537361549)) (node (lf 103915996946589) (lf 8117206980551277395980) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 8707854103567829532742) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2105473)) (node (node (lf 8412526040113757855876) (lf 8265105201110486532124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 96766553096206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892455) (lf 3522863)))) (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 26940786647049) (lf 94569274638376) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 8781650056275731136526) (lf 128106595147913) (lf 128106595147913)) (lf 57731273498665)) (node (node (lf 7379454317793297612932) (lf 3408249) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015240155279) (lf 123157382692916) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 127556637229126) (lf 14430134419) (lf 14430134419)) (lf 1144045712696983758)) (node (node (lf 954862087519273106) (lf 1008913530458210348) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 9150449853405299277976) (lf 108860778528776) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 120959433146436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889492541)) (node (node (lf 122606218076303) (lf 16644595832) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 6936714439023520940044) (lf 17114341567) (lf 17114341567)) (lf 140752589668560) (lf 141304224751841))) (node (node (node (lf 1597579) (lf 3162443) (lf 1597579) (lf 1597579)) (node (lf 128104984289445) (lf 13423149096) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695939) (lf 96768029491236) (lf 1695939) (lf 1695939)) (lf 1117020816129425608)) (node (node (lf 9961593097067773902854) (lf 878296495538143256) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1369129474381414440) (lf 1035953272043389028) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 140752387571806) (lf 1761367) (lf 1761367)) (lf 8121131061)) (node (node (lf 7895918115861830975622) (lf 1135014320561684532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504349) (lf 122054918258696) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763703452) (lf 122060555403356) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224653501)) (node (node (lf 29140078370853) (lf 8265105198911463276568) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171377) (lf 8781496932788888633356) (lf 106115557171377) (lf 106115557171377)) (lf 59930430971941) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3277149) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 138549740404776) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731143) (lf 1818718) (lf 7449731143) (lf 7449731143)) (lf 1941613)) (node (node (lf 14027202701) (lf 963856091493089308) (lf 14027202701) (lf 14027202701)) (node (lf 16443220149) (lf 139653010145376) (lf 16443220149) (lf 16443220149)) (node (lf 6510272537) (lf 130852890460196) (lf 6510272537) (lf 6510272537)) (lf 9298276040562678857908)) (node (node (lf 120409073885339) (lf 1638595) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557187757) (lf 8191345235418162102280) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025162911) (lf 8191345257408394657840) (lf 123710025162911) (lf 123710025162911)) (lf 141304358985967)) (node (node (lf 125905692598437) (lf 6862999529118679597084) (lf 125905692598437) (lf 125905692598437)) (node (lf 1859779) (lf 122055320911886) (lf 1859779) (lf 1859779)) (lf 134705812644005) (lf 3195163))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 8265096202707324796972) (lf 130304812884109) (lf 130304812884109)) (node (lf 184724396580942) (lf 122058407919676) (lf 184724396580942) (lf 184724396580942)) (lf 138554371817644)) (node (node (lf 10537345171) (lf 783718703467708456) (lf 10537345171) (lf 10537345171)) (node (lf 4362543145) (lf 78074452492296) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 120958090969136) (lf 14832853147) (lf 14832853147)) (lf 8389615675)) (node (node (lf 121506572230797) (lf 1144031966183538774) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401697964) (lf 8559982881516640485388) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329693) (lf 8707854109065387671632) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808609)) (node (node (lf 6912598055) (lf 125354795368476) (lf 6912598055) (lf 6912598055)) (node (lf 12027664488512300269574) (lf 120955809267726) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13208337187768711561254) (lf 3309873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 900822191330246696) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 1261594) (lf 128107132035209) (lf 128107132035209)) (lf 1621353597059760168)) (node (node (lf 1155211) (lf 3219847) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 123158187999296) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933445) (lf 120960238452816) (lf 5704933445) (lf 5704933445)) (lf 1144045712428351662)) (node (node (lf 2080579607) (lf 1116987274916986924) (lf 2080579607) (lf 2080579607)) (node (lf 138001528627387) (lf 129751499767816) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 140750642741316) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658419804)) (node (node (lf 855771350710796430) (lf 1135043458626453624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 108861046964236) (lf 12819226783) (lf 12819226783)) (lf 6913024035) (lf 1157564759124410592))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521225897) (lf 8265096200508301541416) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794243) (lf 120957285662756) (lf 1794243) (lf 1794243)) (lf 1117020815994978472)) (node (node (lf 11745222791) (lf 963877532842246168) (lf 11745222791) (lf 11745222791)) (node (lf 11879686313) (lf 1117019164847833190) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631495) (lf 130857722298476) (lf 122609976631495) (lf 122609976631495)) (lf 7852564565)) (node (node (lf 10268893321) (lf 1116999922454822970) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860061) (lf 8191147077034557440008) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 140753058660456) (lf 53332690001951) (lf 53332690001951)) (lf 139104664395965)) (node (node (lf 88253503491431971867082756) (lf 8264852999531353325596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869299194305118384) (lf 8560289126291302236172) (lf 869299194305118384) (lf 869299194305118384)) (lf 59930162274341) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 59927477723173) (lf 900818893063749676) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449731087) (lf 2097280) (lf 7449731087) (lf 7449731087)) (lf 68726792429613)) (node (node (lf 936845489046913160) (lf 10470121500) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1396149973103722518) (lf 126459138850916) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 8120868889) (lf 7674638258362913259556) (lf 8120868889) (lf 8120868889)) (lf 13872528070710125199416)) (node (node (lf 8043618171440365453450) (lf 1008922874092453972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021045) (lf 8560289124092278980616) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 8781713125362212110384) (lf 122610245099679) (lf 122610245099679)) (lf 140204578824415)) (node (node (lf 99517413499013) (lf 102265050841116) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459221259480481796) (lf 140747018862606) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 130307497435301) (lf 3195173))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025420) (lf 123156845821996) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 140750105870396) (lf 184724396580942) (lf 184724396580942)) (lf 61030076833839)) (node (node (lf 14295474323) (lf 954870334661230632) (lf 14295474323) (lf 14295474323)) (node (lf 8120639529) (lf 8117206978352254140424) (lf 8120639529) (lf 8120639529)) (node (lf 14698569883) (lf 130853695766576) (lf 14698569883) (lf 14698569883)) (lf 16980599003)) (node (node (lf 14832607389) (lf 15033172035) (lf 14832607389) (lf 14832607389)) (node (lf 4362592315) (lf 103363488743436) (lf 4362592315) (lf 4362592315)) (node (lf 6510321745) (lf 9445732879214366670928) (lf 6510321745) (lf 6510321745)) (lf 70926889590849)) (node (node (lf 15503532199) (lf 7895981169550786134046) (lf 15503532199) (lf 15503532199)) (node (lf 127007083520135) (lf 8560081961807954444302) (lf 127007083520135) (lf 127007083520135)) (lf 131407277777063) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 8265006128515753967656) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044949476249747592) (lf 120956614574106) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 128108608659657)) (node (node (lf 1206980094170578948) (lf 3359103) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176731410574) (lf 136352327729216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785989) (lf 122060555403356) (lf 121510330785989) (lf 121510330785989)) (lf 2007267)) (node (node (lf 10671562903) (lf 109962840858670) (lf 10671562903) (lf 10671562903)) (node (lf 137451571470490) (lf 6936714436824497684488) (lf 137451571470490) (lf 137451571470490)) (node (lf 139103053766813) (lf 127556637229126) (lf 139103053766813) (lf 139103053766813)) (lf 141304224768189)) (node (node (lf 999903581552427150) (lf 92369177608216) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 70922862583857) (lf 127552744914956) (lf 70922862583857) (lf 70922862583857)) (lf 15772475619) (lf 1157563659344150720))) (node (node (node (lf 2483134469) (lf 3260753) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034123428) (lf 9150548923247225389096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925259) (lf 130852890460196) (lf 1925259) (lf 1925259)) (lf 7449960547)) (node (node (lf 9597722761) (lf 13087473688) (lf 9597722761) (lf 9597722761)) (node (lf 1482805) (lf 8265105231896812109908) (lf 1482805) (lf 1482805)) (node (lf 122060220809366) (lf 103365099356196) (lf 122060220809366) (lf 122060220809366)) (lf 16712114389)) (node (node (lf 32437673631771) (lf 1008913531800387648) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221912093) (lf 8781496930589865377800) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 7231970450385677025328) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345000124)) (node (node (lf 95119098552483) (lf 92369446043676) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620096901296) (lf 90169483231246) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 128108474425509) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3375461) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 900822191598682156) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448463) (lf 120958090969136) (lf 14027448463) (lf 14027448463)) (lf 13429788191944845590572)) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 1564839) (lf 139654620758136) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 7231970443788607258660) (lf 1794139) (lf 1794139)) (lf 140754200461544)) (node (node (lf 51129237069837) (lf 1117009268907638868) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472885) (lf 78074720927756) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 9445723865418042146884) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153061709118554302)) (node (node (lf 8412526040113757855906) (lf 1008916278163537948) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907571875973) (lf 8117306060842591354894) (lf 125907571875973) (lf 125907571875973)) (lf 8707908163813707907236) (lf 3424553))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 139649520484396) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159329751240) (lf 122058944790596) (lf 123159329751240) (lf 123159329751240)) (lf 13503516619794991923246)) (node (node (lf 14295474329) (lf 13087604776) (lf 14295474329) (lf 14295474329)) (node (lf 12416622745) (lf 6493947543058389352456) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057755) (lf 120958896275516) (lf 68725987057755) (lf 68725987057755)) (lf 17114816699)) (node (node (lf 52228882915343) (lf 1144037463741677664) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 120955675049996) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 9445777922907221852254) (lf 123710025212113) (lf 123710025212113)) (lf 14167680482238152835136)) (node (node (lf 15503581351) (lf 13423067166) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 8191237152325639897102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143297191) (lf 3424567))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 7895981175048344272936) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9445723835731228196878) (lf 110514274869385) (lf 110514274869385)) (lf 1071983720075411622)) (node (node (lf 11342651529) (lf 3473779) (lf 11342651529) (lf 11342651529)) (node (lf 11142328850567662002214) (lf 7084387492795500675124) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 114362497499206) (lf 14698586323) (lf 14698586323)) (lf 140203773452495)) (node (node (lf 14295670941) (lf 878304193461829676) (lf 14295670941) (lf 14295670941)) (node (lf 12416524441) (lf 96766150443016) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 140750105870396) (lf 68725718556701) (lf 68725718556701)) (lf 70926889607277)) (node (node (lf 87421577519247) (lf 15436636262) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 140746884644876) (lf 12953575611) (lf 12953575611)) (lf 123709958095056) (lf 141304358969569))) (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 1008916278968844328) (lf 128104984289447) (lf 128104984289447)) (node (lf 647179) (lf 96767358402586) (lf 647179) (lf 647179)) (lf 136904835899561)) (node (node (lf 11611119757) (lf 702645114081869848) (lf 11611119757) (lf 11611119757)) (node (lf 11215908654132681343016) (lf 1035945575461994582) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482325) (lf 127558247841886) (lf 16443482325) (lf 16443482325)) (lf 137455329886418)) (node (node (lf 10671546503) (lf 1026927929504596020) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 108860778528776) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520916) (lf 122059750096976) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304224719069)) (node (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705568816) (lf 8560081960708442816524) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 59930162520133) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3178845) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 125355600674856) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747535) (lf 1622086) (lf 7449747535) (lf 7449747535)) (lf 16040943843)) (node (node (lf 14027202703) (lf 864776899690758172) (lf 14027202703) (lf 14027202703)) (node (lf 12416622757) (lf 126458870415456) (lf 12416622757) (lf 12416622757)) (node (lf 8120885333) (lf 122056797306916) (lf 8120885333) (lf 8120885333)) (lf 16443547861)) (node (node (lf 85232590957989897410068490) (lf 1135014321366990912) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723570810909) (lf 9445615746041636225032) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195735) (lf 8560172052492199690288) (lf 123710025195735) (lf 123710025195735)) (lf 70927023726687)) (node (node (lf 125906229436579) (lf 94568469331996) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 108861181181966) (lf 1614019) (lf 1614019)) (lf 130307766132933) (lf 3326223))) (node (node (node (lf 4765048839) (lf 3539303) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 9298023798844391161900) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 107764756545596) (lf 14966972559) (lf 14966972559)) (lf 139104127590573)) (node (node (lf 10403111059) (lf 13087522846) (lf 10403111059) (lf 10403111059)) (node (lf 4362543157) (lf 6493884492663606050824) (lf 4362543157) (lf 4362543157)) (node (lf 14967087323) (lf 107763951239216) (lf 14967087323) (lf 14967087323)) (lf 2056315)) (node (node (lf 12684861595) (lf 14362894422) (lf 12684861595) (lf 12684861595)) (node (lf 139100905971885) (lf 8559928838321111941132) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 8707863110767084290118) (lf 1843297) (lf 1843297)) (lf 70927023841401)) (node (node (lf 1368103) (lf 9371909845535072895004) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 103363622961166) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 61029942616135) (lf 3178801)))) (node (node (node (node (lf 286727) (lf 3440961) (lf 286727) (lf 286727)) (node (lf 57727649128485) (lf 9150359772062875484200) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 9445732842930482954254) (lf 128107132035269) (lf 128107132035269)) (lf 66527500754985)) (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 131404458762415) (lf 9298023806540972556346) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 129755660517446) (lf 14698569875) (lf 14698569875)) (lf 1144045712696983726)) (node (node (lf 954862087250788484) (lf 1026927928967725100) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1414197357364871227) (lf 120955406614536) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 12839492372788973043740) (lf 122058944790596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889361469)) (node (node (lf 122608365592731) (lf 16912572540) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 8707601870102859120652) (lf 12819325103) (lf 12819325103)) (lf 140752589652176) (lf 141304224751809))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 1117002670025932840) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794255) (lf 103365099356196) (lf 1794255) (lf 1794255)) (lf 1117020816129425576)) (node (node (lf 9961593105863866925062) (lf 878300893584719896) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879702701) (lf 15302459492) (lf 11879702701) (lf 11879702701)) (node (lf 6376054855) (lf 129757942218856) (lf 6376054855) (lf 6376054855)) (lf 8389566565)) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 127552476479496) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232471708) (lf 127558113624156) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224522429)) (node (node (lf 55528357437477) (lf 9150548914451132366872) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197728441) (lf 8560172032700990390284) (lf 141300197728441) (lf 141300197728441)) (lf 57731139018789) (lf 3326217))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (node (lf 59927477755949) (lf 9372080988917983051816) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302181903) (lf 1900648) (lf 5302181903) (lf 5302181903)) (lf 68726792478821)) (node (node (lf 14027202697) (lf 963877533110681628) (lf 14027202697) (lf 14027202697)) (node (lf 16443154597) (lf 9298276029010826690656) (lf 16443154597) (lf 16443154597)) (node (lf 8120885273) (lf 6936768495413189017636) (lf 8120885273) (lf 8120885273)) (lf 2039929)) (node (node (lf 6862900449933387776138) (lf 136352864755832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557187741) (lf 8560280116893024223240) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862863) (lf 8560280138883256778800) (lf 140202833862863) (lf 140202833862863)) (lf 141304358985951)) (node (node (lf 99517145063557) (lf 7084360458003596869660) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 127552879132686) (lf 1613893) (lf 1613893)) (lf 128108474179749) (lf 3391773))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 846773498580074636) (lf 9150539918246993887276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 184724396580942) (lf 127555966140476) (lf 184724396580942) (lf 184724396580942)) (lf 1135037413930598572)) (node (node (lf 12147957907) (lf 878300894658461736) (lf 12147957907) (lf 12147957907)) (node (lf 4362543129) (lf 6493893499862860808200) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 122057602613296) (lf 14967070931) (lf 14967070931)) (lf 8523833435)) (node (node (lf 121508719730843) (lf 1026943873429831776) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 90169349013516) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338129) (lf 9445723872015111913552) (lf 6510338129) (lf 6510338129)) (lf 70927023808577)) (node (node (lf 11342766243) (lf 136349911810076) (lf 11342766243) (lf 11342766243)) (node (lf 12027736546106338197510) (lf 127552879132686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407277777123) (lf 3326257)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 102265856147496) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044949476249747652) (lf 103364428267546) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1621361843598311464)) (node (node (lf 1171595) (lf 3416479) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 9150593972437638709312) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 51132995625029) (lf 122059750096976) (lf 51132995625029) (lf 51132995625029)) (lf 9372022478413690945710)) (node (node (lf 5838675991) (lf 1116999921515298860) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393243) (lf 130851011411976) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 114362497499206) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658419772)) (node (node (lf 999886538786652302) (lf 1144050657881211000) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 114358605185036) (lf 17114325167) (lf 17114325167)) (lf 15504023779) (lf 1157564759124410560))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 128104984289417) (lf 9150539916047970631720) (lf 128104984289417) (lf 128104984289417)) (node (lf 1925315) (lf 122056797306916) (lf 1925315) (lf 1925315)) (lf 1925227)) (node (node (lf 11745353871) (lf 1008889888743620632) (lf 11745353871) (lf 11745353871)) (node (lf 12953460909) (lf 16644636792) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 140753327095916) (lf 118211661586583) (lf 118211661586583)) (lf 7852433461)) (node (node (lf 12416393353) (lf 1135014320964337722) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 8560081958509419560968) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 130857722298476) (lf 69825498701855) (lf 69825498701855)) (lf 139104127525053)) (node (node (lf 88255274414894044227608610) (lf 9371657643955939688476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151800) (lf 8707863078881247084556) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 107598678076773038304280612) (lf 3260685))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 8264952087519248678956) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448519) (lf 107763951239216) (lf 14027448519) (lf 14027448519)) (lf 1639378441399517284)) (node (node (lf 114361021612172) (lf 13087506460) (lf 114361021612172) (lf 114361021612172)) (node (lf 1564857) (lf 136354743648356) (lf 1564857) (lf 1564857)) (node (lf 8120967193) (lf 8117360116132747804708) (lf 8120967193) (lf 8120967193)) (lf 141303956283625)) (node (node (lf 8043618172539877081226) (lf 1008922877850550356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021037) (lf 9445732839631948070920) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612319) (lf 8781713131959281877052) (lf 140202699612319) (lf 140202699612319)) (lf 140204578824383)) (node (node (lf 125906229502117) (lf 9297996768450533867548) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910645915652) (lf 90169483231246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 134705543946405) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 9150593961442522431532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 22549364817) (lf 108864805060676) (lf 22549364817) (lf 22549364817)) (lf 69826438324271)) (node (node (lf 14295670931) (lf 963877533915988008) (lf 14295670931) (lf 14295670931)) (node (lf 8120639513) (lf 8190993954647226564616) (lf 8120639513) (lf 8120639513)) (node (lf 16846119067) (lf 140749300564016) (lf 16846119067) (lf 16846119067)) (lf 16980598971)) (node (node (lf 121508719730829) (lf 15033983072) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592303) (lf 107761535320076) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 8560289170271767347292) (lf 8657838173) (lf 8657838173)) (lf 70926889394241)) (node (node (lf 11745419427) (lf 8264916051025648255006) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044231) (lf 8781442890692871716878) (lf 127008023044231) (lf 127008023044231)) (lf 128108608413863) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 105564391079976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044949476249731208) (lf 127553684439066) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 128108608659625)) (node (node (lf 1206988890263601156) (lf 3383707) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176664227982) (lf 138551351017536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 127558113624156) (lf 14832804051) (lf 14832804051)) (lf 2007251)) (node (node (lf 10268893319) (lf 1008901980485607470) (lf 10268893319) (lf 10268893319)) (node (lf 137451705688218) (lf 8117306057544056471560) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103322218709) (lf 129755660517446) (lf 139103322218709) (lf 139103322218709)) (lf 139105067180253)) (node (node (lf 11208532131) (lf 7822194189957278826520) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567473) (lf 129751768203276) (lf 70922862567473) (lf 70922862567473)) (lf 15504007331) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 123156577386536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1053962173398139018) (lf 140748495257636) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 8255299691)) (node (node (lf 11879440525) (lf 1116999920173121560) (lf 11879440525) (lf 11879440525)) (node (lf 11363716799950966136868) (lf 9150548947436481200212) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211594469526) (lf 107763145932836) (lf 118211594469526) (lf 118211594469526)) (lf 16712114357)) (node (node (lf 50029859676187) (lf 12886040640) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723839311917) (lf 7674728314962298044424) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664186958) (lf 8707709976285125509168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445872513899808129212)) (node (node (lf 99517145063587) (lf 6641602571436743295004) (lf 99517145063587) (lf 99517145063587)) (node (lf 565315) (lf 1163278) (lf 565315) (lf 565315)) (lf 130307497681093) (lf 3211535))) (node (node (node (lf 1543626759) (lf 3457381) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 8264979109117012951084) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 122057602613296) (lf 14966972615) (lf 14966972615)) (lf 1639378441399468076)) (node (node (lf 1234031379621265427) (lf 109961767116830) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1564823) (lf 139654889193596) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 8707709969688055742500) (lf 6376104027) (lf 6376104027)) (lf 1153058410180968632)) (node (node (lf 51131384569883) (lf 1135023667417153620) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557073053) (lf 78074720927756) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 8560289157077627813956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153061709118423230)) (node (node (lf 8412490009117514285188) (lf 13423050780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276696404162) (lf 8191093037137563779086) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9003056068993060733092) (lf 3408175))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060943) (lf 13423198254) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 127556503011396) (lf 5839167571) (lf 5839167571)) (lf 13503584176538449985582)) (node (node (lf 12147957893) (lf 1116999921246863400) (lf 12147957893) (lf 12147957893)) (node (lf 16711622837) (lf 7231817306008113594376) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605853) (lf 122058407919676) (lf 68725718605853) (lf 68725718605853)) (lf 16846250171)) (node (node (lf 52228882882575) (lf 1035953271707844708) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 122055186694156) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490653) (lf 8781713150650979549278) (lf 141302345490653) (lf 141302345490653)) (lf 14167680481138641207360)) (node (node (lf 15503515783) (lf 1117002669354844190) (lf 15503515783) (lf 15503515783)) (node (lf 8486466154191170060422) (lf 8707754993589701623822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071984270166999238) (lf 3473719))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 548869) (lf 548869)) (node (lf 57727112241161) (lf 8264916056523206393896) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 8560289127390813863950) (lf 128107132035271) (lf 128107132035271)) (lf 1908841)) (node (node (lf 13490135177) (lf 3539315) (lf 13490135177) (lf 13490135177)) (node (lf 97318524477583) (lf 9297996781644673400884) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 120959567364166) (lf 14295916691) (lf 14295916691)) (lf 140203773452463)) (node (node (lf 810733705035399300) (lf 878307491996762156) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711622825) (lf 103363220307976) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 108864805060676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727732019293)) (node (node (lf 122606218076311) (lf 1135033563021803622) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575599) (lf 90169349013516) (lf 12953575599) (lf 12953575599)) (lf 140752589668572) (lf 141304358969537))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 101716705222821) (lf 1026930677478359080) (lf 101716705222821) (lf 101716705222821)) (node (lf 876635) (lf 114359544709146) (lf 876635) (lf 876635)) (lf 128108474212521)) (node (node (lf 774704907278172292) (lf 878287699444989976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369121227842879528) (lf 15034024032) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443416773) (lf 129757271130206) (lf 16443416773) (lf 16443416773)) (lf 8389599349)) (node (node (lf 14429708439) (lf 13087703092) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 114358336749576) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197329564) (lf 127557308317776) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304224719037)) (node (node (lf 24741763391523) (lf 8265096191712208519192) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115691421873) (lf 7305757406889440149516) (lf 106115691421873) (lf 106115691421873)) (lf 59930162520101) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3195229) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 126455112319016) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 1704016) (lf 5436465167) (lf 5436465167)) (lf 16846282987)) (node (node (lf 11879424137) (lf 109961632899100) (lf 11879424137) (lf 11879424137)) (node (lf 16443187381) (lf 136354475212896) (lf 16443187381) (lf 16443187381)) (node (lf 5839167513) (lf 127554355527716) (lf 5839167513) (lf 5839167513)) (lf 16443547829)) (node (node (lf 102815008792731) (lf 1638539) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570745373) (lf 8117459179931387346952) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862875) (lf 8781532981377116962864) (lf 140202833862875) (lf 140202833862875)) (lf 14093889002893577404478)) (node (node (lf 99517413531813) (lf 9297933718055750565916) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 114358739402766) (lf 1630403) (lf 1630403)) (lf 130307766132901) (lf 3391763))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 1008916279237279788) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714383) (lf 108864268189756) (lf 16040714383) (lf 16040714383)) (lf 138554371817700)) (node (node (lf 14161207443) (lf 1144021518340046878) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 8559919828922833928200) (lf 3825639465) (lf 3825639465)) (node (lf 14832853203) (lf 108863462883376) (lf 14832853203) (lf 14832853203)) (lf 8523849851)) (node (node (lf 14832345243) (lf 1117010368419266646) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971869) (lf 8781289767206029213708) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338141) (lf 8781650087062056714310) (lf 6510338141) (lf 6510338141)) (lf 70927023841377)) (node (node (lf 3154452519) (lf 123155772080156) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 107761669537806) (lf 1630279) (lf 1630279)) (lf 57731273252903) (lf 3211569)))) (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 31338833158153) (lf 9297933724652820332584) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 8781713106670514438158) (lf 114912455598217) (lf 114912455598217)) (lf 66527500738601)) (node (node (lf 122891) (lf 3449251) (lf 122891) (lf 122891)) (node (lf 131403519221903) (lf 123157785346106) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 130855172161606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1076488969238724782)) (node (node (lf 954862087519223940) (lf 11543863340) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11585104751533025091610) (lf 122054918258696) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492374438441811996) (lf 127556503011396) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68727329366109)) (node (node (lf 122606218043535) (lf 16913031292) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325087) (lf 96766418878476) (lf 12819325087) (lf 12819325087)) (lf 6913040483) (lf 141304224555201))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 1135017068535447592) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925327) (lf 107763145932836) (lf 1925327) (lf 1925327)) (lf 1049465172316979368)) (node (node (lf 9961593105864873598986) (lf 878307490654584856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702697) (lf 1117018065336205412) (lf 11879702697) (lf 11879702697)) (node (lf 5839052823) (lf 130857453863016) (lf 5839052823) (lf 5839052823)) (lf 8389566549)) (node (node (lf 1677910025) (lf 1035935129162006586) (lf 1677910025) (lf 1677910025)) (node (lf 33539064438813) (lf 7231916385199915925512) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 130856648556636) (lf 1826911) (lf 1826911)) (lf 139104664527069)) (node (node (lf 55528894308389) (lf 9150593950447406153752) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728433) (lf 8117459182130410602508) (lf 141300197728433) (lf 141300197728433)) (lf 64328745918533) (lf 3178765))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (node (lf 59926672416781) (lf 6862999537914772619308) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 1933420) (lf 7449862223) (lf 7449862223)) (lf 59930565189677)) (node (node (lf 96766553849992) (lf 1008892087766876188) (lf 96766553849992) (lf 96766553849992)) (node (lf 1098981675520925860) (lf 9372063005305799114848) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120967253) (lf 7231916400593078714404) (lf 8120967253) (lf 8120967253)) (lf 8658034793)) (node (node (lf 8043492070650799079562) (lf 138551888470140) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472891) (lf 8707854069482969071624) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 8560289146082511536176) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887647)) (node (node (lf 125906229469349) (lf 9297969746852769595420) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221260487139394) (lf 129751902421006) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 134706081079493) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025444) (lf 8265105209906579554348) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 22549241934) (lf 129754989428796) (lf 22549241934) (lf 22549241934)) (lf 138554371768492)) (node (node (lf 14295441555) (lf 878304193193394216) (lf 14295441555) (lf 14295441555)) (node (lf 8120705081) (lf 6936615357632695353352) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 127555160834096) (lf 16846151899) (lf 16846151899)) (lf 17114833147)) (node (node (lf 12684861581) (lf 15033171979) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 1146892) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838175) (lf 8707863116264642429008) (lf 8657838175) (lf 8657838175)) (lf 70927023611969)) (node (node (lf 11745435815) (lf 6346436652957855711262) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504384708614) (lf 130851414065166) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 128108608643271) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 89464347826477860678582308) (lf 9150422822457658785832) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 936859236700815496) (lf 107762474844186) (lf 936859236700815496) (lf 936859236700815496)) (lf 1621361843598295080)) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410598) (lf 9298167925027583557696) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820741) (lf 129756331606096) (lf 6241820741) (lf 6241820741)) (lf 1666398940121808978)) (node (node (lf 5838725143) (lf 1135014320024813612) (lf 5838725143) (lf 5838725143)) (node (lf 104466222637210) (lf 140746616209416) (lf 104466222637210) (lf 104466222637210)) (node (lf 139103053766869) (lf 120959567364166) (lf 139103053766869) (lf 139103053766869)) (lf 141304224768237)) (node (node (lf 999903581552459926) (lf 1144052856904466556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 120955675049996) (lf 17114325151) (lf 17114325151)) (lf 15772459235) (lf 1157564759124213952))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 8265105207707556298792) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925339) (lf 127554355527716) (lf 1925339) (lf 1925339)) (lf 7449976939)) (node (node (lf 13892837519) (lf 1008913529116033048) (lf 13892837519) (lf 13892837519)) (node (lf 12953460905) (lf 16913072252) (lf 12953460905) (lf 12953460905)) (node (lf 122609976533143) (lf 140753461313646) (lf 122609976533143) (lf 122609976533143)) (lf 16980582645)) (node (node (lf 101165338640520) (lf 1144021520219095098) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977629) (lf 7231970428395444469768) (lf 35738221977629) (lf 35738221977629)) (node (lf 52232909938719) (lf 140753327095916) (lf 52232909938719) (lf 52232909938719)) (lf 9445872513900345131228)) (node (node (lf 88255274378863047984037892) (lf 7084306414808068325404) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151792) (lf 9445777877827245113356) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 130307766132963) (lf 3293453))) (node (node (node (lf 1006706695) (lf 3342687) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 9297969755648862617644) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966989007) (lf 108863462883376) (lf 14966989007) (lf 14966989007)) (lf 1639370194860933164)) (node (node (lf 114361021612168) (lf 1116978478823964700) (lf 114361021612168) (lf 114361021612168)) (node (lf 1515687) (lf 136354877866086) (lf 1515687) (lf 1515687)) (node (lf 1549304248956272724) (lf 8191147092427720228900) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 136905641238713)) (node (node (lf 1286173) (lf 1026937276360065108) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 9445777875628221857800) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8191345268403510935620) (lf 140202699579551) (lf 140202699579551)) (lf 140203773386943)) (node (node (lf 125906229436549) (lf 105563585773596) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 6493992582353198022670) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041039229124) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 9371954890327439704108) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 114362363281476) (lf 14027448521) (lf 14027448521)) (lf 69826438291503)) (node (node (lf 10537345157) (lf 1026927928699289640) (lf 10537345157) (lf 10537345157)) (node (lf 12953526453) (lf 84671522357256) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 107764756545596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816747)) (node (node (lf 990895282651873420) (lf 1117015862219309152) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 108861046964236) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313297) (lf 8707863122861712195676) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 15503515811) (lf 9371720695450234617886) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489772093634) (lf 8117414147233648443406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 131407143526599) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 97318121824421) (lf 9298023796645367906344) (lf 97318121824421) (lf 97318121824421)) (node (lf 647235) (lf 129752707727386) (lf 647235) (lf 647235)) (lf 136904835915977)) (node (node (lf 1206988891270258698) (lf 3441023) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 129757136912476) (lf 14295916741) (lf 14295916741)) (lf 2056419)) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 96766150443016) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 130855172161606) (lf 123709890928797) (lf 123709890928797)) (lf 139105067180221)) (node (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238779568176) (lf 130851279847436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15772442787) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123400) (lf 9150593959243499175976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695823) (lf 1441840) (lf 1695823) (lf 1695823)) (lf 16040960235)) (node (node (lf 14026924173) (lf 1135014318682636312) (lf 14026924173) (lf 14026924173)) (node (lf 1387172460931514421) (lf 9150593983432754987092) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122060220711062) (lf 108862657576996) (lf 122060220711062) (lf 122060220711062)) (lf 16980549861)) (node (node (lf 50029859659795) (lf 12885450816) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723839311901) (lf 8117450172732132589576) (lf 68723839311901) (lf 68723839311901)) (node (lf 105784551419033653416149022) (lf 8781496952580097933360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9335178535360133824700)) (node (node (lf 125905424130211) (lf 6862963500321660567580) (lf 125905424130211) (lf 125905424130211)) (node (lf 581699) (lf 96766553096206) (lf 581699) (lf 581699)) (lf 130307497681061) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3359079) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511117) (lf 9297996777246626889772) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 127555160834096) (lf 16040714439) (lf 16040714439)) (lf 139104127639781)) (node (node (lf 1237139) (lf 963877533244899358) (lf 1237139) (lf 1237139)) (node (lf 1368215) (lf 76974940848136) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 8191237164420267802660) (lf 6241869851) (lf 6241869851)) (lf 140754200461496)) (node (node (lf 51131384569869) (lf 1008923977362178134) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 6936615359831718608908) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 8191291226307494019142) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153061708313116862)) (node (node (lf 8412526037914533249156) (lf 1117002669220626460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 954873085387358340) (lf 8781388847497343172622) (lf 954873085387358340) (lf 954873085387358340)) (lf 9003074083391570215076) (lf 3440943))) (node (node (node (lf 1188972292462395396) (lf 3359091) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049777679) (lf 123156980039726) (lf 61026049777679) (lf 61026049777679)) (node (lf 6107603027) (lf 129755526299716) (lf 6107603027) (lf 6107603027)) (lf 13503584176538181550126)) (node (node (lf 14295441541) (lf 1135014319756378152) (lf 14295441541) (lf 14295441541)) (node (lf 12953526441) (lf 8117261021547782684680) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 127555966140476) (lf 68725987057749) (lf 68725987057749)) (lf 16846119099)) (node (node (lf 52231030431759) (lf 15302418532) (lf 52231030431759) (lf 52231030431759)) (node (lf 4228243487) (lf 127552744914956) (lf 4228243487) (lf 4228243487)) (lf 141302345490641) (lf 141304359002361)) (node (node (lf 8486285992611741450374) (lf 123155906297886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 8560226076996030562318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071984270166999206) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p32298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a42767ce97031e3b3a3d5c03d1d120272041c8890f560206041800101013b96206847a9dc7125c7144ee185ba0eca76cc3c51db2149270ec4a109363b2220fc03d084a107c294852502ae124470e80a09db70f1476d4edf8946149276ec11b1b0d3b6e02883e49db3128424d8ed09c471d3c7114ed78f2e1e4c18183b29dab156409384bc9da713947634ed19d9210f2767c4e50afa1d3c2928ecd9c421562765c3170e013b2632386450d493b1e0b885289d8b015403e4e9d812a3a72711ce230ab13b0e0ef8d61858a0b826afcd671ac2113c6af4d67888a110c6b34e0389ca3a5c701855e9d83025c21e4ebf842601fa75ec12d02113aee3ab855e9d731d3c3484eb784e6271275ac74f1d2e1e5c2af87990de61adc39f4eb38dea0c62758c3cb0d493abe18083b29d5b128c0844eab826a0b82754c6fb06313a9e1e2840f1cc93a9640387b89d471d2c34848479126211a750c4691d3f0a7c06c487190e236f42854e9d81723a6e03380d89d2f13943a78e969d33139474bc57d0abd3a5636087389d270f1402685cd07c13a4604b80e10e813a3e01a8d529d1b15e423a4e8b81c213c40a74e898f72201c41f84749d0f00d404e4e8588ea3a0e1558e818fd620f26a9c4231ce134fe69f8e810496354a740cd551a7f093c12b8d3e9cff08b404547c981361ebc3d8889111261f243d48141001601fa73ec6d70d4939ee01a807e9cf315cc63c4e778ae62dea393c04701151c6e38d87270d4939d6036840507f539ce1068dc89ce339ac04e4e6f8e22095c0af8e6d8cb2363c04f4e6b9b1e1962734c5731935371e01a82131b8d35e62f8840307f535ce38186589ab715e46ad47eb90aa1faa6b6c83f109a11b421085089ad335a46b6856d0ae635e26b6cd691ada159c6b94d698ade15e42ba8d689ccf009c00c80a6846f08dc09a808a9ccb014425183de9cc707a46bf4e6190aa21ca72fc05307c5158618281368abb1584216855c9cbb10bc21b855a9cb7048c25d4dfd872237f21a8c351059e0c5c02781c101c200ca4c6c98d1311396603e87bb8f7622443d34e5796e2056c62d4e5580ae394e04e87b111261ea403e4833906610a2728c815106d393e01e8e4d813a392e2368e498f72201c41f4e4785fa041a722c38f062d390e3d98e4180fe38fe44487aa9c7b0a540fd868a9c77224c4364e398612367a44ec097012a0e24093819291370b6416a81929013202444e889a9c6f024c71ac09501a938ce270817b028138c616e83b89c5f1ef440ac893102938b640f886a9c5736443d74e29877a389e01e8e1d013538963148a349c47049c710c4830979387e1de809d1c3b0f4470dc7b9100e207270cc82311121efa44cc84f112220d2407c80f102222623f9c88f0fe5385e04b809501262df45b4817b16b538560ad8af69c2707cc3004e118b6e1a920ccc199057d383e31286dc9b330e54347493d92e226243bb893c8fb3085c1698d990fb128de1698a370f9d381e1c88e069c1b1bbc3ac4e0b812e024c0138017021204341b38176931b26343b9893c9c130b5c14a4e07812e1bec18e488d911e2232702c6bf0e75380e377873883331fc44454195832a0b740cc4e018d861bbc39d486390fa218a43fc6bd05fa1b723d2c7a510fe1a5a6ffc5950c011fc644a87f09bfb1bec3ae47f78f4a1fdc1694dfb901a1f6e44787da9bf31bbc352439f90120e7a678c6fb0d49268e65c8cf104aa2e3a375c25719c50c36375830c90bf217c44e87d885371bbc3ad429985320b6c14d499d9346133c4ce4df7833a07fa3a0c4eb029d1cf63a086990e7937d637a831a9be7047c6f8c483097537be34f85d89bdb1b0439f4deb874a17861698d991011176e0fb859d0bfd0eee2ed869b0bc10ede1dd82d5076d37a61838de78d761b826f2ca9b15b21da456d4de381c2053a6f0c6c50bad377e1c5875c9bbb0c1411f4ddb903621a630987a38f4621a26eccdc31b8a21be43788179112205a6ebc3030dc5375602683e094770b4c3ef8a37911e1fea1fdc3c707f528d618386e294671a6435084a8935f047c09b49ad8e9e15fc34884370ab109060f98602847b08f416b824093530c1c37049a7934e26a44d684c3135d28c618486e0935726ac51d8a3f098628d24d5c9ab146e131451949ab8992133c51849a7934a26ac26289a6934b132426789a49ba707ec6e8c5950bfd373e35c86da9b9b049c2ab83971b9712ec350875c9b9300ec1238dc7813a1f9e15387b111261f9a6e2c3bd0b5200e41e947a1813a1ecc3d0881707a5370e2d486569b830bdc1da4dbf8f6a36f643c884a9b770ef42d983d29b730ef42d9803f07a536de33386f90d8212143524db5806e084403f4db3806200a422c8db18c7e10f23ebc8550fad36be27686a49b5b18fc3344dab80c236a613e80ac9b4f13c421e4d8d8076363404ec08d0139369601f8da38416368602d807e9b3f1adc36f40ad811e02b26cec8951101207e448881e9b370b4c3f78d99913a1fda6cbc061015936563d78d9391221eea6c8c8910f91363e43988550f6d36360db87b30fab22243ea40f78b56195a075c0eb01ee00ca6c5c1f305c1362623380b883a306fc0e880329b0f0c0409b4d858d0e07ec3024ad795ae360e3058a489b0307cc2ff4233823e12ea112c233044a0b826bfc58f0bd107260dd81c90065) (ReplayFast.packedGroup 6 0xef43d0488788ce306a442c6471d4508de02182369107118c75c4881812238ca43ec4d513490f461de83d087ab0ef41ea43cf877a0f3a1e9c3bd07a505160488144828702440a143e9877e0fa21f7c3bf07dd0fb61df83ec90f318246c1414181220502057c08f015d02ae04780aa87d70efc1f5409b811a026a04fc08d013d028604680a090ef357c2208d66905b117c6bc481188c63a5a402c81110091f8e40887e2900f223c41647c7911e1f1a3e2c8070f891ff644987fc8027224c00947d391261f4a42ec87d10b9219e44a888081bb225406e4801912a20023e6c8950f99215642a88a2909f21e445048439112219a420c8891081208e44488228ff322443fc479d91221e72418c89110ed20be448884e8d2f221c34b482d91061a5a415c8850d2d138e42184e2885320bc21447fd905a10a23fdc83108511fe6415842885a71ff416947c78ff60b4a3cfc7f905a503763e380dc80271e7c009479d8f3a004a6cbc44d011e365a794c04707c1396e2458e5a9c1f0c1c7074e5f878a397a3a0c0970e81054604b8150829b025c0a64153812e054a0aac09702a90ffe1e383fe87ef0f1c1fb4d89812a362205cc0950171053e04b814e891f0f2424740a78126029a1fec3c707f90fe61e383f88b430f2c2d043dd878a0f721f2c3c507c90f8e1e283e287c30f141f04f21878a3c826eac3c51ba93c9e248852690a721e44294f258bf607fa791c8150f513c8602984a10baa0f9278fc45f08793aa62748ea89e3b10b42934f1b850e37da43dc85510f53c662dc85c90d493c5e1e2841b07c13c563a2867c9ccb0f147324f13809e07723d0c03d04aa16cc3d04f1180d23c42732c41b1cc93c260468f089e2301ac1704f0f9cf601f417887d88c231794308485f90be085a786c86f0cad3c2e263807c9e0700f47814f09806a3c0a783c3c51cc91eb640387ac9e07026c3dcc7b9100e20fc2374ef78d7e1ce2778c7110a153b9e02d8e7a9b3b0b4c34b8d9d0ff13b7e11782e083c709cc0edc1e30036076a767c48509ed3ad60c282e09d53139c3524d71807a1e826afcd5f0892112c6b84c1996f2056460c47ff85a620443ff47cb91261f2a649cc9302ba3062747c02d0219301617f83b2967718cc31885950c09107e20b862e87bf0f141ef40e5980a31142268bc1180a31142248c6b087e3bc420f8157012a3014622844b017e2cec6388d5509e2062c0a78021005e03a407284bd1b1210f434185629aab2dcc69fcc6902b6305259dcef1018602fc21f841f02ae3014622844b09ca15ec29385290d821c0c59d8eb51c052cee14f8d5517562cec69f8e8e883f30146228449083e33f2745c213010131ce3d487b191261ec220fcef1017e107a5c8c1cb047921ce1e4843c884b093c680441f980a2e446228ef1180a107c63784250846093c04f87b710aa21cc32c8e8b0afe31ca745c43f1d161094127809f08461edc42a88731d521962766c3c500a60f8275dc0351ded3aa614f87031dce31ce639870918d13a2e2258c70883f30146378c0517223bc460284e50af61094211824f013e1edc42a88730cb21c0c745841f18c93a2e2728ede9cdb025c745484b909621e440c4e2389ca149a704c6f90eb9378e38886588f9300d43e44c1b8ea20a4c3484c05988a30142248c4a980b3bc4622844b089a0a7c21f8e6d183615ec2bf8e23076e1cf46f180bf1809378e0ab8b691d52025c278818b029e054401080e901ca362425e82930ac61d4c18c4c1b853e378c7118c1b1c120edc39e8c05979e2f4c602839d15393aa65e4815f16b5306e0ab8c1b017e2da260dc4f1031602540a8855f1d763aa25b4cc1b02be05745b44c1b96f6056460d4e239e0632840af8b829bc7055c27285290a4e1b046f18e031c461ce435087531da93ad60c78eb50e721d4c766490191d2241c15089009d6b1d3c7664de389ca2f446f180bf1705378e04a815702b230840c58de29c133ad476783871c120eca767ceb50e9e3ae44d684370c8e157c1c4812707660c0c3c98ecf0e7d3ad63a78eb50f2e1e6435b873f0d4213bc76a48718846108438888709e0312f42ae4ecf8d3a12f2736ce6d188a11345de4e6d9de202fc7368c4e980b1c2c3888c049d6f12943528ec9079610f2736c24d1e0e3bc4622844d053e39b47808ecf03163ada780c42508462d6c7378bc89d9f093414f843f01863b3c2bf8f009d9f10942118ecf161a39bc56f4f018e9e157c2788eb782ee3ada767c24d053e0edc39e8ecf1d1e2e141ce827314c93b3e3858711194539b61268f071de23114226843f084a108c7678b5b1e022bac736857b09ca1c0c385852517a61d3c23d87930f2e104c35d83030dc13b3e2bd824d08463c24767865910e621543db84250186027c56f4ecf8af63b3a784c24d1d9e3a3c5b74ecf812a139421f87031d9e10fc381870b170a3b6420f8c829e0f31142258c509e0b0b5c14b4f03817e2f42780c29f00f6033a3f6c8070fd93bfe16281d89dfb120c3524efb8b46185a77cc5f30db20b82438c8710cb13bde1098da09103220434b4ef58092058c070810e9de7178c3164859804607723e8c8590fa13bc66228441188d3b1e3818ec69ddf0f142088e649dcf1d3c7734eed807a16a43d04eeb8a123ba6423883690db21b444988369dcf1e5c3c9830307660644149855f086e)) (q (ReplayFast.packedGroup 6 0x3dae7b587a6a1a7056c26f85089f53171c7d44fe58cde19a43788fe4a1a317146d650cf8fa20602865c7b1219620dc23650cd8c861904250849b0d49432e02d87af0f66207c71f807d09960faa863c447218e11b241fc7c5107d43263fc8834a18f20d46c98f0ea18b20d423550c3806e430680788950f3f1eb441f40dd802603743cf509fa13e0fb285fc7290a4940b62e9902ca17b174c78b50bb9d66055285cc823107142de232855aa16b195c859c86d112942c67e58ec8a15f195c856ce61107a11ba855c0352153195c6c7809ca14f00d4852c8952147392404e50a189be1ff284fc60b1b411f966c987e4a13b0f1c2cc859500660ff41fd845d1cb539fe09a8e7ea13715f42945073878e41ca84cc5f505c1425e278819aa12b07540854f4b80723d2a849c63f0d21424671783d2a11f062c7364f57809a3d5a83bc6c720ed3d0e06f82e08ff73d0c3fd508d87a6206c40e87d70f5a06dc006807ea117106c6ea508986321bf421e5087895a14fa842c7ad00fd420e2ca86a4a10313bc2769064a0ff07d40d1507d807e16cc1ea507b80c211340555079904610a275ec03907a201f42488ebc9f3b3e7421e4f5781c23bd47ab80a6a0ef075416750758b2a07dc0e181a29ff310447fc507388be3b42838c27d015d41be0a99013029d36a62298da8a0db0ba4369506b85be0a5a37dc5290a4e1b0437886a487231bec1c8875aa0d30e3c0a9506789ea13cc832c5bd0b9e1a92831c4c307d541860fb859d0345417e2028f06a0bb168c6c6505b82f23cda82cc127097d415e31b8656a0ab1afc2ec505389c2414622787f8a09f3fac050504d871a0c62825c29105260b82824c49d1fcd411e0c7904583220b82821c48b097941060b3903f81c2054a81ec43d02a61bf418c503b89ca149281cc7a90f623cd281bc0e3206b12cc24750338b9a3cca402c1c500651a5e4028696a0630b540cb502f80de01c41704f3d88963cf275ac1891d6940b612e81da9cc73f9c21e485f83d2217c731502b8cae18d421e50299c52158a813c02303bd40967648da69fff0f1c7ff4e3382ce38ca811c045011608a406a502182660b8280fc07705c140761c78318a03702ac6ca809aa0331cbc252852aa02f18fc6d3c0971b4d4056295815320270e3c75950118ba63e92807c2111b414036202805109460424087811b05f604da805c03d0b5240267f5809a9af3117c6bc50078ad6141a802c049014d400e2f8862ea00309a402580a69fff18fc78f4ffd848e02727fdc7291b3d3f3635e8fcc9ff317147944fe99fd2365a7f8c4ad1fe12a9625685e515493fde228817b015d3fd604b80e1020e06f40194ff3820e1b240844ff1889617941f44fef807a091c2d68fed813a3fae70d83d29fd31ef43d8809c9fcf190c7f2c6410d493f8e08381090d920b3a7f0c3ed04f2178c3474fdf8e06141a7eec82310913f6e25683ea9fb33aa4352864308793efe04a84670c7e171c7df4fd78b8a3cca7eac3c508793f4e35184ba9eff112c7bf4fd180a20f827e7c63f1e553e862288fa09f9b0bf436f4fcb81c6123a7e4c02d03b93f1e2e98ecc9f8b3e8c7734fc387da38646cb4fc1806a091c1058e870f6e1ecc3eb8e3f102e39ec04083d1001a04b4248811183660aec085c1110032042a7dfcee31f553ef6123820b1f773a1c6398e7a9f7300346c64fb7848602727dac03504223e0c7918e7a9f6716f42e783d71d5214ac7d8c65f08793ebe27986a49f5b31cc04e4fab8cce21ce397871d1d5221cc3524fa984ba08ac02781dd005a04227d3cfa31d753e9631f825d0cd13e8e6398e869f4305ec0554f9f8ba63cca7cec4ef0d493e6e39186a49f331ca43334f97880a174c7944f9580a6174c1f24f9387221bec3b04e118b863842415c5b510ba20aa7c8c77f0e75218e217866885a7218c1694f8f80de0b827c6c7030a193d4e2298f528287137c0a14f8b896e04aa7b1c4dd1ec53e26752809a9f0f0fac7c2cf8507a13dfe2d68f7e9f0b207c4094f838b5a0f4a7c0c1ad07a53dfe1e985e51026207c1f64f7d8b8e19a27bdc53f10a620927bcc8210f62026a7bbc6c10e753dd640f87a69ee717143344f718072205c7a54f6f8e9e15627b6c121024a00ca7b5cd9301553da626d852709220f4232dc7030cb53d9e384865c9ecb17c41fb4f638ace14226d3c4631b4d3d861ef8f5f8d8a17627aec5a309220f927adc7090cb13d6679183d29eaf042436381d505f60b3a7aac81307a13d4e02b8da89ea310dc3454f4f82b6027a771c19f1dc5219e3ab82e090c3219c4304f4d807a3d2e24b83d09e9306740194f47893e1a927a2c5c10baa1a927a1c87b0cf53cfe6c884df1e7e05027a0cd9109be050c79fc0110ff13cf62f283ec9e7721ec4134f3980ae01f279bc0e1029d3cd601a809a9e67014425183e49e6300f41e84f2f895a357a796c4031e0d3cae22f85f10d1d3c3e02b80aa9e13093c7434eed88be0fe2771c5bb0bda1682751c05701593a5e2308073017138ce07081089c531bec1c883189c4f09f46cb488182f6220400580aa9c0700b40834d838c6e09f433e4d798be20fea6b3c0731059357e03083ea9837015c3d78d93015926b601a8f0e934b118c70148a3811a389a450c4411e112256220846e912702347714891877a3bb2447c08d1c51222623189ac8f43) (ReplayFast.packedGroup 6 0x1f7c142522f8e5619aa916c38d062d48ae130866aa4531cd43355227878e0f248c652258d7628c2911ce191e79488616e84ba90af1f1442b521f86ba0eda90ec8470a151f963f282a8a10f1374843521b808a0b0c11681d8a4330a9c17582a8a42f05d4900521582d6029a7fec03b1ff9484e04e87b1242320dc881520f8e661a92905c4e508ae482a3e4c08d0f9148362948527087a1ccc390849d1d61482e2bd855ea4133d4c13e9206a2f711448bd52078fca0a9a900c04b240148163528ec907964422901c18901c240f2900c265014d47fe18282389eeb016c7ba8894a3fb120c0864e7f808a39fa8fdc1a300654766039883d23b221ec2138678a3eb47d405651f980c23cf2774cee90a153dae7b5807ca3ef3fcc254810890b3005442c51f58f8621ec33e51f38046176c1fd500f806e403a8f8c455081247be03683faa3db16542fe51eb888e015c2378f758f3e01fa6d0c05b1b423dd479e51e9859207628f3c0731af147960b2908ea3c708840ce81d8a3c3037c099810ca3bf056c0a051dd9b7e027a8edc5d10b7e1a928ecc461107a20d443d882f0a8214f40bc84ab01720ffc13c85e30cfd11ce2b48472a3af011c1f151d5883a115420c51d38e2218dc73551d183d2473e2c785eaa39b0d7c39e51cb88ce01cc2fb83faa13f00e441b88351072205440f8e3f213e0f4a6afc44508e120ae2268d5e8c7b18dc31e882aa39318fc8848e090879471e44f8748a2a345448ae51c58b8e470e1348dac9fc301846c9881f1fc202b28e0c03907a146fe2bc846ca273104479443dd88020f7231cc58f0b5218e44308d7e9abf207c6c980611abe02ac25591389f6b015c7da51bd80b60fb28ddc20b00fd46e6127809c9e4f055c7934d53849e354a425c3d11096141a8dbc127097546d62e3866ea36710041ef4f898a1621367c4884ca36315fc23d5135a26a02828d7c817079d46b6395866ea17f13942be90bea35744d404f51a988063b3280fc075203d469e0638416a34b056444051a3809a0f928d0c44b07d53a3e016801b021929d60278e8f03c129ae53a84d314d5467e0528272a33b021c09b519b8ade329a8ccc38b231d465e18c8152a32b20ec2364fb78f623eda78fc3c71e3d464e02b84471e1e1eec8b2519180e611841fc4f6588be3d928c7c3010769463608f84bca3170b7416a8136a1b7015c22390db00f9409e00a90269ca7015c01a8e52a3130fb485c846ea30f0ad41db5185809e04348c1c02d03bd4606255917f889a357a8bec44708d9020e04187b2a2f705ec7875179840202028bbc251014145d60b9810aa2e71b0439b51718a9e0e5c3af42f582ea029a07fc2f502261f1a077c0ff01de00ca8b7c4bb134d45b67a2916b80a60f92527c33b06820cbc54249c1949e29444de832113812946527832506562942532c25d2215297e02b8f6b00fd29662b6846c949f26fc527833714b1295e8b58a6514ae0c8452f516ba2d629641968a50a2d70c9c19c8a4ea2d309341248cbaa2cf00e47ac9164823b08444d54119823a04640195165807201f28b1c03d0139458622380ac9cb3111c02b8e590159457e1068a44910336446c98451110145762d483d2a2b716dc7544e2f9c5e3712804c03d20114566030910ca2af048c0194d3d8bda1a3a66ec5f707fd333612b82551999336666e8d3d04a2336266ec24b048e33728aac56d08e7110c2395153888e11ba8a8ce5108dd453e72883cea29b093c124824d1715452e21b8666a0db1aac8364e1f807a387a8a4c05700fd451e0ac809ea28b01d41fd4ac180ae443255fc04f020d2af630f86e0934f269c43e8abb9576132c2638abe95772af42688ac090fb134c43e84cd1575450e30d8dfe9e87013c7a18108955b28ac556860f156945063d7809ca27f116423d513d8c6e11143fc454382f212ac2a150c9a19211c289dc24f0cb144e60bc855aa26f056c26f8140a26b36fc2845133906e44a2898c4dd08861ff2897ce49222d44b63d987b1102e20dc1e8846d09221594296512b80c20fb2894c57308d9449e3a285409cd739ac050512590961432891c3d110961422890c3530215447e02d83eaa23b15cc24b846d223739441e8511982b6445e01e809aa22b1d7c3ac82d50d321b7a889c629135142a60fd85fe9bf713c40a846f3806607d417043a59bf60e92378c6f10de610f26b8c309026d2ace00a802303c12abe205806d1af12aae01d85ab215128b61de8d7094530ddc1d14a27955628b45148609144d2aae557860f0c1a2aaa557cab30c162aba888c8990a7937666e28dd9102e443e211883908dd4436223846f107e02b2885c63f0cd536ee377875c90bf1ecc3d888171b76217c1e9510989ca118c21e50bd80a642f2883c03b04aa0272882c4670d1d440e222846ea20320fc6cb50ff80b643f687c8f3ca1f71e8c41350f9a172225212dc25b014d43de2bb846aa1eb10bc72e8559072e1d6a42fc05b0f52208403e807f07da0bc442f50f38c7e199a834d0691e6d43c627290b6a1df10dc33450ed8e521e6a875c4370a4d43a62be8f6ea1cf127c7f350e5809205c405350e3894e3d1a86cc04d04c6171486c50e182c63cda86fc04d0b9a08ac1f2825b03b6041405350dd82f20c640aa50db8f3e11b286cc0a707ca148c33750d789d6054a86ac74f0b1a39727b7c4631edd))) (q (q (ReplayFast.packedGroup 6 0x362499e9044a6e7137c89e5371899a2592835c2dd20d54dbe0ef8031087a1a043164c378b6616a461b536d8bca31129aac5b326a94dae01f911ca6d311bc74082a6a6cf010c09980df02114d9672892d2a6c70b6c0cb4d9d8dd23672116c22d04420b829b0c16502a54d7e1628abea6bb077c0ee82c904e54d6e09980df02554d660c58b7ca6af05cc293510f9b7200fc2d98249102e443c78653558c6e3c329a9c0bb16dd4d4624b8c48a133102c11b909907f54d3e2c28aa69dff01141168efea69b0b248ba534b83224d261498e969ac302540b38e9101c2043c0c281891ac1378e1268de2a68f1c2c32c52399cb600ca80acef502c613ac872923920294d16164836aa6870a4c0c88d88a68344f441a4edf84463b7a99fc4eb0a554cf62f98df6a67703840b18108a67303840b28abe82d705ac2758150a66f05c4296530781224c1a92ec4f124b94cd62d982490cad4cce37d843ca66339fc170532f87120eca996c7331d51441631f9104a40713ac901504189d64102402c06700e610620ebc1d710093f2600c8fc8a657089c16281daa0a7312c6289053182534fe0a980e91fcd2da604c8b691a7d4ca692e8176a64f137c0ad850aa64b062c6c4932380420552990c4370cd54c7e638815f19414c7624184a8a637028470d83d096ab15a42bb8b54a633098498bc7350cdd428e851846ea62b2c5c2bb8b0ca62711142208c8ea5f71cd497d930ca62332dc987c57119514c361309228a617199c21b8524a613112c88f509f8882016c84f4eb988ca0a3c31f8eb8a60f13843fc5179859229d40ed812d22f14c1602d8f3c8243048408d8abe9823056c6085303809e076c0f08201005a2afc087812d0922020479191c0a603125c70f52ff88ca062c15680b8a0b7059482d52fd81c2059402782c9021d3ebe27a8faea5f710dc29452f983163a4297bc7b125d94bd61e892f39ca211d2978c44322394bbe21b866ca5db20dc2395203812a3a440b39202a5d7125c28752e99c96026a973c41d07f54b9623280b8a5c71b1c16752e18d321a7c2ee52df907211ca96ec12705c1051e1b5814706e14b6e3958dbaa5b30d6c0ed51058be2441296bc5ad255d3c562278f14a57b00f495e8894a3a739442394ebd82463af2806c25723a53fd60278ff49e8340347834f3f81223d02715c0911e7d29460ad8e2a949f293c5284aab84aa2aaa7abcf5723454b5622290f69eff00fc7bf4e6f811a39ba95dc25d25753cbe2268f2ea28f095c8a34ccd849e3332375c24f0dd521f6096887ca20b0a3c88252d3807e3e0a968c0371f053e2e03a8f8a9efb09747be51e1808647828f1c04523c544ae226912aa3a3182c8e851b188ae46c266ec45f19b92af635d8abc9ae3047c6b84f0d9e1a0f4a967c46503220e5405c525386b6494a966c78b1c714b2e02683dea593047c7104ee38c8a3b8a707c6b91c1d4b1e217866aa58b0b240ed52c3a57a11ba960c3c708794afe2758f1ea57b39441e952bb846a01142e381db1f4a07740ce819f0cde1ca495d802325694aee20586051f9a18b295ad2b501154ae608d819aa56f1c0c29552b59c7218ca959c0450462171c23d808b0c6615ec2c0823306121a7436f52b18e6a488a957c3d323ef3944881453f89ba14fa44cc8990a813af608f84b523ed36660278ebc9b033664345461d8b2a18746c052ad807a4aae223911ca3d3013c8f44e5f8b9a397a793cf311e4e445a954c04d014d3a460b38e90a54f101479452a5881e3ca2951c4e920c94a8602d9164a53f11048de522389d605b42954dab80c211349118daa9b9309f46e4529d8d361ae494dc6050c5d4a6618486dea52f111c89452958b4636b2949c45507f14a4622e843c87d73c2c1f5528f892e3d8a946c0ed00654a2e289843c9ee33dc43d952898922387a6b0cf491ac14a1e1278890a50b10f4758c3c91d61421610990851b8940560b880e109d64054870528380724472940c2690cd949fe0b1908ea4fb00dc1058f74a4f71aec36d52799fc21e9a93bc00d036d3b461e2849b0a223b4293ac5a320ad49ce20692718b9a3b32937c0351d7631cc8dc526d877e137422487f88a9f1a3c34683970c8e153c3ae4f1780a23c5a935ce3f107244a2934c7430d15499e02d8c6aa4cb10342e283e0a4c7142422191959b7a4652899c15b1e6a1ec489951ab82b646aa930c047080a0f7a92fc211006e47aa92ec0e102a9496e22880aaa10b421440e5259881a3c1a92bc4830971414626e90509fb710347e846938b463cca346c693085e1a327a4c3c700ee3d22635c4491fb51a2634186890879305660a817b18d5355604b80930d532da46aa42f38d52183c17986d29c7b10ec21880951c7a0a6292ac2c903c1203e35d91128e2b203c38a525385ee494636182cea49f1e341818d9ea49b14842c6524b8d6e1b6a3f9c6c30e710afe3f982bea45b025c9165249872a1d7a1c6c38d0639491e1c68690a3eb114c8fa5245907e3fda8efce5108e138ae26f91df1c56027a44ec097012a065421c8431113a1e3c3c18558a487168c24883d49d5b005c0138eaca07300d402b903900fd49062d19008a47f101c6bc523d8d7a48f21d2c05d00be1f1a10bc2eb074a085a91ec2fd0dc148ee17e86bd059d3f862268fe0a4730d942955237887648d612e866aa4671d7434552318f8e) (ReplayFast.packedGroup 6 0xf49098c8f013a1ec441b87b3102e38fc3d7881f145a168c70f87a1079a4d747a58e8d082e0fbc6448c870c5e18cc4088191031e3be29b7d41527ea00f490994051d2e01cc23083cd18a217c49b7868d26ba155c6255405807a484c1478c50a7eb5054a0c93f50456095c12194051882311415c83af280e314aa0fd2a1112950161478c45280a3142a0ec78b1f994fd6a0a941904ae090c1e6941d27ea310474b807308c208ac62885f105724dbc34683af1b994fd6115803d27e95076115803d051e31449facc4127ea440aa0dc3af057150663d08c28a82f1344727541581320342a09c81f223d504627b843ca81f1c0c878509fa13e2252a06c70b2709502e42f887b107a440a992d3251e9550262b8846aa80f4a847465405a542440a6e5c5f11eca45143458d811b95500e12c82b887fb01b41fe54018e8a47d24d6c9ad01354ffe80f84b707fd4ff631b86549ed7015c7b553fb89ba141a9a0d34122054ea616493a8a7f30d4c0a953f7805a006c08753f5906e20541e985a323bd4fce2138506a007101c80153a9a75247a29f8c4e51055418e04e844700c21ebc7278e1f103e418a9f7c82124cd1eae2bc87aa9fdb168c7f651df84b24b124d6c45300ae1ebc3d98d931c7e02ac05689ad00f93d362b991df1e9918c622f85f10c62451499f8224a7db3ebc0aa48618dda218288dd11b08dd4fae3df88231e5d4fa601e93e7888e428a9f2ceb31c521e5a806c15f20194f8e0ad9038a787125c69153af8b961b0c0ed463188be17c46bc8631228a01dc36c82e1267f0a343a8868ca67318cc31885950bbd26b6089837f04fe26b231ec03d0c794c969d78812a6371ec440a8f269de7172c2dd86a487df124401e8c3d1922016c773807d0402131c82283ef1f9a3bca967c581227d459603983f8a1e300f429285290922055c98d503b89d605b42944f0b85924ce21f5c05b07d535862c0847a9aa7059c99f4c218af640ea21fd3c3097503960728c3e8223003408840838416020c7fe41e3a612016c78540e581ca311a0a0c4f126490396072803d189e46e43d888370f6638fc3d78d91049e4f8c04c910f214a428c70f910308ea108421f84431aa612442b284ff0e0613440f18c3b19523284647804f09ca14b40398d6102ae30840a090f10abe036425b92cf213105060398179031e06440a090990016459458a41e381ca00f462791b90f6220dc23a824f2146354c3818e1f09fe15942488443221e078c61a903b1865078e0728c4f049e387c01e91b90f6220dc23a85792146354c27f8443214a1ecc40b93e301324f946448c9103c6321a9aec4430ada393a0f1c04f007a0f4c2d180991022063c0c88edf26ba008c0f153e5955e03629f1c0e522bb313c01e91b90f66205c8ae8c4ca7c30564637539f81be4e7a1a7c385069e3aca9efc2131b414f7675a8e96a7b70f2c0cf803293d7183c4f553d983f6180a9ebc6bf0bbd4f563f391b890bf11149e2463d8882217a31dc63b0c794f4e17b82e0a7a3110c6be53cf8b4628b27dbc03d257a22542d188371f6e07729e6c24719914f2e24b91251e954c1e2279306a793038c25453c78d0e18b23fdc6370ff54f1631b867aa787120c08453c1888a44729dfc4ab02f214fa9dec2c502154eee2b99373218b111486253b9a2aa42e463553b790da11aa9dac24d0e2219729d9c71102ba142a326c4970ae60ef48aa8837102a19341e8800322614ec641c915481cb039462353af903e499a64cc39d19314eb62418233020d4eae30d83fea75300b455f53a78c6e112c3fc53798c6e112c3fe537587161d7a822c07d00fe04b410091849f3b3b247ce41e3a08a0b149ba81e281cb4d4c0729378a56f4adc32c40e581ca30fa9d0c2790d19481638c872524094e0e37e831aa6df0fe41ff85f108394cde2fd83fe9bb3125c2b992f481cb0394627910f185103966278b0301ca4e0c6ec84751d8f15cc6244dd988ea159423784430846440c90b8dd9195231c4272824d266e470440d8e611d8e196299bc4912731376690b84750aca11bc221842300964e8440d8e611bb231346208c4b049a3a3432c8c5326de1c0c99b4dd99bb24e961268c40a74315942308073238212449d285f107fe05c49d08526a74b47042488dc5194a05c47115383960620dc9c1881527473d2c6245397a23a31229c1cb03189e03949cb8837102a47042488e3b106a0ef46288637202a35cc9c18c12a72f20dc40a91c1092238ec2308073009602549cb53a189ca26ba9cbcdc5078e31342f883ff02e226bc2729397221103969d0889508de11d407292170ae6321a9d0cc45254320dc40a91c1107238fc41a881f0882447c26392a0a73f03840cb539d902a3d2a9cdc44122394dbe03984610be20ffc241809509ca4d2c3a784b720e61a3476f85cb0daa1b249b7539982e2149a4d7ce5b021e042417d89aea72f18d46b9d0e526fe090c6b9539584de43929c9c19f0b414e4631a8f1ea71f090c872537381224dca9c6c57308e94e2e2b48b0ea137139484d53898be20ffa9c3c24d0e224e1631b8658a707136c048913c8c9b109c40a8847079e193428353818ea61c029bfc1710a554df6087802d03c140fe0b1903ea6f7093493a5379a6a603629bbc81523814dd60b982c907a20f4c24885a3269a043c1829182a6bf04d49af5045a096)) (q (ReplayFast.packedGroup 6 0x208c9d852cd888a4b06851800121f9243648181af12194aee3508738a527162c565528599ee094465e484390da415a309c613108620e28fbc03f25ad36e68fb8db8a48300fc9aa520f8ad22df28eac71d0e5e198c9425097825a13626bfcd7f198d0fa625683e895f300f440a8af907a5418e272857d20c540ee39a903aa0c71ca487850538a9612ea390c721241d400e24e80e3021137d6164804f1be93fee36284a90d4617727d4d3e1183d3d6684b81529e4f01847bf4e5595ee15ec3d788131e4d39460ed8fc927f1087e113821f05c131be637815f193d37d61e983d10b4612449be4db389be14326bfc25119fd2d56036840925252be62d1866e94b749046204a53940206bc52949f1888211b2379c6f303f20b824d6cb2104a22c623f1c66f26423d64294423782b62202075c0eb189908d68ea92c1083103ae3f180cd177a26b40758e1f27d24f0a075c9ad007a3fb44d6942f0fc603ac5de8c451ca2311a075d2bb046a010c1e3840b00da18bc319808b046e17bc2fa8e1f034612447fd930b0cce296c21d80ea8fc726b46d99405135a00f47f689ad285e2ef45aa8db3053e27c401e83bd011a02743d787b31b26207c40b83d3164a1134895917f20f6365c0f5837f15ee2be43fc86731afe21943f1828495f314dc5874af788ae15ec9f849f1a35a4c6401e8455080e11ec2bd809d1c3e06543d7849113e20acc3198b2b14b6055c4408af894b73ea4966906293e319bc4f885211bea270c52d813b15ed36cea178b55177a26b401e8e551d0e1ebc3d98e1f1c7e205c1e98db3135a3a1c3d98817274536ce2489003103e00f46d98c44a007168c8d6803d229208040968455080e400c23d86330af63ea429086670c6a0ef404690529b6711341f54b55a82e26b45aa93c31c3d2d56a0b8bbd135a36cca124b5196aa2d2c2b88b50a84b00f4a125417977a50bc4d6803d1fda311c2238e4f1c3e1594248930b0e52111c7278db30af22c5aa0ac2610cde1cc47f251ada0823a441c791ac830f061c17051ada6320c6475986430ccd432e22090ca9f533ea4085923b1f9a09848d650638cce402e21b852a981711146054e51807a418a6d9ce1f007a39542239416935b3134a178e51135a033492092bb177a00f497d8c46935b50bc1218e5104a20a7c5de942d009e08ac2e391b510c643bc0ee932b275e06740cf94151b6600f46288b03135a057c8058c48a85b3944920c2511851402e394900b1b3e101c848c6050c593d660ab92409c4715ec7114e51988239440668c4d177a50bc7ac815721213d66a178bbd1eb24246a16822b212150b6a169091a012090c14f85a31b5a42440d690391605424601e8b01135a30ea7acd42f28722ef401e943f040208aca1e8c29160642448a485a31eb150fea179439177a00f4a16943d18522c0c02b90910b4616dc2e183d31026364c7d780971e6e05e4055907b08a631147ff8c50a123015c1218dad21de314479b845302f2297c05581ad212150f6624943b82b6304aa1cc243262e1cd498685b70b864c84963843b286f10d4295849d1fb150d664f815b183d50ce1a9810ea863102c1fc4e51977a31046238243007a50bc72890090136168c3d893170cde20dc395917d189215dc6294e51848650bc01e81571ca24bee9558c489ca34c5c97d85a30aca0f4c728917ca85f18f4627542d8b8e477a979d2f307a550ae38b86a4a8531cd43365425a5562ca2a10c47317b9385670a8b0ca37f20d48df512788a613840bd9126a833364ca1253a18bc64e825e9c38b0d2118f65e9863d019a311a31ecbd3018218f401e809d0f6220dc8a98bbca80f130c8bf463d84ae18f462042898512508231ed41917a608a4a03863ca84f059479b540797a60304a0354259d22508e0bc907aa80f2f4c0669406a8430a341705407807a2f4c9e7822923be168c1e9881710722ef48a98c46a80b387c24b8b28a017358436f863297a72c0c1f7c3ef17a6031480553cf84aa30a2805c89104ae50645de8c411b8a20743d680571cf6080444882432016055c303864b079a4dba8bccd9f0dbe1aec2954ec3809e008c0378ec2a08b055c84750139d2241048098d5297a731341f780c5279e50641f7822b145a168ca02862f0c6600f404e87b31c7e387c24891790bc600f404e87af103e387c2488a2d0b46125c5e98bbd225631125e9c09d0f6638fc3db8e6108aa17c45e98057208a3f346b08c4897a72f045e48bd11ac250345e95405807a027470f84070f5e207c5de8e55098e45fc62253cfa79e0fba9fac7ad1e714f3e0628c4d2832095c1158243007a2ef462091df059247a42d1802d07a6402440e81570f5a2afc0968f3887df311c1f78b02a2f309648bc533da6ba329278dc073043e17ec78d53039e923ad21f7c3ef26062244626530387de090c12b9419267a4c0a9b7c04f0592477c8f4802d033e378408753038c9600f41e68c4d188216a46e2915120164abc95e881b102e108c223844302ae31446228e6110722ef46258e972696195423a818b0e06140c2b28c490a5a0b24981836f1bc21a7c18e533d807a09e45608c4d177a16a414792af18a11d060b6874087df0fbc623463da79e477a1f7c3ef16050ebe12c81db05720ebc7e643efa6de00f49fa809d053e181c909863d0f425054618822b07dd3be6038933c87df) (q (ReplayFast.packedGroup 6 0x82c59cc213198d2c6e59c820d16354afe3a194a8952f1db454b4ef9848e5222111c2231df12aee04b92be90fb21f455d4f5782c63d5a6c1c4531b0516fe2df94e2a6b702fca6e506981c241a281bc4ed206d01a6034935aa087049ca5c41238246410a906c17324194ace20992b28c7316bc31c503d812e40f27d9c3c51f65476622791d88df710dc37d54ff8dee10f2924ca7f24922b2aa7ec7bd0f623ff24e8c0e120d22742a7dc49f1e3153e63a5868a94b320d452c5407903e501aa7bc17921c153d6030874f08c63f0e348868b04f2178c7e154a3888e528aa09c533282542660369098a74f0efc9d35195a32a1422a79c47109223baa89dc4fd227553c601e90a4a9df173495354ed88223a4aa75d36508dd46ee01b91baa9d3174c8e28f16a9cf09a487253978b6e4e5aa72c04d28d9538e0cf94e18bee521aa6fc7cf0301537605e80e4a9b709f48864f3988de1e7c79c54d9880618c227dc83709f6357aa6bc63d01c93e0601c8e3f102e3e048a44d99902a38fc7e48d989b4b36943d487a71c7e205440f883907a2447c261846ca9ab20b400a946ca9a71a8c2ec54d184d219a2a67cd81052953363458d811c11532e0ab850ea9930134932539d9ea64e743de54c780a251b289dc6372275531613e8e72a907095431b9482a987373c93d8edaa983103489f54bf894652f602891b2a0e3114c83854bb87ee37c68a28df0a973152c6f854b7888e4544000910ca79b093c9e654b59f9a041aa59c6cf156952c60af9176a95f38648bf54ad8e8614f279dd1f91e7652ae2f28637089619ea66cc3950eb533366668cd8a9533794a548add8eda2b72a54c76515392b763b98adc952f1d943b58a96a40f481c056501589464052a53c4eb02ce149a340c68103f6296a7b9c4f51ee55296953840500da4274a4548a39146488aa51c56d08da42e479754a18b46468aa4fd1a3255219942954fdfa346199c2488fde8b2f011c79483df0d8a165c2ec549d88c61a3aa4dc643085e01b4930948509060fe26fdd3291bf54a462788097078e4a42a4cc26b05e940161359004a3ab024c872817123a9525e16b8a5aa6af15ec9ab441f89be107aa4ac01500ee37441f054938316157a841c4ed09de10dc231874f221619a434587232105524604992cb1c3b3874a40548f8e56442aa46c57f227d522e9538f5f24c150ce2aa8690a5cb056c79a51d5a3aa14a28cbc035014144660b492009ef7019c9724f1183ee167430048a382e60384a199040883f056c04683bd2232228c20f90089a7703040754cdb88a212b47bd917e999f0c0c35c87910dbd293e527824b048e336a527cd3b04a2333a4e8c0e126be025c51980451e222744080813305c208b40ce81df00661b1475849d181c228cc7f98f0b095212148cb49cd8ba64a924e0c9c1149e27444e583231399274619a832913a152261288ce2a4ab013c92a54878c821682a42d065254d520e3848e70a9030f14884454d85460e822a3c54d0a8e10f2a3fc729221551f60ad809a84b7012c12d525b80ae496aa3dc6bb0dbd51e631f8d10a1f343e494f5477807609545558423214551d6039846107f551ce2238ea2a8e318fc884546f81820392a2cd459015951b62e2840307c151ae395826ca8d3014c0ef54678152035274dce9b1b113a067408474a25b00f4804809d02ae44b2a32c5c50ccd518e23480d888431084891546182e61cd4272852aa8bf05bc954545d84263dd2286c4270a19516e01a90a2a8b3364c41a9128a8af00e4955545580a200caa29c28f08ce18fc347545188d21612a20c137020d4ebe13580a6a3f73f94397866ea2cb01cc23083c7012a45941fd8e5b0bea47ea9cbc5c31fb148e60398461078e025491c536180e611841e38095083a48e68b291f324714b1e11983fea1ff001c89e40098012003c89e465b8b46196c29250e789463ccc0b984e5206e3f5429585970e410f8e2d1849107c53dce070831526c1296e2cd85fe87df02f41f7463b807642921f7c0c116060fbc31d8c4687df0fbc5b78c47214e296ca208f730486014462785c507ca42ce24f84a71fc93dce01a94491851296e859824314b6313c11591b51ee63e549d790e6a167095c62046b3a1664e121f7cc4707de18ee87f8c4c87df311c1f78b6f188600d42259396883f1ebc35984950c761fe21f7c3ef012a107c9638c4e883f0fbc62380c107ce19c4a288b6f14b6107c6275451a14e2dba1f7c0c116de0fbc621515b806a484a271c7ff09c53df62e1915a883f013c115825d1efa171c32081dd033a181420f544f848247b4a26c5db03b9512e31b90b4a8930954909544781c205daa22c49f2829510e1e281730e6a3c1c2518f331f6610b42954e03806a0b24027805b1dce01f4100812d1c0647a2a20c22b0b9a477aa1fc77d109e20ea976d13125d950f60c580b8a16f13c40c590b6a8731cd457c54378e06143aa16c5a326154a8e27392a2a5af4b5c9335425a1960272a0bc7290cdd4c8e99180b8904b2094429853ca58f1cd40b98261262e4c3499092c70b6e170ca1b540589e2062c0a7525d831649729fcc037042236829f8c3bf09ba41e493353e98e124ff2716cf3d1c5a195a9f0c5970c914f0e08081daa7471e8c30a537d82b245de01d91769fa7176c0d18fd307fd4d562cb86490d3217627f8cff125af) (ReplayFast.packedGroup 6 0x3bee2668efaa2833f848a0559d8b463e62acdc05722921eec6d4559980a24992acbc5f1297520c613e886b10ea39841d288310fda20f46c182a90ede357aacac5731c99564e20892709db347ac886846f1e72081410788351b2602ac1bf81132461146628f85190a463b62537c21114dd564613190e4ab1f18fc9864fad80763eb48074e2d8c6e38b2ac6c2551d0d3b462508ed0ab174a942ca948aab13016c93c807eab0f15dc23a5585881a0f82abcc15702b655e2ac1c4df02b615cc04683bf08da20dc3d888470ffa027c328c651264d5216a42849f24c1411682284971e62205c41c8473189541162b984972b0200f404c846901aa10848228c12ab0300f40ad84df224555fe02883e5206e398aabec211187155ee20e9190aaf3423c60955778886312aabac63f0b0a220c2c64d9b86ee366cab55573872a1bbc6dd829b0e7651c439c55718efe36eaab7c3030db955b6181879128f555ae3588339057955a6789923aa2af1aec94c41298252455aab3ccd51c1a19aaa50c49129415596084810d059205daab1c455081211ea5b3c447088a2d9a635c06118d5558628f84a8aabf147425448338c6e114c419555d8456076aaadc60701d54f7e6ca925aa5cf01cc23092e69837306c7435207806a4f7a8e3ce871b1f363c82b46ed84fa114c90343a5888a21ac41888750fda364c13e8d831b5202bc154921906f2002429c83a50dda471aaacc4451b2609f46c18da9015e0aa490c86e706f2002429c83a5238d555e2b992be83330ba40cc555588023752aa9c44321455546416801508063d9432383df07c2120c78c4e638b9e398a60fcc5d183e316aaa7c7011d6155368059228aa970e1c15883b8aa930f7c2ee5547972e33ac1238cc2aa8b029c067450187161e1c1dc4221808a088227fc50109fd544e52395129347268c1248b86a79f0364a3780d495074f3c62745038a062a0a79cc4471e71550e21c8433006555069e98b9aaa6f010417a53cda79a268a110c2212a6d307660e8c9d02b62dfa5c4d00501b12b965728ba504222e2209bc085026d276e2c289da983f15a462c4aa9982605645b74aa3993e34040ae8c1e954315b47344501954214042828aa895432a842818aa2aa7f067c352553d81ca035a60bccf71a16057460b553b8712065a99bc07708be4cdaa9cc159182d54de0ce81dcaa6b3ea45c0553387de2c2aa98c2250c654f4e0758d0ea51f0ff41fc845f0bb527865bf8c1d02b231b227fc9d913c213fc4ed4f5998da30740ae8c9c9aab35544634ad79e9217fa56ac38b27a52ac64f2819293d3021c6c3460f8c1e262a4f2cf590299183e30788fa8c13182456b8ad493c7182c55849b5856a3c4a4d9c385063126c64d889b313c614ec4f449b38a6a14cc4f249b1936626c429889b4a51b0fc425e4fdd83ae4b8a0f8c0fd251907b60f881ec98d74a3c7ee8c6aaa5f42a41ff552d82f6431aa95c8952a5342e48bf5365a6ca4552341c4370ac6397434183950afe1d6aa93c6470879549601f92aa9dcb15fc77248439086440aa91c3f707f216540fe86a51ba213d43238f1eaa4340dc8b6551f894e45b2a8ed0651e65546e22e951989ca0f1404981711e66128ca4f852726fe15f43788ef6a9bb05eca6e54a5a73e3d0279ec061294a3cf2a8bc44d22fe53d425584371edd4e6625193989cab139472a55159b0236ea7f5c0391fd63a1a7e1c061089a3f0aa83c6db1b9e1adc333542b888e204c40b8d93103e20e483d917f0a6611b26d8c1c713a907b60f6803299ab1bdc3ac4421892e108488e4a3b89ca1ca485f85290922541a141ca3b05052ce604a84671b6106e61819178836b06d47f387230b8619ba0dac6690cd6170c2db942a800b06e400281b4963b545466a8b3916395456a8a8d4d04162d32a8ac20d04222cc2a89d51318f9504625391a29bdf1a646f745998b32068a9f8c54b20b12b4e351869f09ed291e1e68c372a2632b2522c44927e1167e01881a30d461a7c2cf94108d371a8c34d84a88c1b0f1ca8a46098c1a29143048a468c1b183c3068ad2aa27544c61c85ad18fd545622a843caa2716a42d58c2eaa23396c01983f5025212faa87c07b026d40160b79004a1c30c5c18c80e109ea40f2842c0392109398e1e290811cc5422627890e1207e063488c9088aa1b09a4859c5d321663e52a84d08121dd2a1644787b1150a5422a85d07b107e27c2a84c83713e1541e0ab888e9ef300d47bc912aaa0b18fc2318fd4aa071a4434581fb0c0154062728f3309460f1422b935718423f5435f86f10cbe1ce2a71c05120ca0f82a6ec56d218d431689e90c49f6710b47d954b984d6029491d810aa94b42e48a952bf9086357a8a6cec9290141b64158deb886e3f82543c57b08ae11ea542d4070f5d29de1498d8894e313d42798f1894df45243d4881525a127de0b1900093ab0be492849cf85d607a46f549cb85f20b821a3c61b1ba10d061be830c865f0cbc194834306822752197c32f13960d1c543432f86620cbc4e749f586860cc454246ab88b611ea0ccc6ab033241b24f9c9f314de27d429d8a7693e729c44f9853113ed29c6299853514e13796191833d066a2a1a56ed2bf1bca2b7454f4ccd85ae0b7c09b4ba39a0245346668ba2a747011ca524827a746209a6d1c0371b4552a6023840500da022a58dcb1b2913))))) (q (q (q (ReplayFast.packedGroup 6 0x862486c90d035606b4492562f886a0f2c1e2866b0cce099cb12562d803a00bc086562b898a257aaafc6c12abd0a6e1cb829aa79b2f9c9e68ce4ac5331941ce8c54ac4f152425c460b8c1623eaab5c6ef1d610b96172956aac4b1ae42ee56239322262c3b68940ac43263c4c5877312813f164ba898f0ee2262a70cc9910ed2263a69bc3c51885336e1098fc5126b093c69b48d189c2336a464c8d108f22322491ce191d45241e0f986048c4f0a8c4a5862711f50cb6491832d1259240e48189070652248a481c3230642240a198c935120624ac1988920926b5884482834312695886194832d122d587e7f08834950b2a1488b561d8b464b0ab0dc3c7078a1052b0cc2132b3525164a2892b064224d26cacd951d0d3c3631b8c371e19256e4aa895b2c2f0f241e384d5099222c48c68950aa4f131426988b29f17119404a84ef2a4d074e0998f8a838307040e980329c630b64718543180da50c2b0ac09709d63ffa95dc69d2575584e31f84590d21584629281050a514f2608593c9020d583e2e38b9aac1b12ec94884bc8ad713742b5884aa813110ca0445fd8bfa1164b05d5eb1bfe1a2ab04c4ed23b5581e27791da94f734141258cf494f329e453d876b14e55816ae083e0abff1804301859b0eae118c34853f586d257fa9ead26727ea20a2376c24f0dda09f400093d49ecb100c7b24f5b9c76211c2bb870927e63d6ab01c0850ac1201e2c78806ac031bbc35b877f0e7157fe2918f76abfb0e1c1588eae874b0e949c24a6d8dea1cfa4cec99d09a2135453655fb98b615cc62c54939dfe00b49af51af89e21194a494429a35e10a23fbc11306ee1fda829c12720a557e61ae9186826f0c1409b55f78a4637b26d8c3651b6104de08d8136abeb139429447b98f72027aaf9d01f07fd40be81780b8abe304ec60955ef807e446aaf6c1fb05c14cbe44d932eabd71a2c0fd8690abd300ec128809cabcf3c4430083cb0065579631f868a9d6f127475b53cd84fa34424d1c9a3279a2e724dec32d1379268e9e689a2abc7011c1ef55e18aee4edc7b35245a48a11ca6f5c56909ba110c14784671bd615040bc80b900aa0fb485c84729bd7214c6f555dfab862ce2ae9c4332ba554fe39a953ea03340648054d799af23d9400a89aeabbb3ccc1d48f44aa9b13a4378852aaa7f48a480c954ca4ab3a247fe47318e3e1cc47ca85d3093e54fc92a55db894e1cdaaeccac715921dcc549509d9c963ff221cd26109361284953806d080a011c21c84e9213a1a92aebcdcf24f60f928dcce4b237157566c986370ff2003c6d455d3ab86199aae8c49b26673aa499952a3a5464bbaae7c455080e11ea568c24721452b3e41b824315f12a665678ad10ee62a62ae6c5f72725572e754849b1d923f52ae4c2d905aa066aae3c7352a99571602884a31145570e2738439085a4e5aae0d0812a0956fe17b82ff03bd56f68878bbaa4ab099c92a54f982de48022e5c43507960f2421585cb0c3653e435255bb8e2e1c8c75855b98e3e1cc4758500789ba1c24803508d80724232adbc20b006e566aadac04902c656cea1380d6ab6305a412f92a89d2b1bc474a55af85b60b5411f51b78b464bca7f6c03d0e6a48a433382431fd919fe2a991b687fb1d1478a867f084e178c29e84ab07f956b618e836caaf318fca83542784c6029a864c56909ba43229b6c4f1029d498e2b484dd24c537ae41d84729037118c4098deb10354c9e31b8aaaa5ab093c82b886b10ea364c7528da9000246e295ac06d0816022a904c249041648228fec41d2395435e244855109ed3b0683d883f11291536175854c9ca31e1c3ad4a8195062dba40dc813102e20ac41c856513e105b60b690d68443093c1108c4e8753038c1d4444b89660ffa1d4c04f02e60b2424e810e86e3115c276843c86df220442242218442092c12382431852310454085c7189a168c2e98c430896311c01e83d32012206c40e81570f461eb47288b030426020430b812d0d9e314c1648f0b0e560dc41b7866b07521bf418e4e518b8e314414f8e5101862ef414c827d14f939466268c51081231146d580c317792a0611085a3048e30a42e98c430896311c2e8824b1882090c31f8459245219ac624871f23b63ac4804804f0592038c0ab815b021e304c2428ec0889700f495792bd20120f4c6288c45102e0f1c41c846f22a6110c5de8c4b012a51c4abc8c488443092c123829f048656b46248c29188219bc381871f0e621cac7588c530442311c5408c51089615dc7ca84912b0e20dc42393270a0e304c26e901718952a062bb92d5106e211c92a9327033e304c35292fd093e112e8228c428443218c110441f9b563132110cc290cde1cac6d68c51053e107c022822101862ef414c827d0cd2112c118841310b24ad2225cc51189a296c8f8936d1501107e04c8c29053e033c5818dad18a219bc395873121de3f9420f8c4d240e3114039804f0592495407181db033a176c6ee91fd07fd107e6148c490c0e49cc621841f188a01cc203847b07f212cc2c3441f9852112c20f8c13284e059478581850ac23942ad6d3171881406621b9019209156ae57c8836947715f451d4f8180ae3e043df9160a28300f48a055a984264822ad3c45104fa1d1433f55a580ae421203bc0770bf60feaad1c693036d56862b991948a33119c28c559f9e2e) (ReplayFast.packedGroup 6 0x747288108831b27d44a58c93020a49343c7878b128649343c5878f0ec627d436181050a420d9c4a58c93132a0f14018801d07920f1cadd8a6d0e7e413c3728415082e1614303807b011251bc297818d279e079425e82d905ba0b7c1678295034a077414e8ce312321d2444f888d0fb6086447e88f305de126436941e58a5e181c0188763020a0d9c219801d0856158c0f281a503ba172c14c821b053b189c480421ba09e338c48c8749113e1f6c10c8fe883cb0d9c928816311350636297807b209e10cc1e3829f018e0ae40bb9329027206349f881e5113e200c3a4893712320c3a0f2c88d0fb63fa41758219043606940f285df053a19c42a682f309893fa647e952711e527d64fa85211296324c00e802f2c7604324a1c9392c4e250a496c6b71d6124861af91869207030420b4335920624b419a89209b37366c4594dcb87960f149eb4baf86d2467a5b1cbaf22562d8a4fac94b003a00bc6498106932b27d44ca4dc1878e0f1420b4c93878a0f1c2da499592960f141e385b50dde2414b164933ac36252a38dc3cb079256ec38d82749013324c67c474782d24eba2a6c99512862454499904f06461d1c404854c92f70f2c1e4871a92bf09f4473c03d1fd123866e0899091bf3f143cc8c528a6b14d44bd8dcb11cd14d629a88e10a62237a29ac5350a76257a8d4ce250ab146661dc82e4920b0f2c1e48904a2e310d48c386690e7941f604291fe90df41f4437933486c70d8c8cf51578d7e55aa87ac3c507921b14ab049058d861a9219ac33512093b96772895a9f231bbc35b8f90a1cf3894b1d88b0923324dc1918918a09f0de41b989369f8b58e44a04f03849a313a761c8b312b6489c7614ee592f2130c4b34ec3899e58aa0a9c3cb07921c6c3528433005e1bd438c81530d5137066e089749ca30f141e4955e9b371e0c8cc49f58d8255aa33bc677130926061e283c90d9212a2262c98112c222f4262810112ad265e21a866720ee19aa4aac03d209d25164c7892706722502196c32d12892546af595e70d1524464888343124d177e1e583c50bbd0cb66cd832c8b1f163c4b248bd930222e42668960916f0b6416f823e9167256c45984d309a225e2459c8b713ea22f2458c9511166265c458495192a2265c265895492a3257c26889509c8f3894707ce471c1e257c26a89669c8f22dc45e84c91165389621983c908560f1c25c8e19897a049c2af492987920f1c09384c08d6301ec20c46a78d621a9c4944e0f899a132c4bc4997898e130c45b42bd86b20af44cb46538ca624426e5c53312d5366e19c832712410e861b9832707412dce5bd871116e536161e583c52c4906ae0d281aa9a7f10dc87a4705811a1c12173c38b05cd27d6267961683a7037c0e9437187920dc24a7c261245d24ae036928e867b0cf44fa46b58ec61ad2486c4e526ad23de22b8ee491db00f41e948e98b9a46a242ec0492675088e148822290b7103caf1467f891219fa03bc45f00ed0d6638183588fef1134a7a47f588ba439a3f7c45f1b9518e631b86388f4b01c4761477385b24ffa382c4411e051ad62348d688d5f00eca24460b877e4de22a7c4371a7d0d6662983590a9e3f122dac087082d153e4a583c5078e153c23c84168a9f153c45d80871295153e2a782bd1322260c9b8458f899a22ea2a7c98b06b30d641728303057a10d4215894b2c82187c36f869913220e2c728954b0d1d140648688f711da06c4474435992960b9418182bd132214041c5843508660f2421583c706b2375c8c686df0c3e1a646ef875b0ab61a3c08d828886b30b94181947b057a26441c583b5003a00bc2a7892706b204222a7c2bb2c5911f60bd8c12857b314c3a182bd2c610e7e26988be85cf10d421983852a9d0af662982e50a9e0e7c4ac8fcd05ce24ac35a8dd7199e181c15e894e85cf314c2a7839f12b21abc1728dd7199e181c4a582bd9c4a187c629898f0dce249c4bf88fb130a0b9c0d7858f0c16489c4b2847d0f4a1fbc42d82bd0e1616d2305c4912c59153e4c7876712e90b964a082e5131d0e7e00e802f22ae51ecb1a8e4685cb314cb1e839f296a58843b9854f18a60f2c1e38e1912b225fc4c18d850d5e252c4b289851c4a11f4305858f11f63f3449381af05ca1fbc3fa87a510ba1c142da454f98a61ae494c8e1912b222ec4c19632873f5884629839f0fee38648b8894b0856590430f854e8fef58f4629439f98a60e7cb1e4773878a0f2435d96350ee612a21cfd62118a60f2c1e48e19123e23944c1837512ca045c6cd897f1c1e1ae447d929919e20bac0f382a1117624c419387f7073d366e4a58e2511f63f3417581e7124e06bc6cd5635878a0f2428f9634ac43314c1cc9620a96b314c1cc962102ae007401794b522ae3f3408754b582ae007401794b4ac830f141e3963f88f21052b1bd637128158f64c7877512e958ee36083c5079212a21a9c6c30dea0d4c39c563992ea1ddc4c5563793221dbc4ba562789a622ba4c1c3c9078e589a0d5c3cb078a06ac0d6892b1306177e36385deac6b1aec25448db87960f1435c85de8ee7314c219801d005e236c295877311b2455ca5a5633898e2592b18c98b13221d944c74dc18ed6262a5e9c2b10d210d6e1ad8dc0924b0e1c5e9465392fe194c4c7460f8c1e25fa168c8bb09a6256210eccf7048a32f210cc21d05a2)) (q (ReplayFast.packedGroup 6 0x10d421983c5079200ac1e38479046a1e6c04386b90dc20b6425e88b0831b0f141e3818d082a252a0c6c3c90d8a0f1425483cb1bc212440a9802505ca10d4219802b0856160423d92350cd614a4b08879b0f2e58bc11a8243014a030c70f960f1d621d2c4a283c719c62d7c5d38dab175500960a981af06b206644a581e50f260e2c0c68433078a0074215802f078e06ac15e86990d8a06c429481072592021c6668edd0832156c0a78761004a0ad4757834b11aa078649895f111c90096219802f029e10d43338031003a009421581e10ca60b0483e9545278e02e2160c2b70562506c55188d4836310d40a9818d057a1b143338199035606bc1ac894b03ca1e4c1c5849102ae223c160865303620adc158941b1a0238a419841b1803a00c416081e105ce0eb40b78b8d1346140448a890b011208e426a8ccd03610b9e1e38eaf059e388470742c1856a0d748cf42bd82a606340cc81af06b207943c98433078a0f241e384a90a5203ec758874d0972383a0f2c1af06b206640c68153086a10cc1e283c90d761e1c17384a90a5205cc0b38ecb1d6106be0a9898e835710cc0828529130106660c6815307920f1cab6894b05a206644c081ab132622fc2668969130612e42be82bc83570634ab6898b031a252c1e483c7033226041ac857d09720b442c74199924e054c0c6956d1296263c0cc81ab056a24420ccc98b06b21d8c1e283c708f2105430381988357054c0c6956d12960f141e38479082a105c044898f06b21d8c353860705a20c7c1a28343059e38840d782e9035506be4a5847902a610d446c891521ea029433393ce83571b4c44587f1058206bc26688a7035622a20d7c8f5119a06ae0d790f5117906360d5818d02a60794177834906b107960d5894b03ca0b4623c8c92835706340a980310f0e0d641b182b7056a0b4447f891703560d3c8f488db0ca633221b1c78706060e2c8cc42ef85de264a1a7c38b06061e1c1da43498f1222ca179c1ef0d1d0b4621a82b50cd506360c68153057a1e444a5847919260b444c542ef873e257210dc94b08f237020c6c94b0436324c0c688b2859f0b64770418d82a60074017810d086a10cc35e8eb10e020d240c6421b8436054c15e8793059e389445842cf857a10d421983c5003a00bc1e3808708321b54758870106920d34087421b82a610cc15e8793086a0f141e4802508560f1c10d8087231a462cafe8edd0832156429a8eaf0172181c31182b5019603ac33686531769086e0a982bd0f2606361818031003a00bc08686bd132e48ec17982e707660adc4da4153831a086c4a5847902a61b040f241b1915a22ac0d888b883cb0f241e38ec312b622cc4bc84c3231a259a0a9c18d0436252c23c81532ad6237a0a9c1e5031a086c4a58479086a10cc1e2802b0f0638940a98235010e383a0a9c18d0436252c23c81e50f0638940a98e0f01f63b0c7724153831a086c4a5841308f207943c18e25059e383c8c5897b02a6032c75742cf9c4a232446c84c9119907960c6821b129611e462988e12ad607940c6821b129611e46298fc511c21b043998d9a83cb063410d894b08f2314c47086ef120a3f140f2801d005e1cf4b1d8361021d086e92786b72ad6086c629818d061e58da10dc97b04361e2c21581e52c0210cc712855905de0b3c67e8975132214c44b242cf859e23544a0832512610bbe35b818d04361e2c215847b22260794179834f059e00c417783632ad10bbe0f28031003a077c5d782ee86cf188c4a54335806200740ef82730a020cd45c5434f869e367c0c681e5125a03140659601086610ac3c58719285e38942ac836702ae0f1c5de8b7d16ee31ac5bd43678d6e054c46a434f831a033410d843508660f14015842b0f161b6411a847a84370794b008c5304360c3c0c641e5831a0794187c479129507960f286ef125a56ec62981e5086a0f2c015842b1f8a455c43995b922e10796add81e48433022415b823e83cb314c470821b18a506364ca818d04320794b1b8c5283cb252c4ca818d0432237c6e0892d0e320792179c3cb078a188c2eb42ef866a140465d42cf8dea24b210cc2cf04320d844a58089056e54f4add83b6859f08641b082cf053e0edcadd821906c20b3c14f83b70f1a06344ca894b2a7a021c72342cf84320d840c68995129610d41e58031003a10ac1e382ef076e1e34add93cf2a7a039405282cf05e60ecc16b82f703b2372c5eb8cd10c1e3f0c8488cc685df06344ca82ef18a6493c47042ef92960f141e391a7085626540c6843323520bba179c1a51b96494c28042ef878e252c1e289030f1a0d3c10c818d129610cc01780d1010e0bbc0aa89291c1d0bbe1b081770e321c9475842cf810e237c21983c908560f1c16e83890abe1304707421ba49e58da10cc94b003a00bc10c8c930436041c48287191f99086e0c6894b19262654723421992960f141e385b5031a265487341e5810e439a0c6c94b003a00bc6498e51021207944fa818d014a0864162871a8433252c4fa941d031a0294290836502ee055c0f28db11ca21b0c4ca8703086a10cc21590772b7629b49e79329055a1a442c2860f279e586c31685e30aca062c075821904362ec414ec49712b1086e5b3846c84330f1c41b8835108e207c9758b6283cb27d4a0e818d132a314c4909622831b00bc0c6894b1926) (ReplayFast.packedGroup 6 0x10d488e8c54886b0eb421983a188820e82219c037088231e46d28c5a875b0eb4219843509164e6c62a448ba8ba4e6c63e443598f2427c64e4433888247146199283185d0d66622841706b110ae65093f91939105e01b8f75041630fa1f7d27f18250f2e8d18491255219b40ab9436874349ac6d143598742311402d807b08d20d641e590fd217a331a1e5d0bd18750d66624844106b209a461443598b8a468c24892a902ae15cc1ac919487934b4c1e3cf23201d0f16220803722390e861d083ad8072310a1d0cc43188a4e6c2208c79254211ba1cfc79f08e50de60af8ef086ef007431f8467012a577c7d543738e22196443893b686cf015c22380371db10d9634e84f686c7561c1ce8e8286bb0884851435982c6137c609435188d20fbc622434f818254cc58a434b83ba076c0cf86c90d490d2600e80e128a90d1642787e8868738a43cc433586ca4942198c7290fc6090c878912d086e5672196cf611e510c9e0bd845102b6406a187d2a9020a468a177c6411faa1a6a173c22122c50b9604b84f520e50b46244848b1ffe2b5a160c6c51df90a765aa91f1254a216c30e8df32951066e0b890e5012613ac092c01d01c2012481f814f20d2066cae4811b024a3fcc1a88106846b4ac4809421b803a0e44a388dfc83fb3a7406a41f7803a07dc0fe8032842f007470494ff0eb907fe220918883cb395c609406b80d607fa0d5cec12a56456408b81aa83c310148c841b188aa10041fc949507ed06ae1bf9230833352246a782130422335a0c6c0351c86465a0a9c0352b1100c631b88310cad00be9e6885e804b0ac43ca401d9a6e007401280891295009610d801d02a60094172894b0f36203c31481e4803b00bc1e383c9003a4634018897512b2130c4b2401d804a054c172802f0f2e06ac0d886d507920f1c758874d09720074458402b8ad2542a00ec3cb02a6009417281ab03621b541e4802f0f2e33c400e8435031a199c21983c5005610ac2549611241a0664680402f83c200740d58153004a0b940d886d50d9a10d40c68667078a0f2421583c70aca1e140178491095216042be894b1b8251bc30f868b10ee325c2368837106a20e440a8d9310820f4426b800101562ff42568c08805f00bc45d8959098e0a720f0c01d0356054c01282e503621b5421a818d0cce10cc1e583c5079200ac21581e1046a1e5c6788217058223fc47788f3064e12a49068d00842f085c11a81e1004a24e449d8031099622ba160c217058208d40f0801d0356054c01282e503621b5421a818d0cce10cc1e283c905a20a8c4ac89751c3e12a4299852902e22ed2168c2eb042e045c1e58153004a0b940d581b10daa0f2411a879719e2252c30f801d0ec63ac437282d105ce0c9c17783a10d5a1c52177c377031a054c01282e50ec6273c4be42e786ee054c01282e50ec6273c4c342d186ee045c0a9802505ca1d8c4e7892e842f0f241e38217058300940a982e5046a1e5c0d581b10daa1d34758423583c206ac0a9802505ca06c436a83c507920f1c11a84b90afa12a44ac423592ca0c3c0a9802505ca06c43c28433085605e425585630aca00740d58435031a199c1e3894b1b8251bc30f868b132214ec6b28d7d1ade302433b910113e107860f08235053b054c01282e503621e142b2801d086a063433383c9078e125c14e84b90afe15f44a58dc128de358c6b58c032a5227c214ec4990926125c00e81b1035606340a9802505ca1d8c4b4896112d61b9c4a587130c3e225c4038962846b07840d58153004a0b940d886d507920f1c3cb8eb10e9a085e25c896483c3125c248817903c2252c16884c711750786255801d02a610d40c68667086610ac1e385250ab6358c2568d76803b054c01282e5035606c436c82171296467410b8031078e0f248c6801d005e06344ab8961098625b2018c1ab02a6009417281b10daa10cc1e283c9095203ec294802f85a2252a00ec5b302a6009417281ab03621b5410b811b0792063421983cb006200744ac894b05a21e5c2928cf1005e235407c81df092e30ca017c02f086605540f0421782a606ac01282e503621b541e283c908560f1c10b84b9097a049c758874d0f2e3a642bf84a91296370411a863d018e0a745cb4235831a054c32983c9078e06ac01282e50362085c25e84350daa3ac425c874d08561e5c2bf894b1b820f140938e990952199c9e780a526cd085e47d8235042e07a40d881ab05ce261211ac0251281085e47d8153004a0b940d581b10daa0b040c688bb02a606ac01282e5036210d4333842b042e0a7c11a89650996252c4ba861f08f21e1434580e50531085e0c6897f0356181c0a9802505ca1d8c2d9821685cf187c4a542c187960f241bc8373132233c449842bd888227c485c83ec8363054c01282e503621e5211ac2a1123d06ae4a58435031a054c333802505ca10cc1e583c5006200741e4802b126608d40d584790192033491e879703be079424886bb19e212a40cc852902e62e8c70f833483cb24cc0d5923d005610d421983c5129608d4043962c835f00e479c418d831a06bc1b381b182a60094172894b0f36262c16889830b1d06be0c68153004a0b941b387948357054c01282e5129611e43cd4199804a054c196418d82a6009417283c5078e06346c2894b2c7e1e6a0c6c94b126606340a9802505ca))) (q (q (ReplayFast.packedGroup 6 0x2dea29ac44108c61fdc7f087af106a3a1c2368b7b0aee2e1226ac44128a6178c94f882110461ec441c8e8708da2dec90785771d722e12261c037034a01ec23480d100b61104147846728a6424c2f185f3253e20844148823102a1eb441c807f00fa11b4100812d0572130c33785a307a639e2261c38b08ce0a3c3c186ef24a61d7426183ab0dde3ddc08581771c5249721a8c60704460d641a88b6f098b03ac621442b96b603ac5e1435181fe00dc1ac8c4508820d44650911d19010f1612f90d902e23ccc78384a3055a17242dc861b0d1a10ac754852b0dde1e0439c422384460f14627442b8a4e43ac78e8d3d1d510f16ac883588447088c07f803706b231141e2842b218232b2215c093006e110413180bd0856442c6d6863f09aa14d426291288a6b2f3480795c11c7e4b7c5e544d58c7e36b48858037088232745e4900f0422570426287a714be326ca09846c885702f4220842b0b660f1c89483c9811e00dc22083bf106e20d46c9881f1b2e41ec94f911f1eea09fc3398281022e083c3fe905109a90f1e92f8cae878b088c07f8037034a31141e28c7f195a291c1e383d2878b088c04980ff006e06941ac8c450882098c2da910b1b5a18fc35f85dd0b2a514c2e583c9098a11b42398577078a14d21e4cbcd07922f0a2e5c037193a31e45378bc88b6b03fc01b8c45088210ac2c785b30b6a4fe488e8c7c8b6b00dc6578a6f190116ce5e693f917a1163e05e83588a9b44a40f5c08f006e016c22083bf106e20d441c8d93103e38fc6cb907b253e447c03f81eb06fe045c10787c70ffe1f3c43285e90b221ff489884df0301088e6228359044603fa29acc7b0fee320a262c01d00b620d441c8fe10a0238fc21684630d121bbc03f82010a69088e01b90f9112a3dd441b8835102a088c262853b0882225441a881f223e12ac6c9846925ae329c23180bd179e41ec2808fe102f2435229dc26321a113162208d930402178c2628f4b18fe098ca29910b0c7e2f0c6cb85011fc209e437784630a6b0ae43c18dde898b31e464f92c304c64a52111c895098a088a26ac7c709be537a262c04d107238fc41a881f106e211c6278c511892098c2e294270cde055c2b981e3286d088e6218dd9189103fe6148c4501fe088c26284d500f611a473244d5912a20e471f8c4916de2284853815702be090c7018c40875f327487e8ca081ff31141ac84c5017a2ef414f8223189a01ec23480ff1e2d08568088c4e81ff168c5608ec106fe43e42f3805b21fa225441c8e3f107a1e8c0d58285042a1f7c04080ff0c2d08ae3c18dba8447131403d846909aa30a429a80d106b240446228223051e119c29d8b6f006a173411590f9214a178c12b862d075e310229dc5cd04562e0401a92d72196329c74382432aba216415c80b905ee411a29ac4d50a6301ec23480d10a530d641a88c508a03016c6c9881f22c24e8494f44d7a94630d226ac4c506b2437c61444c59886507c62244c3a08e40ba260d151189912a6865910686b30d6461f441789ca43a21accc4524fa311426083590952110420b8b6d112a20f441a88390f46207c71f911f20662dfc10980811df63cca260c0350759105e1ac8c45082e12a426084c3242e016c03d8469112a43f441b8e3b098a40cc636937b211513168198cac8987110461c88950c6e20dc41a8e3b103e447c25684a31ae6139461a44c1988a0d642548895107238fc26084c30426020409690e5094605c484a8f32898731341ac8c45095240cc260cc45112a20d440f8359082e12a461d801d012630e493390e51e6630d412185a3221218d485a44a9a83e310a20bc417187d126613690ee89170e741554417882e49f4622441786b2311420b8c2b09163e7c62a448b89162dc4615803500b6110444a8f75214a228496188371072080412181570b463662245d4e71855105e20b8359188a122c24c80351f3e2db224ccc4506b2105c245945d075a3f5c5bf448b874222541d692a116e9105e1ac8c45082e10ce0498f07094605c47998fb3293d105ea738895254230ba1accc45088211a41ac8417086600dc93e8b7118c20954afd8e4c8867122c5b88c2b0866316a245cc4f112a20dc3d88f0916dd105e6228417187e31141ac848b0952000c24c8c4f185231246228895106e38ec87c85e329f231041268de30e2218d432e85a32726130224cc441077e225441b88351c76364c6278c291892314431b8e2726e64e1c8648c13223212645e044a9895251742458c29189a173477184c1803a468c04992d71896118ca08849f1f3912a61df8895106e20d471d8d931892313c6288e2726e64e1c6098c2922322f0496b8499a4fe33f2245c48b1891124e8f28c128917225441b88151e96310a21ac47318b910ce01a844108d257ec89490cb1c9a20e479a82431c7e055c0af8e0319c50d661ac807b28c50eb611090a4874300d401c8b7486b331141ac83ad086600dc1d0927d2182317a1d0c63f0126110423485c518920e84afd9129106e20d4423881f1fbe499c26d950518b910ce1d68359188a110403d8469086610d42458895042620f441a88390f46207c71f911f2b3e0202245c07b08d253a4615443580f611a4a748cc6886718fc0498441238a17146198573225220dc41a8847103e3f7c93384db2a0a30d21d6c359188a0eb401b84410866) (ReplayFast.packedGroup 6 0xf41d68c3e86bb00f4220835d04f709ec62d435984da19a219cc01d1672570c24c42e9988605bc00982bd05d20ce469d83518b5a4af219cc013160e0944a7842e9803a2c0461c8c2d018234ec5dd8f3d150a30ec0ac8c13202e135a15ec00516dd05be002816e816f007490180b71d2109ee8228b7084cb4114619416f88822dbc61f8c4302d700f41ae4151a24a0f3a08ac1f70c0103a624b85a680633c1c1a8841a800b001406383c48057206ca158b0e800b30fc002835908d2035c02080930056485ca4c817505ea090c0188c4508822ef40748c4f06ce11bc23184e5290220dc41a882b0c6a38ec76892b681d30184a6d8c508063313c614910f188500ae622800506b211a406b802b006214d408a8f2129da11a406b80e900c2024c19b8c4d189e3b0444a836703fe05e441b94812922204471d863501121b6c43c8656822b00140188535272a03a600e809328e20d9a018c53506b211a406b802b0b66107c28c8030805731141ac8005095214d40158c41012603a444a9419106903a6609801d1e06018444a8837106a313c71d8d9320f63e840bc8c4b2212204431a934718a500ae23480d70082310c00e809328e200ac1349001242a055c6098895106a2204625402b80560074220809328e2018444a95ef106a501c6c9950b057a365c0bc85e3189609e47d0868d182638a40b5402b803a024ca3884d6800b30fc08a835908d2035c80284a9005614d46228c49088e0184627831f02de304c0b49119255230a412180e9189a3b0444a952b22b207fc2f385ab041a0dfc41b883d022e57843e987eb0f460014155861705d2178451440e9a27229c42dc85c900c2111c237910d106a09e46c9881f20f644ac0bc85e3029e054434680e919e105be26f8061077e111c0478ec1112a45640ff817b106e09e42f18c4b0ffa18d4a4e402b988a00ac0b48c4f1886443c9008c28805731246098535189e137c03083bf088e023c621802b112a44348878c4b106e20d413c8c2908c61ff46c9881f04ca18d483d912b22fe05e42f184ab02de0b2403486952926478c4334115987e140408a84a904f6312429a8c4f003a111c2378837108e38ec6208f030e22378c32e84270c6a168c6d391a30922141c2b48e6884f7312429a8c4518823c0c223846f106e20d471d8d93103e41ec6cb912b22fe05e413d8c43189e1c446f1865d02c6038431c936d0962312a018c33718a200c46274337a74a313a08ac50106b211a406b84a9188a00741ac9017022a3fe41b3863f17922f045e58bcd09ba15a444a8837107a211c3e987eb06722eec2618336867309a42e983ca866f18fc10682ab1fbe168c00283370672142a08ac531188a007480b81150c7e111c2da84731cd211b22dac8351b263f8483d842d29ed14c61ac8bc517922f0c2208163200214c22d9cff906b2107a29ac35917791406254853518260d6462484df0a02319c6468bc509c70574388844709c5140660984410a0231040ae84df00c211041df8091112a45640ff8837106a09e42f187fd110218d4a4e8c4a8b4f15cc77592968a03137c5e08bcf02ba14022c7d17d0a9b220441a453586b231246228c13177a31040ae84df112a14d441a8c531102312c29bc63f0fed14d638685771dd245f2015c17b005514c69b58bba8a5329a405289dc8a33168c89c45018e22138e23788370ae6487220fcbbd18a2107c62244a986b212a2261cbc1048a2eea254d313177a31446228c3f1c4e20fc2374481803a2ce407f84e709d24194845442b8dfe0c6a1e4c4dd0ad2142a1e2c01316050dde24b857322450d6600980bb1605088e24691da83d700747908467012a0f841ef85c10a323b44ae840ff803a18fc59c8467012651c41bb95c30bda199c7cc95152bc9004e62280ff03d600dc2548b6f06b2004c07f858f04450d9ea518c4a86a30f148724223853e19c41b38bbc835b097ca2f4115a946326a009c1eb01fe00dc1ac8c4500b611041df801309f2163c9c781ad2482440c359944b1eea20dc41a88390b4606a4102820f1b26207c71f911f00fa0454111808f221a41ec305879d0502120409f85370dd2138a111cf33178506b614f836717a1069e12f82f4802707ac07f8037188a016c22085290026069c88186b328963dd441b883510721ab42d38205041e207c71f911f00fa04545de808f221a182c14084811b39069e8618441194215345e84013806e016c22083bf18a218dc8818f75106e20d441c8205041e06b40d38e3b1b26207c71f8655223e01f408a8bbd011e443483d860b00260a04240813f0a6e1ba41e484e283d703fc0d28c45044610ac11180ff006e31140f58351170107ae111846900f60d640f584c301a21356a2985ed06ed130e111853083d7088c07f81a5188a07ac215c42b17022a04853442b80f611a4068842b01fe0d64622805b28a6178c94f88290f5a36d4626442b81fe311462893f9189907ae11180ff188a07ac5c0803706a350940d28a8083d7181c11180ff06b2311402d83510b8a14c433890d10c7e090c130946509aa10ac29a81eb09863a1c7dd87af040214047f086851f2218b2261d20f16f510ae01b8bc116b6432caf4435186b2181c11180ff188a0d44338863f0986090c26a842b0a6a07ac2d98569241e03ac63d45b396f603ac63c41eb806e1104726917d03d6)) (q (ReplayFast.packedGroup 6 0x1b2602495b28d870f9c00246bd8bc649a235dce3b1ece3d747ad46b38e224fcc6f1467788c619da357c4ef00c91ab6232943c8d4f0ac43cc469ba3ca4974278818b20511a261cb90928d0b53e467f4679807247aa33bc4ef0c8e019232ec46901a113560b1825a86731e949ed40138c7e135428c83391efa004a29dc46901fe14ec7fc80d68cab069ca8c465388c6139404983810c8e05c475b90ea8c7718fc7cc463988d254f407f80d68c1f37bc9f0855a8bcf11a406b455b812614de272846500c914ae3319018842b08548dd444181520fb220ac49f1ee63c62092c12525510f160b1836781c20d76834834e8683468ca088f4685d702ec5f342bd8bda521a142d005172d08563cf847483ff118c6d780648357217477a82fb24a1045e04890a0805704b442e4005800a3112009c7350ccd001615e8013053e00ac00283c5008e030420a822916de31341ae9011177a110410a8895107a215441b87b100c207fc2f38ec12a56045c255910d06fe05e4338828506ce06ac3ee87e12946118c27288110da220043e8855b0ac6314caeb81810aca1d0c3a987570272451c3bc877b063a0d041758a16842b00ac00982bd078a1054060821506b911060308671053e313c760910d2a5607fc08b85e718920dfc22082850fc2528cac190ce882b004c1e280c1057a00142958b6f0a6e18e420a863b185110566638cad00760954a518415194914de15e800500260f145b7852b018218fc5de860f261a14dc01d83671882094420a45378c7e1104a518c3508c614dc7f091bf1879183e00983c501820af42958bbd0c7e0d9c3078c488c7751dc627463997762f34a3b8bce8c4f098438f910a8a5703041aecbbd189a3cf462842bd80560f14ac9801306ba00ac1e282bd000a14aa30bc56d1c99183e94b84632c3d14ae0608ff90a563fe45418eef185200ec88387b1106e183c94b94a3082a326a307c4412b2a2f22295cbcf1872528c01d8ca7150210562318441013a39343d7856520d90d7601583c508220af4938835d1dde3124614841518a10fb623480d48027004c234800501a907061d684f6802730fc00982bd005607041f6852b1e42088423380951e66168c2e08895106e38ec32b86351d523f52295c221214a000429593b9189514ae22087b902ae423c609958318910fb60e0822108ce02541f690a500023c842208f330946174c2e087b902ae3aa49dc85df0a4e14ac6538f452bba15f495d43ed83820884852800108820fb49dc87b9194e055c847943487db110428c863f1f2a174c24284a7112a1ee441a881f07da178c9c9860f0c2e056c60984f50d49185e9dc8c9a8c1f17cc35241c18442429401d8c2880270014234801301a9007600e81c08be700747c545e1803a3ec22efc01d2a99175e00e93328b97007474a45c9803a4a2a2dac01d1ed916ce00e86f2825300740944547803a55ca29ac01d211107b600e81ec8233007408c41f1803a07c2298c01d1fb9146600e8b388a030074a8844fb803a438226bc01d202d130e00e854689630074a3844a9803a4e5a0ebc01d03ad126600e8fd8887b007434440ef803a03ba1d7c01d23910eb600e86f087030074884434f803a40f2171c01d204907f600e8da683a300747fa41c9803a0742032c01d0879018e00e81c88067007401940138026001401582bd069e0ebc0338047015202542208469075a318c31b91030d5e20f4615887b0952317c2f290fd1fe252ac33c800100ca018c62e82790702428c23281fd0506090c0c8818f05c6513c170822d1bed105631b808d007609548838e710f5e1ec427d93a6875b0d3c15e802b08820014110841509320eb485291030f72000441b8157277238ec6529057211e168c7998c1c8933007404a8499112a429441b80011c764ee46548f3308ca13942d1902a882b0d3c15e801300560ebc033809508221054254c01d0822011c118808b0b9a475c077819d033e4a6a24cc44119424294ac187b90002304c98f93b923ca32a220ac22109323c1c20a44998c7630ea20ac221011a110488186af0f7220dc6198e3b2276182a1d7c441160a2c5411083ad1622429435787b900022c040ab93b90b9a2c3c799908f1c290eb687e800107590d3e15e802b00262c0c61f834f06ba08841d78cb3259a32b21d7c2210882174c851846f0f72000441a8157103e0fb462685e5277232a4799908f28760eba1aecff9189d0d3e61f822106ba3fe431d834e86bb088431d8c38869f08842208c3b2582331a0b7c2670e6219b2015c02b057a0d3c0b74351849e30fa1a7c63d188500ae15e835d00560ba6a178c7e8057310c15e82e900561cd420a402b857a0d74174802b1a760d441a7803d08824474619434f845212648ef402b807a0984009834f09522bac075802b150a4b4c0ab8df5160112a631f930d161a00f4a29828f08ce178c34887431bd62c3c75c91e5262a304c4f88e4928f90d76627800505d20af41ae87351886105622084150486387c727912d09221594a16441595f220dc4f885650fc50d761ae8c428797099c8da42e998860ba415e83cb285e10547d284998b464af220fc81511d910561e28d3b0e0a055c303825d008a513c1148607008a00f42208469257a446c7db85a309224fdc91e8415144d0d3e0098469069e2c545758f3d01d5106e8228c9c8797) (q (ReplayFast.packedGroup 6 0x10d447a803b000a255c7fe82470f66205c7c18aaf2679255e21a836f000a2abc0608c5d26ca317a21ac8f50076001421a836f012a255c258895d182631e4496947c92af23d4002836f12ae3ff43d8883708ce02544ad915518f5256e31f8fd50872256a4abc957000a0dbc060809518b6315421c8ffe92af00141b784f9018202544ab895b92b6258a47ac00506de025447a84b116f625744b68b7492bb011c4b348f5800a2abc1b788f5007e2dfc4bc8b7c91eb2abc0608467012a18fc5ba9261080a3f540f08077090a08ea21ac36f11ea0304233863f000a2abc4aa843503163a6c13c895d04f6259420d8b7e92cb39cc5b7495d98fa31547398b74886b001455780c112ae257420d803f1f06207440b8ea510720b9c21a8c5a92bb25745bd495798f231545ba8c7b25ee3ff21b7cc4712862abc1b7809312ae25944ba84b117762f349b28bca92f316b422192c292eb25944ab8bbb179225b601f8dd892cb250c4ab896512d32abc6264965888e53ac614495792860dbc4ab89651785255e4a1863f06de024c78f89570872310a4abc36f12862594557895718f92596049804112ce25924abd00501260104063895712ce31e46178c5518ca09141069297107a1fac153834504f21b9c6414967880a58124abc9571826259463c8c170a9a31ea4b2c63f01263c7c0638aaf00da4984202848512323bb24abc63f01263c7c6219067254d0dbe4a1836f12ca255c4b38aaf2c2a00f45dd8bcd18263e0c40e8ea51ffa4df45df958f1781259e5ae896592862abc4ab8b6f189a24c4614495984424d724abc94306de417c621436f86de2ef2021c0430ef9245602189668f0300a42cf436f888e250c557836f0f0230cca758c9c8f0354944b4436f86de310c4a1806d24c24a9c20285bd1dda0b0431380d486df250c1b7844708be18fc3c0891518f24a9c20289552b822da44ab491592861e0422f863f122a30b4617895502be4a9c2028177118e570248ac7810076256448a8c6492b318fc0238405252258145b489588f03117c31f8b75254e10144aa87812b810dbe4a18aaf06de25946198c9d26ca326a4b5c817276125961b7896512d34ab45b64967a0c21df24b2d52506df0dbc4a18c4312b72abc0369261254e10142de8eed00ee120c160862704750dbe4a1845f0c7e256c6198b6d186a30b42b4815f06de30bc97b911686df137493089550922304c1b7850892c7117c036863f008e498495384051faa3bb424290671cb608cc25d817712c30b647f1495b9286256c620803f155e549464e8b7b1f06386caf4495d807e2df45bf91d31f05256e4a1845f0c7e256c354895518f231940af8b7492b7250c621845f00da011c2028e751dda41842808959880a117c31f895512af05dc4634955911a4a9a4a5d00501a925160208746928722f44a0c005190924ee01f8376927318fc78f845f1176199c38b8937891a13dc244933692671ae43704931888e00f4497c5ad258524b62b98e889253057426f84972b41249e1228b8e924309b4337491f888e53aa48cc077047737cca54823b05b212ea48bc8bd172524561289594922305742a6490b8c7651fc2d1824312a9241641b88470ef122c64588ae6920718fc231908300c924060af91771b7e3d8a47fd2e1101e1d74b0548fd89be056c89a48fb8cde43bc85d48f589d61462479c9d5021523bea0c87ae91cb1eec8bd48cd80c22332470c09901a9237e7df801291b7221c3d248d591aa3b6a46cc82f0de923561d690e283ff19dc0ff46f588ce05e405a86f50a8123369f58fa0919300d419348bfa8fa304a1f4c44907d122f63618c4691774b8445c448d89ee167c246803291732b4c27b869d0bb922ce05480ce916320fc1068ae0915f438c456c7530e96161a455c0e301c213da454cad300c9229e04389a69143025c3c0c1771aa91df604b80e10065122e3c08dba868b0e7438685750d9e122c1a2877c913f533c347480784d2201a1b2c667075a0d9439d48978b5a08448464895958e11e455a488d812e419c032488b9636338a440ccf9193231620f8c19f009e02543d293db03be07c407880f50da121e6027810d288e1b4243bd1a30cce1b041d6873a909f213c593486789ae1d740c48a770042053242ed489135521563a7857f0abd213ea448d490422334a41fd48915c9206e28c85f32c11203e16d8dff1b01201e2e98dac9007177c8b64801a1c63f2a3f8c09701c2014c12c82c90fb64f6c2e08ab28fd318fca3f8467299a14623f0d47924511e36251878c8fbf09649b747dda752338a3c6c2590f191b660cf86d88fb73dcc87192fc82df3e54253849f1fce174c0b747d1849633da3cfd0bf0f231294824478f89465714809478da3d205cc16493f68f17128c75490b11fa91e263b1858a8f0f128c2ef95dc8f0b16a424b914e8ef71d4c7e147798ad24fea3abc4df27651d3624d8f948e9300648c146af8c861aba39cc1f72bcd1cc6408841702f212aca57907a8e4b056467e47198486094438c471b8b4623b238cc63f28fe4c34682471580762b42389c4e900c91c1610093e28e0309445f246f58e86424a1acc63f06b11436388850d1cdd1bce02896048de31c8c33346e9895652b2373c63f11051b9626e85691dd211ca36cc6450b411b5601c8a6e8a9b153423946d389b60192368d3bd1e85) (ReplayFast.packedGroup 6 0x50a42b891b6842b110c01b908d0b4618ec5db85712812446c10a8837107a20e4248800d0fa61fac71f81b30556020415d839d025a45d45d446178c2e020c1028265173608445ae844700ae00dc8a487a71b2602b413c895d1731185e0418205012a12c45cc4083800a081413286170106034a1d7c63f00ca0ebc7be863a8107081430b80830886146400986f50e2a1c641218ef90e6a4a8c6724719806e428a380c6670e6a0d6237ac63f0dea1c0412192291df11c062218e4f0aca15c41988d328107081428c84e709d2025425880130c2e18fc0cc80830e02090c1238ef91a864194a144701840a185c00980950962066404189630b463ccc6864083812a12c40418fef19d9020e01b8d4f1ffa091c0418fbd0f6e3fac70f812d001a1fac3eb85a3092206cc31d82bb1af645d4155839d19f9185e132958f0aaa1c6447a86171f9e535413c92851d0e1ebc6c9947317cd185eac7895724be110c01b87010c2d255e22180371afe185a47ac2650aaa23d4258801f00520af44ad85a311ea12c400f8029057a563c4ab821112c6497c38049639f723eea4aec95b0962007c01384e508be18fc849868f0ea617dc4ac872f0b9e1b1420e85250a923bb24adc4b10052007c013863f0cce1cbc38e94e112b3139435284b31dda123c24d841c857b117c7e785f1051a57943b983ff0ea6089414484b31c2218b415e8e7c92af35fc74387b1106e454c5f648f58e32563c67e95e90f6638fc3db87d704a200dc47a82111b6a452400695a317f523d6af487b1106e454c44ccbfb29aa301a38cc0eb04224b442d6908d102e1c6441c8e8c8aab117c31f9615012a514c14791050aaa14642fb8e972126139c24c8fab072e173c3bcc197024e55ea102c20519861de410288bd197d1de63bc8205086a117c1478e97212605e43a188f50ad2137444c48f58aaa30d215bc03527cd08161328205056e2ca22aac45f12ad106e88280ea856f0adc0548434856f106c15b8443040a00ec2aa856d2a8e39322aac2b70aaa1bd4102800517d614bc22f863f012a0a3c74b909302f21d0c6858fd509b62a8444cc443113211b237ac96b25a1155615b8205000a15542b689588aab0adc20d8205000a23d437a855512b6359c685495b888600ec6a682470c2d15562aa86f491eb001420d8205056e23d4aa3935c91eb03ac2aad10519390ade20d8205000a155492f8057015223d402b8fbd056e117c4ac8d2d29aa17c4af2874f1ab525668be88351b2651cc13c8fcf19390ade05480eb1a9a3f3c13c82b691eb35d4a6a8d5701d63ef46a546f5980253545fc455584ca001420d820501b21bd447a8c9b17d6117c31f8095051e3a5c84985551faa31e247ad2d1102e20e47468d2b17d63ae465146f588be1bd447a94d5180235d44abc28f0a323a5c2aa909291eb2fe48828d588deb117c1e680eb051e441474b90931aea155e2ab957a840b081421ac26501a10adea398f811b29081620d800504ca0adc102843508861c5458f4205856e13742b48443000a106c47a86f50e2a081461f48f5888601cc22f85f12bca0ffc3a184ab11b3444423646f5800a106c15b84350ad2110c01d8e4d048e33ba15bc00508360adc37a87788f93155c1ff46f5a20a1bd42bb8ca51d7232c237ac28f1d2e441401d8ca503163a2445f42b78836001413282b701b22c3c1478e9708be424c04a803b0c7e3ae42aa818b1faa22fc3d987b1102e20dc969958716890ade2b982b68dd3056c26f87c8856f106c002826501b2084404a803b08be18fc14790931d2e0e5c15b8fd509b61554704894f19fa057c1288f891f761c0c006905d0ccd0ade22f828f21263a5c1cb94530bf608443038265083a55d48c88a250aae373496e82b705660c1c3cd8a670e56094467e4495a2c2364c52c441b972e1bd426e856908861254002841b00e6117c2398835105e2e6c2f886e92bc91bd613280050836125437a877984ca036237ac09508be18fc14791050d223a5c5d985550aae3f54abd46e98dd20ffa263c4ab0a79125620d800504ca083c06c809508be18fc14782051d2e1a4424a8607083a46442ab8b7c892b3f542aa8b7c886b13742b48443051e3a5c37a88531076455220dc005041e106c21a8b5d006e4aaa21cc03714de2d7221ac63f16c2111c02b925f175a3cac13c94588837083c002841b086a535422f863f16ca2ecc02b9297106a364c8b082790d1e1a442fb875321c640dc8328eda886b2d741088037088e49ac8a4441b89ba15a4221800529aa083c01b845f0c7e11cc41b8835108e364c417841b16ca015c86d917b015a2dac13c888d0d22199c3a187030a7a131c3bc441b88e620e471f8037042245245ae439f8e1a1b92107c26515c5081626e856908860a3c1b7805508e6362446c88348353015c6da417f82f615a486340dd877a00dc02b808f0ad211cc8638837107205f40bf88151c7e47041e99149092a083c10281a901b90dbe1cf8db484cb311c1b780bb08360dbc04a843511ea10e413284b116da256461a4265883623d41b78439018209945c34439812a255c7ff8439185d255e04a8957185e2db4619926112ba304424892631869255e233863f12aa32f247ac8bd083632fa21ac0c11855106e1b780bb11ea00ec0028aaf06de030404a843512ae12c413d8ffd0f66205c7c1841a92af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c7ff81ab00e610d430bc45f0be257941ff86f921ad10d6009804903560ddc0498fff04ca18fc1b285f30aee16841218435182e225c7ac45a18cd238149904435847a10d405289ba8aef004c0498fff08be099431f874f2bca17dc0ff87230cce1ae43c985452af50d9603980931ffe117c31f88bb12720d92282c88d1b5a029402684f309ea13c41a088ab19ba08cc4b0960c892b522462f441ba5e64b0c2b48577088e30321e4c04902c6029a15dc07308be0f2427984f509e222ac0248ff32a86418496341ab80260ddc041863f01263ffc27984f509e204e413282bb0356168c708823d0836125435f86c50cd6090c2d086f51a16107451785051445125620d801301263ffc0d583771f5e16540498fff09e2117c31f84f3113e123616f84bb266d106e00981ab091a004c132837701263ffc27a84f30356384404183c9a3fa3eba0d5c01306ee020c15d863f01263ffc33381ab0c7e004c33381570126185c7ff408388be18fc0498fff009a22341f288770cce1b0404181a102c6126a15dc45f0c7e004c0498fff09e613d4278813906ee136c13282bb0cd24c842d18e110d7e1c0c7d785950d1e09e48fe83c9083616847c08bf7048a2fc215dc63f0026024c7ff84f306ee0aec31886f10bee125237ad489042235122d0d08d04221682378c45f113e0b7cb0693368b434234a4485a1163918c615d80130c7e024c7ff83770cce06ae0d081ab1f5d16865f980dd1a9d068622f85f70b42068444f42bb8026024c7ff863f014a0aec3328617893606ae36081aa8937117c27a873b1f5e221c2fb85a11d661a3c01680b502990aee00980931ffe18fc1328667057647f424acfaf091b1b1c3628ef4886b52241088c5e86ef004c13284350872055c049845f0c7e098c7ff9321075a19a435f873b120602f40b18377091a2d045788b3f0a9a2bf2246c0931ffe117c31f826326420eb433486bf0e76240c27b8489266e121421c81570e0602f426d804d2596123402a83f30d1e1a2c13c874315d6111c8b087bd0f82211c429849515fe2d2c550817b0a8112569c5850a86ef13dc24485a308be136c1e6803f11723f3c2f8827907fe01541e988131b2645841bb8af2886b004c21c8157086910e6049845f0c7e098c7ff9321075a19a435f873b120602f4a1392a91cce005421c84f7117212249c444398d7e117c7d7859519ba360475989e5024e053221ac0370026024c22f863f04c63ffc99083ad0cd21afc39d89030e0602f426d8435079213dc2448485092a3f3ca6a85f10c6209e414695e507fe188c2458055093610e45fc44958026024c7ff845f0c7e098c99083ad0cd21afc39d8903017a1c0c21a83c909ee122499b8485006e136c45d804d2596123402a83f30b0a1a3c34582791f22125424dc87d1cb112565f584398ae6142c4248dbd1c7e20ec6da847311310f2631f888d09e63ebc70885950d1e09e421c844700ae02b43de87bf108e38fc6da8d5d0792356221ccbf90dca2fea21ac09308be18fc1318fff26420eb433486bf0e76240c2d183cd086a22e427b8fcf0be218c42448485051a579431183ff0916015443e9166886b18fc13186690b4600dc1e988131b26024c22f8fff26421afc05e84db1f5e16543478279083651cc5f5441b8e06054424881aa86b30e5c6dd42bd9e963c8c8dd42bb8b8616dc15bcfaf1ffd085652087691485083e46a8666840b00348dd40d388a2297a041c88d0de23eba009cc47000a020c5c38205041e004c041826501a65354303841b1979083e04182651632020c1028265041e085406980350a32139c2748095096219c415d9065056e090c3f08a4e857718fc38042b7aaa6337a10ac265040a020c10780d3012a12c422f863f1fda0d642d188ed103a3a948b182430cd61fa42fb8872841f117c132863f2b1e083c15b824328fe442c6d6872f0e3a4a1410a85bd20ca0aec754849b004e005caa4848f07e2360491942b784ca155401a93e71775083e13285552b1e585422f863f079a083c121910b1b5a1cbc2d185dd11da40242ca88130d1e364c13c9473177205645ec420f84ca1554ac796151d0e0adc3d987b117722f6440b883702b223b448585a317c2256ca048bdc8107099404188bd041e2c9215dc45f0c7e3ffc7d585cf1d510856ac7863f096213944ad895d004e007c2e785bd245a10d2107c083041e020c1028265042a004c06994d50c0e106c591421584ca0854069821500760814b0a808304ca563c15d8439135a554c15e44398c7e12c4272895b12ba009c00f922d1646173c2de843592b21c749c042bdab1e2bd44d693e68577563c01d80eb12623e0c5748aef103a3a949be4215840a020c13280950a32155425884e909ce085415d84430e2a547459742bb840a09942aa80832c2a0254258851909d2139c10a8443057618fc15e8b350b5a40240ac8fed19c50af631f8247145a168c7f68358857700ec5688afa842b2ccc5a98fef2a3a2d02041c083122e020c1028265042a004c06985f108be579431f8d81075e007c1ff84ab00521d0c7e782792c2a0af45cc84430576015c24a42bb88862d64270856d11b1085621a82050a3213a4273951d01062dd430b8083040a0854b0a843916d653745b242158c2e110c041820504ca155441f94eb006e18fc5d2821504860914a3f8ba9176e) (ReplayFast.packedGroup 6 0xb341628faf20d241bc80f81d70cdd020e009901108be03041478e9721260e5c04187790026117c14790931d2e0304808855681470a3c74b845f2126004c06080952022155c027839704ba065c2da8121038a06f4337822b0571020e0098f1b08be0a3c74b8eb504ba089c15c83b121260e5c8c7818515aa062c3ae9011146621e2009c0a3117a345400980930c7e117c04180d30be257946c083ae81a7004c80280a304ca2c9c04180130866028c13280130106066431f8abb012612c47ff817f0856330408e884f047a107401b8c27142604ec5f480d31a490476427823d02e204720bfc083002605c40498fff0c7e2aec21580a319f209940cc884f047a047420e845f012618fc8e58a1310e60ccc517411d883a26e2041c013200a004c0498fff0106535426d80a304ca05fc1318dad221604742d1870316922cf421c815702a3125c0a8417f81263ffc0bf861700e610d20bfc0931ffe13c40d0411d8146004c0498fff0106535426d826322161c0c21c81571a124f2c691408384ca028c5938013200a020c08e86308107020c08e820f002601340518265109e08f40498fff101205fc33b833509da0d8c44083b7014a26da0bfc01300e6024c7ff845f01460e7c2c286f9075a167c0bf420f81460474132884f047a083c19a8881076e107450c420f8106004c02483648107020c107421580ae11448a487bb0159083e13295b50025020e00980931ffe099408e8083057505fe44083b71ad2286a08ec0a31982004c8028037002602f4049845f04c6442c1d68dad1ffe028c31f820f02fe13dc45c8489090a0134965839f07e61614347868b055e3e4408e8d2508a211f443e8f6a823b04745ff40a3917a08540518013048a099416380a3002614ec12242c79a0e564431c4245917a085465f82650026028cac880d704ca22f400980a3042a091422182c729d6120468342c7917a085468d42458026028c10a8093096222f468c42158026024c05184b108be3ffc2738215058e12a431d42159852004c80280130146099410a8199047a2cb404984b10c7e2aec0cc8b05041a3ffc215837708e60914192447388662cda1bbd4eb08862caa10ac013200a004c05184330026024c0518199096231346218211006e16b484692c3088633f41228cec8333024c7ff845f096218fc131910b28fe21cc2fb94cc8147004c80288bd0146066465f41b58dfe0c620ccc0130332135c10781b5042a10d20dac1b5002606641078630836b028c13281b516310d8e8328dac836b028c0cc8013066a18fc04986771ffe083c2d081b519850cd600980931ffe13b433b845f0c7e1d3c2bb868b20ca17dc1a041b5848632e4a448c2d06c630f20ccc1990146099458c41998026024c7ff84db08be028c0cc8fcf0be20b1c13c82150342098c21c910b036a055c381848909e60ffc02a833517b62a84611952d19c10cd627f850b108a36f46c9883b22c250820d0c215034210d210ac0931ffe01cc24d86168333028c661837700260cd423992a902ae024c22f804d1b5a028c7ff82650c7e01cc05e888d047a13fc1cf86f9075a16142cf83b70332085462944ff8ad230d2239c2650026098c11e8aa10b0a11cca448a3c88e7004c13180a319710cd60518c33066a0dde009826501461b24ada8bbb186a055c2a68c12866b004c13280931ffe012415d83648147004c80280a2858f117c31f85f12999083e31f809308c6019433b82630de906ae482847282ff004c13183c881bb05fc06e40a3800a1ae40098093014619dc0d595c10682024c7ff807308be18fc10741ab84ca004c1bb81ab0146024c7ff84d700e6185c11e934b09da19dc26d863f16524b9c2fd85f720c21a942bb83b70b1a10748c884b705c21684a8380a5058e0c2c07784ff0cca2ab45a18f591275028e13283770026028c36d8435047a06ac0498fff08562c843808245165a0834192ca0b142a02944dd832b064a0ccc5088a1d14960bdc19a470196622bec5768911166510d60498fff08be18fc21a8fce8db7028c1bb80130342020c36d41a181263ffc27984f508be18fc2f894cd1c22068433346db814606ac1bb82650026107436d8b510b062a9a36dc45f00ee024c7ff863f113e17dc7d7872322963fec3638ef48a0b38a4923831883431c8c0d08fae8147004c03981ab06ee024c7ff845f04ca141430b823d014601341cf86990df20eb42c28aa10e02167c58e888b076e1b6c38a8a990e1a2a5c566471596ae083467a47018b0a2a842cf83b7042a2c5a2cfc63f110e3b5a051c01301263ffc039861708be099445d841d00ee4644a3a859f0912140427b869901463f92282c01300e6024c7ff845f04ca18fc24d85050575126e0498fff09e613d422f863f1f9e17c4708829321de199caf28319014a219c0498fff014a18fc332872309350aee0b182ba8deb240c2d04215842a286a378c41d1dd906ae0d586b986ee18c613280d6886b17c430b81f9113d06ae21a80130126117c0d595c10be63ffc039863f0682083e2fb8cdd0aa21a2a0d5c01301263ffc0d58073086a09941bb8617047a16145508093009a117c7ff8073073e0eb437c869915a6185c31f820f2bd61a2c335859f0a0246441eb86310f260edc56e8cf5041628f2318ca3129710e7e22f89368333522458e819911160e7c67a44358026)) (q (ReplayFast.packedGroup 6 0x73c0df8135027638dc05141c58126035209dc71f06260daa09ac013045206fc22f863f026a1c7c96d8335014504d600980e784ce442a043c0130046099ca4785890b7e01ac022845f00da18fc6e78d69010e04ec073871f23b6360409a893d1ffe0b4424288a707f104d60d08cf481cf004c011826700d6523c6e78087268a117c009802304ce04ec0e2894a810f004c2df85d1056e04d422f806d0c7e087c38f92db23b657ac34882e1096a039c1fc808705e638f428c81d7090a4782043c0e700da03040ca80870255087e10f8012826b0b0c09a422384ce18fc0e98f1f005247a210fc0450b7e174415b82c904ce07641b58029063a1bfc7ff41d5958e0f3c56441a1952629cc1518a3c826b04d4185406b8026008c133863f0cd206840ea806a83ff013c19741d58026206c06b41d389da581a0d0c06b0046004c2df845f0c7e40443138fa523b6174425981ff003e08aa035c023200a036403580130046099ca47845f0c7e189c6ef8bd280d701ac5c4802280d7008c80280131f4a008c31391db01c6004c808824500d6068410f801f096a1bc20d0c013048a068403541c5871e4d2208ecacb15921da4549406b858e500a011c06b0046004c04982692386442c22f806d1ffe0eb405191db038a10ac24480871dd901d616a86e080470474035802301ae004c2e980931ffe09a422f863f0cd60eb48ed84892af5008e009811d0ba201ac04985bf08be29941d686a51c0a038c01182c503ae074c80f40238026024c2e8845f14ca0eb42df86a51ffe12242e9822b08be012c134802300ea076410f82af0ea2424a08ec06b2386004a051c06d008a00cc1118ffe810701b4022808b1dda06fc094822c80d701ac009811d08be075404180a31c0a38d41d640a3802601ac051806d023a01140e281d501061c5c8ed80e31c6a00ca0eac1d5221510ae03680450ba2174c071810d090a4c742f083f9005202240ec411d8026047403585d10b7e0adc0bb411d80d6028c04180130ba610ac8f194930026047431f82e107260352215c45f002601142e885d303864f2404380d523de464404a881b0a0104ae25a812a87e756bc17f8186879f1d9456542b7812e0ada1d7ce5b1dd90e7e52e8a55064229821c9c45f06664d221bbc9d713760a844e4436592a625dc26988b486c729ec5d0433d89de4e020c4c18914ed0c8e54c8a97159a1da454a414f86463102069c0e1029d01ae051845f0c7e01ac036833314ee034a035c01300d618fc04185bf067a0b3416280f1020a03e43338eb3009e05dc70580d526064fb219ec013009e028c036806b02ee025c07080431e9209941b1817701c23e5c22f863f0b7e28cc282833c86c701ac0bb809702923ffa19ed3ed0d82199a179d5eb052a1a420dec79b0e963e6a0bfc99913be134c4ec406b88be18fc03583332692034e04180d480d7020c06a801305e6028c16280d3005a037c170904b045a17ec03540d3812a004c17982c5203e013c2df8033003a06f406986a9247a05fc62643359c7a1a420c3c8b7030e08fa179c3350c7e117c17943358026028c7cb8335045a0476036804f02390cd602781df005a0674083935f20410bce19982d505b60b74009808305e601b453b80d486670e5c1c9869085e7013c11f81df005a51020c3cd8b05e504863608df8823b037c75e8133024204aa051c0d90107004c12e85bf048a028c0bb809701c2013c7a48083020a03e416682c51f5e407c298866f11f6061c96e8fcb0d4a1c5c43f8589134d020e051811d02ae020c00985a3202231dc8048b78823b004c0518177012e013c0708f49048a0974808932b03b6047447d424588be0a3412286891d2d0b1e14780d0829f3ebc0a740a388be0b1c16d82d5051a091474b8eb501450b1e009804f010633e422f863f04ba40442df8333058e0cd406982c518320c5c80f81d7246e230c4608323118a0d6c3c1889d00d357ac034433580260974199804f020e0cd4a4991e320410cd6009804f04ba0ccc08782c70ba2404420e931d23220342197c02903b10ca619789c7137a26fa15dcacb158e1db454941d3851a424c3a88e0082ff26ec4f589ec823b0474114841c810705fc009845f0106091418b81770d520974808804f058e0ccc194833501a201b4114949303a60aec034828900523c9219ac01304ba117c1228333009e226c558901f05be12dc3b9811b02420474ab281d7157a235c46584cd11490ca60ca83288667013c010802d01be087c0ec82c505c20a24792432981a2524c15d8aa10b0a233a163cfa500250aee0278f4900d10916009825d027608a4068406985c2407c75e83f900d21072115c41d07f105fe26b817e841f091452b833d15120ca4546418781c20974995818711f50686113901f039105fe041801304ba16fc0d08585041e05fc069420f88be004c12e8229027601b40218097009e03847a4820f04c904ee146813a841f004c80882290b7e09740ed85d11f5e083c0ab85a30455099674791e11d5508ae55084910456110c931846d106e20541e78c78848b0e646f28a5684572df48048c7a841f038402789d1021d068604180d082ff004c04b804f01c23d24036825d08be18fc16280f9020a075c91e9023134e0fc46c092dd11f504ee849838b0571047622f811d051a1a2208ed2dd203e3bb2069c0e1012e) (ReplayFast.packedGroup 6 0x25bc2218471106e20d426e9131227a18d4628818788c223a41c98b0318a631341098a3d030e0fcca7c82c527ca2a4c6208a8b06422a3a0f0cb6f188e001406a824f03c2122c06c82d327450786623800501aa0364a778405049e311c0238c4b012a0784a3a856d083614040f585850475141e2d592771b691416aa887ee89ff46449df8e9689a7008408744cda91222c2092c1631f5e0492243c06d090e120c4958032847729cc11d81c323ad131e72d93ad021d12760af91dd06f1126e34e94d2891709c448744819e42468c2e08ea9009a024c0b889af1f96200a1d3c5ab22bd08ee202806d14e625c406a81e1074e37cc2418e5b00ee52a4031823a88e7035c474840322c9112e26e85670e22141a088c12d022110fe31589070c6510e676495cc886b375496594750b2a3d7a217d18b294910ae0e494a888431a4c95f441b81aa0e9e2028047012a078423083a728e91046252849d0bad0ff6955800129b50f3e72d843e876b100c2f8845f1be23d921d2c83d074a20d21d7c27d10bd0eae230840300e60fec2f788e9009a45921d2c3a50fd621ecaac42d38822011c89c85b92b26459202ec24f0c6e09f422992d50dda36a46c18e2720e2486433d81e923a201741c182d2874f47cc280439b8f8a06fa19ec73f1bda17541f2430184ba3c842e9874d1fc90a263b18ac905120c043b28dd7158d0cae2e992e285131d8c56593751c1a0a22180c763023a0a2614495d881bb0374692830101ba004c5be8ca918ba31ec110832a86030c04ac880dd1a4a0cf418080dd00262df46548c7b007a1114b0e91ac867b0c0406e801316fa32a463d8c13088a15e401e833d0e4a4ba2180c301018e03740098ca9192a326c63d8b0f06931114941430181ba004c5be8ca9192a326c63d803d2781037606e8c4684d7552c1c38f0481bb15c4002832f06920372104ccd50eb21be403240dd865e1d1410480dd0ae21d8c009858b04d508ae41e883510f620bc115426b8ec60c045659249073a559c13e826b17810d26189847481bb30fc06e959104130d2419a876300261d142c585710ec6082219ac013173d03761a487630026162406e833500260e6a19ac5710ec60eac1d340dd8ae21d8c19a80dd07571d1410440dd98c615c44b9896f0ec62e0c6508bd1018e2c5401c80dd25da106c61d86350b46534219ac5710ec632043a28acb0ebe3e4c3ac839713fe0cd405143a7817a2e0a1cdc39b18c50c4e23080730e8a110c2b8831287371d142218571000a01cc2308471062720d418991d9105e09e42f18e970a860ffa1a4c32f18861d1422185710ec6004c23888370f62458c1218348867b098401e847125d220dc0ab881506790d26ab39292867b4c6492195c6866b1a7c34c80e127d90cbe0098c50865700f4909431388c201cc2b8844f0e8a20f441a91d910f620bc2f18f1507fe109c263420986022b2c1cc8e0d222a5762101c5c92ba505f613e844f0e8a39cc1238ffd1b92239c3db87af0412080c3f5887b1b260aa4ad3867d20e20e6c2c885eb02fa0b4a180cacb26ea2a4a179d3df1d0d0b468bd82cd90ae449a035c99d00d50b1e32086048587279c547832b15150aee15d82c30eee1dbc56d42c385762a7c3b58a9a857335a42c182ba856f10dc27484e723b6199a151cab515721d9455b41b5836a0c5c04b806485131d7c3ac82d50d321b72009c0131285099e21694cc81ff03fc46f41e581320792128c251124d0996232869a84330bfc10c424589da40d210dce07043508be04b8348845b025ca91422b889e0ff2111c08f2ba9087e027956483ff16542fe41cf82e654fa0e2c2db2bfd06fe0478832837b562c8f84199812e14d209dc573084104ce217868282571014a4d40d1927a3482044d3db21c501a607a8748804f1d2455f402385860daa009c0130046009c22f85f12bca1bbc31f8d810b8e16fc03487730e9e3b7c3168fcd0d6e409c22586a480d3117c31f85f11b0257942e38fcf0b7e36ec24595710f064f1c0de822f1dbe12d4af94027804618fc00985c70ccd008e01180690962004c044871d0e5e009c27285bf0d4a127481a4089804601a42588095002629940e2406980d238dc00980d108be01b4011863f0b7e21cc78f84e909ce476c31d866d1d5204ac0318089075d04ae27484e723b604ac16684a50d9504ae27484e723b6011443f86e324f6077c16b82d504c901a622f80d100da004c01196150b7e18fc12e80c104523e945328069057206542e8871d10e61a94013813b051204cc095413b80523bfa034c45f0c7e0974ac78fa5124a51fc2e883b5044e01a2068c0d10046004c2df845f0c7e04ec71b887282f7304c0bd8c4a8277004c01180d10c7e04ec94080d88277004c2df85d11d523ffc28c81c481a3008c0cc855501a104d649282f280d316fc17b8ea903fe3ffa011c02300d2004c1338dac810f18fc38f8313067901ae535899e80d301ac009802300d2088c11480130c7e206c0e981c51e3d01a6011808700d20e9c1c493491295028e63d847d178501a6009802304ce01aca4785d1010e55bc2c48f9700d238c41dc921b060200a47ff80a323b6122424289a681471a84519916e80d3004c0118267291e01ac02285d1010e16fc15b845f1f2e18fc06083ab0c4e29940ca8ddf06c201a2043c0130046099c03580870452))) (q (q (ReplayFast.packedGroup 6 0x1114039822f01a606742019475232217d48308e5f0b9a127c082955d25fe12ec16c82ad27b906760ce832124ba1bf4948419d80e608bc22280e109f22a8423688370f623cd42cf8073045e19c4230844509f22a8423688370f623cd4070819d044e4f7475a828b055a2e742e988fa844f08bc2ed83ff01c20b6416a82c5044e12ec81686a109e643741ae459f8ce2118422284f9154211b441b884700e602542a68b9d0b3a1244253849f0a123f9c369459d80a23b6c2cc832b199a04322a6c2d905ae3f4a069c073045e0144847853f080651d48c885f520c216744d784c7058a129c75a80d28a7f13e4550805108c201cc2ed83ff08da26bc41b84910f62498c79a8b7c86bb176c1ff846d095620dc41a87b1105e3cd429f8bb4861b0c345de426384c6024c22e86af2afe129c24f8fe720ca19a2186c65d000a15340d6859f080613e41ae8dd50b46169c0ab830c8b4f01342d380a686bb100c6ea85a3009a058c07080a704864afc5508a7108ba0d722d3c2432aad1536002865d0b3e153412d815702c60c366098057011e440c88688370502211c2b987570619167e2cf94e5189d167e627826321661536626925f1851142e24f90368a0b1c4455b44279fce223209cc13918a10c860c5925d23ca413474b4139988604e41908005084e02f45b74427806a0a3c74b8d670a0a109c49688be884f13e40c58aa1194a51dc61a87f119fa095c2134505806a15a426e92f70356441c45f8c2909c71fc4620432188d2004c05e8b9d051e0c8405e8e9708d2004c1e092f70a0a138c2b98469002613e4a1a828f017a0f043d98e3f0f5e364475280351d2e05e46098d6d226e124406d800b00fa04b410f45059d2e05e46b3850508d2004c60986e92afa32b2282ce9709c711a4009818b194d0f0601a84f91e6a22fc1e087f118dd0f065408e86864311a40098320827304e4621436f8d86347a171c2e308c6100c7b285f1096e12ccaa8868b1b021d4c1128f190c5d0b8e20194d90a0906ae12b849c827304e432e41878fe222fa09cc04d012611a40d584df030e00141e081391966098c05381570b4e15342488ca9234640dc2cf413980ae001426f8139012613e42348013078632b40d68aa30a9a4a5c2d38ca71072124433b8e3f206e36d48b68c38830f06ac26f8bbd030e06b42718c70830f00141e18573252e20dc41a88470eae061c0d68c6c830f111c02b8d930156001426f81390126497c0d68c2d182a096c33b8157232a061c24890371e8906ae0d58c13000a11a4285805705c656d465942e3ab6211a400981631eae096c253849f078630e41718cad06de329a285c4690a16004c5e7450bab6a303a1e0cbcf00262f420d5cc13000a56c46208bbd0e220f040d58c510787100c6ea85b92596024c7b283b50cee0b021e0d25f09aa30a20d5ccaf1eae127c24884a705c606ac652430d8c6e137c2228d5f218a20dc41a83c30782211c79f850b061a1c3c38386968bf717c43e4868c8bd718dc73745d78dfe01922e8c45d081647bc03689148b8f13c46fd41bf89be06fa1f1c15f0496027c3db87b51cc236f41f144279cde109c24e43738e2215cc1b9450d8f8a508a1f1c15f276a0f8c28645bf888a2fd21d2c3a5220514f6221853c8b6b56ac8814425849610922d0c24f00ba0272166c2cd1fed01763db805d0f5d167e22e8e628af31b0c68b437386e621c42138ee908d508ae13e822a8aef15e4367943f1d1915c621187b88aaf04b4118455585b637422a1c65b07c914f62238c0a8a7744bc88141258126049229cc161187d14d63618ce6886310c42ca8e748a63093467b44c1a91228aa169c973218901763f5887b1b2601720b0c2d302c1122e5ba953918c912068d287af228d0b4e627953d05a603945de42d398960b4c0728c47279e0014245840b03361202245c4430ada11c441a8d93033611f40558001098112060ca847d13f511ce0cd842f88fa02aa215d10f198d10864668940846308c495a434393660d0a169c2d3189d106e35e853c87e7125c7c28f2e879f1b0c68342d382c231241698c4687370ef41cd8f528727015c15e433f87ee45141e743378f360e2c3c942d38c9a312a0b0c1611885088e169822286431b0c68e42f580da03cc07d842a8587128c240416182c2313a11dd2a9212a468a0f0c569193d05864a1816120be05846238aa1080a4d3a0b0cc4702c20012001c003000e4bb20c3d4f3234505860f0804d02c2100c6ea85b908e50586161818703c2013417a8187047a0584137823b141505860f08187058605d411d8c4b188e07840c382c3009a15b42218471107a1fac06b823d054e09e40b08e97085e266a0b0c16105eb090c17a916882c313e404c8a0b054e0aac052826f06ea0bb44dd831f02c20e8a169cd830a7241c20b0c80b0f9a0582161c0d703c2061c62383ab047a2a842c28a3d04775224596820d1631061e0c380d6838f4ed4a5086b2830f07840e38c4b188e110c2b68471106e38ec90b8461066e061c11d842118a108ee79080931da2468c2d185c10cae3aa49c8418788e220dc71d921711d229cc05289e7030e31045818c4d18a2084c9c2833f1d09061e79084610126061c32295cb21d5071e62381e1154211846258585047623a45868c9d042628f4ad794f918d2093453980a5038e13ec161423b92e6) (ReplayFast.packedGroup 6 0x126c99b8cdd0e4216643c5937f2a861b1c06f9175231627a4ad6425388d2004c9ca423b9ace11a4009809509ca156c70e8645234641549bf41ad834e00940d6800e83ab14e43b195d70412162c1db82ba835b06b42198c60835b079c63141a7804a518a0d2c0250bcd01fe90b951a803f20b42018015003e0f7c70e83b4801f003c0128cea80634b9c20e81d523210096581800f004a06b403f83cf08d200c42bc407f801e00940d68c431892069422f804d034e02f403f81712a32096c5ea844708de20d46c9819d1989069602681a705c602f422f809300fe128c0b890e50bbe090c159831b04762fb40d28211064a2f9211dd25f189907ee33b850b01d906b601280bd035a00120f3cf3321ca168c1218842835b00940078c43035a079c0268171284e313a0f3c04d08d2327c5e495b5284e098c60981571542163c64d41ad835a3cb40b88f3321ca096c2d18243108630ec1e38bd0835b07ec0d6853d154211ac41a8d9319362f240f384d5033906b62018dd50b463a4c0d68c69154232846198253257d07ee624845d009a1952012cc43000a00940fd820788d2004c62741fb804a19740078b6f03f63124abb8d67189a51dca2d846f106e1ec479a815704ae119c04a8c290f0e31020fdc0951892387433b81fb28ee548461441fb9ace31320eac461012a139403286410d023a5c3c881fa814f11840398095095212cc9d59190804b310c002865d001e31240128f2d040e08ec0ea8f9f014d089616f936283ab09d40ea846d106e1ec479a815708c201cc02884a31e6626bc11283ff1ba63a5a112c051094626bc7a0822507fd09d622293d084772e747cf8207014f1184039809500a2128c79994430b9e16f424c80e30066029c2ce42079e5a118404a84e51faa09d411d8d35088a118404a84e51faa4be428584a31e661fd49aa8fa9040e3cd42b28e4a84eb118404a84e51faa2e0411dd0cd2afd07ee27284b30a9612643978524804b31242308073012a11a43258f2d16de09d40fd80531e42128c79980250b823a5c7548fd50c921a84103905307fe176c1128032804b3c842308073012a128c79985c11ba63aa41ff8fd5004a19242c586a1040d07ee0fd823a84eb314404a915b04ae1fd4620423b987651dc65742259e6615549cf402580a63c842308073012a396c9ed8ea91faa192435083ad0dee12ec16c81270dc2009474b4207a2da0eb429241fb806a192c2228a812145079e619925f1939075e100878c83ab15b4653419d88fa496a0c2c4a3294d03c6710916c801f003c61f40eda2da3d14253843921c5007600e80f101da03d411d401d803a075c187417f8d7e3b6a0aec15d182505160a28dd7249604720a2c5390ec6161415c81d5076e47341b092a8827305fc0a2813920d63f5416d818515a654ba0bfc46100e6025474b817f032e0b6c11281859cb612ec019849f1f2a1e020b7c4f908d257ea09cd06b08c201cc04a829705ae07ec09c414f809a1d1c0b1819c828b014432186410d02438c1ff8f951cb641fc019413987fe396c2d94125888e16fa007c00f1605029ea63846100e61534048c25d216501fe22f804d02c63d5c1e280a7094e10dc27882ad0d1e17dc092402d82be39bc12b8570801f310c09c830d017a310c09c830d000a003c01640118dfa175a007c14f000a0c340b7857323ca304c26f809108c201cc05484f91abe431441b883d1072001c00780110f621f2c43d8e3f25ca01f403f82f1025e06140bc80b5028a079c2a5919107fe100c2f18b7f10be081c13a41e7a18a24740f3827586f60a0a0c2cd5f107a21ec8628637088a11a474b88e305a609e4158858d0cfa19ec49f87630706273a0b7c005061a053c8f28461012a11140b78c1322662e020b7c4f904c25424177414f829e11a431b84f90b0a2a844b7897325da312a0a7c005061a111433884f91542053c23688370f620f045c0414f80a211840398095298e05bc91c814f030a05fc0cb82db0f0200cc72d822586420ffa0c2c46100e6025474b82870f0200cc0718e5b282a0d1c1ff414f84c205940a78f3720ce43ba0a7c165030900b60168637088a19c427c814f225220dc41a87b1044a055c3548185830a1184039908f045e0b748c883ff0806176a112c17909f23cd47158b7318261b949ac414f888a3a5c13c828b05620ab4894883d10f6217c2f19475080619c427c814f02ae440c41b87b11e6a2dba0a7c19d0d520c5c4eb89c5029e274a0dac5cf084d05fe16f812707fe17fc52d88a881a70c6437e81b4805b01cc04a84f900a2034c0bb86a906ba100ca369475232234042fa84fb096e05fc7228191208e0894016803307be03d416282750b9a01a2162c9c106520ec439e402d896e0144201802d20c2173416281071ae254c20bfcd0128ea01cc04a8e9705160ac415695ed062e270417d82c505fa418401980f502fd13ee2348aa113b50d76069835d189e025427c86a908c21114abf82ef0922136cad042ef8d5e55fc17790e286bb13e4354817700a211840398095088a19c429f80331cb60ffc1ae939f05b60c862ff8a5b06410d7623080950ce23a5c854868106432b4c7ea42dd80a226bc113c49f0975034e028867109f2034c0ab819d28da31bc5c0419da11e0384039822f00a211842ed83ff135e127c25d82dd030a13ec0a640d38ce2)) (q (ReplayFast.packedGroup 6 0x2dbc025c40500da117473a80931baa4b2c30e872701f603bc83a92a8804b00948aa400f8abe1574276800e804b20f441a887b1b26088a004c0091605003e27780f0801300940078ea108d209d403f81110012117c0258081242e54641614081809602243258025001e0a7c9ca804b001202f4044864b086a01cc22f80930fea096a025cc4900960224012800f0ae64e3441b88471c76071c620404ba9f2012c6248025001e02249c68c29107238fc41b87d30426092401b8506809702f46264009800a01fc08884610012024c05e8025001e022414f864b08d2013402592172a320752025c0090112079c044864b017a00940078469053e08f40048caf18760e9c3078539261e0512004c07f08d2022405e8025001e002420e919128ea178c040804b26c2068ca0582791d2e152c73c8aa681030a7c11e84c0801311a4044864b004a003c14f8081001214e435a81388013020462480a5220620dc41a88391c7e0224012800f1c764e1c05e868507de11140448637004a003c26f81170012001c75f40a5804a003c044927f29f231c4126815d06e5020623480bd004a003c14f823d291202042c28aa1147902066248089017a0094007829f291208f4026807301ea092450580a5137602042118445195e4e3443680f6810300dc0448025001e0924039846f26d220dc41e883904f21f4c35d87eb1c7e1ab415591bb010205741ba82ed001a0e8c0db81b3101a16c415f40f59876440c012800f017a0224a44829f047a23e461d93bb182620f43f580f5048609349548169185903d60448025001e23e415382790d5a30ec9dd8c12817b03d405e4205840a06da07ac07f004a310c07a83ab000903d605e807f01ea04420d1c025190103d6002807301261174012800f01120a7c325804d08060f7c47483e10a160fec2d185b91e3217d427783ad0346019401986350dfa03d407992a9048609bc32b836d10ea0e643f682ab041630a213ac6c312810226044800484a713c4032408981122c0a0c8ce81054d063e1f885588113022403f414f80d200ca0a2c025001e0a7c2348f2d291208f40b08789147904e623080950ec608244748583028902266278111011202f42198025001e0a7c234801329ca01340398461012a053c09c4089822201cc23080950d5e02f4026818f1f2a40040798088831f02f4088818f086631220c7c18f08d20cba0c7c111017a5394012800f053e08f4a4482531d2e063c0c884f929ca013423080950d5e01cc177957f21c6154c1ff85e320c217e4881803301de0b8441e80f301ea1fac3d192a904860aac1cc830b0d9a18546264253a9ca522413c844509f2118404a82ef2afe136c840849122064da441b8243108e4aa497781571f1904ee13c84fe8223009462140bd88d2009474f800e804b0094581402b8ae61e1423a402588d2009414f802b2a79017e13e94b7011e1b0c22283bd2206536c9a0940b107a000402f887b2586446c6c185af0b4a473c23f8860805700ac581407f80fe09d2015c005050a00ac14594e705160a1c0158025027602f401c8469002605c4872931104864bd423a8491106e20e43e98e3f0222332a05ec28b017a00aa09dc46900560a2c05e82870026094c015813b05170a2c1478287804a00ac14394e7271e440c2228039223620dc41c8e3f0fa612440b88c290223082c8dd811101010a3e2348334805700ac142c02500ff0a7c2f3402b80fe00ac1458469002640145c1407f88d2004c0158d2f005611a40099283088632a4234801300720094750807f18e100ae145802b06920a12015c02b069233ea015c02508d23a7c147803900564f044fb8c328057440c41c8e3f088a00e488d8491041600ac040428f888a304c4948c4885170264143c4691d3e0092141d0ad1b850a06275816706cd06be2be841710221d3c25b84b3032648140d7427f814e019213ac0251605098e98d921084bf11a40728be2835f0e243cb413b82e21ca40498039079a11a423080a700ca3e642d18f7d07a6205c41c846d0aca14b4208859525cd02f62ad80a782e214ac8724025804a30fa03fd27f02ba04ea018c44508863542012c025017a009403f800f035e00c40538b6e81bb32c48fb8c3c814f11a41e680dd18a611a400980a7088a094e2218ca8814f1ca4198856508da2b3c7274031800a11a41e68031014e2dbc04a846509ca019423480130f2240dc8fd82430cc64c2c2b28e4f0477111462841af801e313c0d2c63d16dd00965de81a50cba01fc007819b02f600920d2cbbd00fe1974ac8800f00fe19740d281af04be3144049867708c6139401c81710ca615942be90db1d6e04b49bf87f3021506be32e90e500fd06960d28c4e835b0cec2bb4025888e431c8c980251e1d06962229103106a364c01c91511b72015c33c81af221a3c3c08982f1050209fc3ec407f80fe02f40d28bbc834f2f3c6dc8bba834b003ca2b8c4880ff11a4007807f034a004ca1741a5801e01fc0d281a716f600e49788b7c834f00145bd81a7051e3a5c1e68469083a46442a58573154d069e0028467051e01cc2fd8e96834b003c5cb945716b501fe0078c4906923142012c4d126ee1ef2007c02519ca00940d281a7035a003c29a823b08ce01fc161423b9ace11a4009843500e6119c04a823b04a6096e0ba804d09463ccc80a89af0bbe) (q (ReplayFast.packedGroup 6 0x357c41e887b005d044607b804b005731240158c4c805b02ec0164101985654945df40fb800631e2078c28d038a4cfa02fc49709b1012e234804b017a2dbc07b80e500be485c07895bd04bd03c60498381001254dc12192170c6a111c14180f1000a2abc21540f1801200145578c5e80bf11a407b80e5177a03dc04983810c6a017c2238009000a4e9455782831899017e22380f701260e0431a80090a6a2abc677938f0505012e23480bd0096017c07880e501f6485c0808bef0126139422e80650c6a4e3c223846f106e340c71d86590e061c2c0b8909b1a71040602f836e81f711a402f80f101ca002404984e518c60dbc22e80650c6a0404223811101f6102c8f785ef0c92439413781750bbe12444378cca8223090ca9b91688203443c5ef40fb986e42ba07ad10f187503c60018d1080bf11a407a80e501e2017c5de40f181e203d429a938f01f6024c272845d00ca002490b80410462102ca1891ef0b36192434c83ad1da615f42a48cf5076e4a6456e40fb908616a467740f58006002405d8bc3000603c407a80fb242e3194418940d074903ee90b853081e3002405d80f701e236e465c40f78006310a07ac00319c903c602f81a6814b09f4a05404b817a11a49e7802c806305cc3ef402d80062dd200ec3cf0007000c2348013189e012c23480030026002400e802d000a00c42028573269d00b6004800500da10140018eed096e01dc00e934305c239fc0528009000a00b40788047080a0f8c07b8003003a2abc07a9255198d03d6127847501ea20dc61687b123ca3d3c609402d801200142028003155e00b403680a51dda12dc03b801d26860b840048c5f28ee39fc61540f78ae603c207acaab08464272078c46900120014202806d00062abc009801d0062029477684b700ee4d0c1708009193a51dc73f8c32814b11a400480030026001400e8031014a161405d8e77080a2a9a052c009000a007400180f108d200240018005155e117c73a85e3003a02ec0528013006239dc5bf8b6d041a16ac309847481e301b42028eed00ee4d0c25b9330814b002400e80bb005a2e3a018c405155e011c0f58030810705cc3c3407f88be39d42fb806d080a3bb455780470126375496582c1090e19dc6f9922101050076004800500fe000c22f8e750bee01b42028eed014a024c6ea92cb058219dc17a8e5b1be6007455f40a588d200b406a407f8006002422f8e750bee2abc20284690026011c196402d8006081c03f802d010300240608bbc805b0024002802d010209642028a690096020405e844700120014202802d0ae64a5c4a48837108e1fc46098651022d02260218c1281030014004800308d2004c303803080ff00140048969000500b605e804b005a3102025c009000a417c6244003800a002482f800280634a9c9d184312915000e0028c49009600c40048405008e11a4001809900fe3fe491c80d48007012c0048405008e000c7fc923918a20024001803108d203542028f29010202240ab92a90cca0a6461f80a50a0629fa052c27d177902260049261009612449318c4a800700c40258003001210142348ca71702318465981e1017611d40b0822b179d0206a28804b80fe0024202806d08ba0fe4259804b006211a4a7180d5012a1aba018cc49017a00c403f800924c21244625926302b6057c6098c411ee6521203fc003189d00c66288c490012031c060800300623e5c052824304b201fc637809f0f6220dc94b8bce80ff00247cb8b9c8063111405e8009080a01b422e83f9096639d4001803123e601fc095926129c6255479486af182618740ad872701f6231a03fc009187215cc01d92e9008650d2018c0091ff230e42b9803b25d21744a1a4003806201fc29e808108d2000c60f8471106e211c71d80d518b611a432585390012101496584910112401c6a840898c96002420284691baa168c9f4853880073124628807f011202f407885eb0c6e357c41b87b11882312c0018186817b00240638b6e811301fc3258009011202f4078c569189502260638a8080ff3144044807f0062020467580f1048609540528cc281e33b1c05ed2bf0b464a9c004408980fe00240258b9680ff01fc04480310c9602f412180a5150502f60468ec71abe20dc41a87b11c76027c04e938509fa43fa052c009080a01b422e804b008e11a41149023014a17348f981d902024982052c4052786475a044c00900960fb4018c08100120304044803118c600240608469183e11c4325853906263172044c081014a111404440a58012030404080a519d618dc004840528ea178c06080bb00da05bc6af883d106a21ec33d82791ef61ab40bc8b7103ca38ac61240a58102022600480c119e50206234829f0112035414f8089017a020429e864b001210142348dd52596168c24885390ec61ad42c48471257e029441b82491c764ff4381828929da30ca05ec089053e11a406a8081011214f414f864b001210142348dd52596168c24885390d6a34bc052d5e10e1243dc12188372552211ca654089847600242028081017602246248c510c6e312c2b48003237102265cb94750bc6483c238883d106a21ec4178b9f0c6e19ec09d8b98810308ec004804b0102093c5b740818012012c14f84691d8e0354004840508e220dc3d8807f1892002402383e31e9e124c620407f8012) (ReplayFast.packedGroup 6 0x23c1df907923f100beadb8c54804b00b40b5819109f200940d18c29187e09f412388e7188a11542038d61150e00ba0d1d2591885064692c860709f21314012417da9fa389a0b5c02d09f200940b58c4d02fa30a40c3cc431fde30fa0becea7297e05bc01a816102eb317c61593f918ad05be5888b051b562c2a07bd51302d200ec07b8cad0b42317a07bd51302d200ec0b78fef18c2095407b416f98fe168462a416b89f200940b5816f27a613e4012816b02de30a47da8c4282df3134a5f8c2927f231120b5c0cd160505a661592d518710586a44959a828b4c9c627413d98ae2a9462e413b9b5630c209ccc651e4e319a095d2571549049622c8012822f04a425d4111806e368207bc03f1e1903d622a83fb297600548d940e988aa10047668053036246cc2e084830976029e16f85ff2289029656e820f1a09017e48d85db150e1402025c57b2be9011630890fb23f10106624802580be2dbc0228025009601045de404b880e115404980a708f6080c306404181ee009422a80c9080e30fc13e90e5048649640b88d610126012c90b80a50502304c074804101ea3d4c3e1887b0fd61ef471d827d07364e146c182a909c21da465540e98af6388c2e595f4809703dc01284550192101c61f827d1ac203a40cd8c130082012c07acca7196a466c168404b84fa18dc904804a80832c5c0208b0e81d3101c54340a584fa2c246418c651ea658a478187e480972c0461a8c3d00ae5002012c0f701ae03dc02580a501ba09f4229808f0ce20094063819b032a03d2012ceef01aa0ef4872824302e2024c272845d004a50c48f780a7096612dc2f185ef01ca1bec84c854b20d21fec4fd8c13027a14a2025c40b01ad01165b780fb177a012c01680c90ce203a492c819b18260654080827d008a322407ac47d053227e2022c0f51c4e2c3c63d87bd0f7e00e402240e98af6115c064925901d1012e016847708f2103406490e502e203a40cd8c130202012c07a84e1161631d41cd95b7191a09a4618404b961e31ecadb804b186a4004653410198ae233462e40e982e2139471191d5092204040748b0b18ea012c64640e989ca03a4627410198ae2c1462a882b00723d5207dcb6f01ef032c0164045902a38fc411804481eb4fac71340e98c6e09f40308e2723ea1efc3a1882323021562000c00119f103960008c9681bb000467440d580023422063c0011a4903060008d26817b000469440bb80023302052c001178d017e624802d189a017c5b790e501962ef41218c3f2b522c0a040c24301022c2cad48c56810336ac61f405f81922dba025c0391ea61ef440a8f69073501160f183d0808315bc166402d8002311a015c001164d009622e84e500c900262d6820d1bb60f52002c0011a45000e5ca800188d2002400280c1005a009402080010026000c650904519010096015802d08d2010400080130006088464080250f5632da020c445005603dc0b5802d800a4d4c0044005800a2ef2015cc3f010200160028469065e000200ed1f30085001600280a9005600b2002c02d01ee111c0028f4d1891001600e80090452000412e8045005a03dc01e92af0b4607740cf9103106e11a400285b50e5e1ca42c58ea926350016002800909ca000400e825d045200b407b803d255e16d413185a30a3a3f2412291fa805b02a4234802d017a035407b8001003a40040ab826901d2137c1e48c12805b02f46248001003a02a423494e701a900ae23488e0804b11a4000801326ba28ec654401d803a03dc0158025005900be6258c3f02fa314a016c099007a00bc016827a805f00f4000915327ce20dc12194391df100b611093e6804b007407b80250057007407b8447005605ac615402b81ee0074054955b003a03dc01e844727ce00ac7a68c32805711a400080131876331c29d8243007a4abc2d185b5282e4c6438180dd035a30b2012c03d088e02a449780ea803b009405e802b003a11a4000801318a211a4000801301520a6461f827d001200142058a7c803b111c00e802f003a11a40008013000600246408c7918f63154016827d128a4914609401d801201040009499005a30a400e91f7189900b623480010026000c6408c2f18fa31ec62a856d041a09f410e8190805702f42204025888e009407b802b0012031c016803f25f50096002845d000213940128b6e805f00b401f911d123e327200ec4690002004c00e402d88d200040098c2b18760ff4619402b96da4dac5bd4025812609fa00ec91f195d0006627800101ee11a404c93cf000250bc07b400180022dbc00480bb17790006000801d001200145578c50803b00ac00e8c4b088e0092015c0bd187d000600e80f716de312c234800928de31345de802b088645442378001106a364c239401d817a11a40258111003a0394004800500da1174557840b28620fec25585e3005a00bc05280410ae62ef4002845d0012102c03683fb0bc650c42558aaf088e11c441e883910f621041d780f50aae017a052c11108d202f402593cf003900be5e480a5194100b60048005155e316c0b7827b024a125c0209129020220e41188841212d007600480fb005a00242b9802f07da0074036845d155e102c1fd85e3022e000c1758008822f000c2238471107a21ec1d78d10805f00242b980030d863504036845d155e102c1fd8d470bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x46cc0d891f3093e04a473184ba810349cc02686710152058caa280e9010106de0488c3e836b01ec04888b281d311540cc80e881af01ec04880a901ad04ae03d80910152026406740fb8442306a04fcd8f013d0246048812b0152131407d412b805a03ec0da8035013202a4004804f0122114c33881b704ba310c0e284550256055c0eb8df5039e204c40e8c491b263a9445f8f0f034e416a095d0092072080409541d7988202640af8aa905023122095c6070b46513409541c58c0e00d403d86710832513c62293051b4220844f1841e836f024407d81a3a85e310a048c0fb013202a40048091036e03ec04c80a9001200b493981b50ce2068c22a840123e63b342d18c4f006a18dc62490ab201a090c62087f1038a47a20d1cc4f006a3124622900d034631043f88c12838b1c1460941b781f602640548009005a49cc626802d297e03ec0da8099015200246278f330b4600d431b90ab188a095c6d081d7188106d658181ad819a00b20d3c4f309ea476c8774043812e010c3be412b8b4604ac91e81da832321347b1418780a60cf20bec451085d05be158826a82d71a8417240f5880203d20b4c43704cd05860648012824b0494af24145ac26004a09ec0c5002504e689f80128257168c30441178942572a07bc05303d502ae3758e8681130eb439b40798d3a1a64a8f4045a4f6373c8b54043823201e201dc575064500be4d381230219009670687590df2149200ec1ad16990026012802d00122dbc0178c4918520074625803b019e159c8f8806d1886125cac08915182500ee01d804307e63112021cc7502fa315200ecb6f003a05a4017c01d005a5664012802d001200745b78c49008600bc6258c4f09ba103422a847b0aca0954883849d0f5e08dc60980512b0a46cc20a8c40808700bc0218c4b189e1374047863704aa01145228c44808b18dc0478b0b274e014443595850b46195a021c03b254a216c02180cd008a32340be8c60808b124448085a3011e18dc96a8ce318ae105493681e5108a3d8a021cca70b42033462e402f986600bcacc8c38805f30d42b384dd0ce200bc14e8b0100ae00d40d58327185a304c0289585082a46ca017c6370ace1374229808f1862182c9d38a4510a22114580908706f24a9442d847d082a30b200ec009005a00945b7802f003a079c614401d805e0114338801d01ee02ac22a840900da03348f98043194a31f42b384972b020222021c03b298a315462e849709ba159c891804303c902ae01d80ab194a31f41f98c8a815700eca6280ab18aa31741f98c56815700ec229808f022e13742b380ab18ea0ef42d68497109624042148703027218d4915411798f6064464440f7819a05ba00ecc33186a30bc2b3803d092e56041f98c1318621154204806d003900be022802f022e312462694c501ee078411e8b0502c210040e240f7807619c407b8455080206c48f980f507ea2c0c6258057064e08bc60940f7825631142b384dd23f203dc0b581a7104218d43a287b1162e52c44a78b0682572c3c9fc8c88822f19c414e92a523da045c64580cd02fa317a08bc671053a216c92b840f019a045a017c6711866331c61a84dd0ace00bc5808057006a0c9c609805101ee30c422a8401036246cc1f08483036903de22981b6805f30d46638671081e0a74952885b005e30c2022c0f70089045ea62813c81ef051462640458ce230cc66380f7187230d431b84dd02d630c422a829d080206c458091f300ae00d41938c1300a2025c08b91b2805f47b40954009805a0094004804516de30a401d81691892061c017849707a2080e40e8ea505ce30fa017c02f1611061e0b48c4908ae104c23d85651886125cac08c13187e08844af85d1188905a630384c4808b00240169599004a00b40048b6f008a23dc6248c4f0076520c6294045808a23dc6198c3d18722c0431b8709006a2a04738404591ee4a9442d8ff90b4603340b4803f008a4b5462740458076318467a863704aa1c24735900d03ca1054671403f993e4b5462d4009805a0094004803f008a061c0f3c1e702de080c63e8c5f273a2c42101d4c5160a3ed462a41e7a7a6310c7da8b0283ab31e47da8b0c830f00940168009007e01140668187189905be64e8c791fde316a055c191188501162298c33185e00f424b83d1102620746c98ea505ce30ac0668b0100ae224c05588bf02ae011207bcc2f285e03da01fc009005a00fc0ea8c2882c3315c0b0816e83c30f9c0b793f92b6e317a0eac1d5188a10048d88c4d18a61b3ca618ab483ab31348fc88290f5a06a4581404582f239b201fcc29019a30fca628c4c801300b4012804116da2dfc0228b75092e00fc1e88813103e47e45bb80090daa2b7a004cb7f16ea00fc8f885e3019a00245b8404596fe2db40ea8b7104fa083402295b715bd01165bf84570ce2103c95285a303c246c42de9081170a1b3c0228b7723e20bbc854861d11d507865bf8b81037a3cec5bb41d596fe033456f821103aa2e1436781e116ee10045158a35156907868fc81dd8bca209a0ead1b108024fe45bb41c78252089a0e2c2111455045e2418116836f05ac0d391f90cea248a0b0c03502c106ce2e784a71db506b65a38f3b169d069e22991f9095a20920d1c3bf08a6023c26f815b28fa3de43d78d930ff219cc751419180c23dfc075416b88a6) (ReplayFast.packedGroup 6 0x297c3de8213102a31546e28c6081472c245899287160900c660980a9285e2c2463d80a318fe00d4228848114be31941008211006230ba06ec0a92c2a01b206bc01301aa03040729287285e037201fc03f1d4e00b2068c09709d6019201fc0a903fe304c0168459043a034406680d7007e2abc2b2820d040e18fc1168c1281a308740ff802d015208a40bd80cd0af612c40de95632af2034463e822b19050346258857b0c7e02a47f68e55036e03420bdcc13015206540bd8c7b0146233463a840913f505ee066863f08b2304c0bd822d845a08841738fed22821ebc64491a518cd08b60808c1282f70334054819508b218fc20491f1259e17dcabc822d044228b42d18fab02f62372116c0a9032a317c62e8cf508fa1b3c4fe4229843a07fc0548b7f045212c40de9579170a08ae3678988845307fc0168c13015206545be847d13f61024106421d83fe00b410e803f155e089e609822398962334622420d841a2df210ec1ad16de310c8ae8c3e841b23345bb420798f6028c4688c7483ff02a404b84eb03fe1164032863f035107fe0548003002603540ff80c1155e25040758c3f11de0b9a0ffc0e5000650bc9438c3e8367563c292918f06b600ba0c7c18f0d1504d623c83e080eb079c0bb40498026116431f809300ca10cc56994c90196012403a9503115a22ac8718341259607d40fb914280eb18fc00984590866161c0d994c9012601940658401297a01dc24f84f7115a1c5c0a2829500ea04d20fcc01308b218fc0498065019605c4273848d113e17dc43984110a5904d609a879483eb1a2c347889f115a07e40fa88ab006507ae00984590c7e024c032804902e216042e484e709d2144423c9001135e05a43338e110b2a072caa48eed0d8e134a0ecc01302721004acc81b30c7e116479984a30b7a3aa4292872903b1021e043906483cf18fc6d683690ccd039e00984590c7e076407388fe83c3106409c41d38026116431f86e723621d3c20080cf0d1607fc1568dac837b004c22c863f0dce46c42bf874f0d1606f406b861f0d4e033a0dec013236215fc3a781e10e561c8c22c863f0d161b9c0de80cf08320ab42fb83f11b5a17740e98f6e837b1d3c2bf84592ac60334a8181bd0d461e6437082d911363c020f0c01308b218fc34586670f2e1e4c30d8303126507060e0806483b3582c4078dba83af004c22c863f246a23fc33341cf90b6103c066891916a9072eb05875d02d20b6c6ff41c989d6025c0328791046907162d18fa4815f11446c9882f015e150413c8743028906fe049867701d106f622c83b7059e4cbc3a7857f291a15742af8489251a3d420dbc3b7265e20420dac049012601ec22c829f1e0e128c79994bf24b205c487284790a5a26bc2ef8b91273243ac273960b1e8a580442e4129812652fc1e18128801307f432287db0011017e42d92a500ba103c5aa8df300be52a40e58908835f0b2408341a9811601b20c9c57b09ca3b54905403f8af600fa0c2c57b0ca505ae22c84791da24b2a0b3c17307521c84025410b880e05ac6bc406d88b2025c275816701c23a448209069069e0c5495c8eb700da042c6a9858106a503c623184171022049c0c9833301e210ec0d7416b88b2101cacb4163894605cc8ba90031d5a0b2c8a6408b8af6116404b808a82770ea4390412b89ca15ec22c84a31e66061492c890d18421afc4d2812b082e15643a98ef68257049c0c984bd01e24aea03fc07f155e4e8a094c459009a555420091b309361b147af907315a616540b1822d04660cfa082c3ad030d03b63a7857f01d9017e02f805c81f7191c32290e307c903b63fb9517086e20a4286855e81d30144206958529f60f7a048c6470ef5022e33b806d89d6025c75b94a6805352f422c8401005211ea020c401297a014424f804107c1017e42d849f081e4a940238b5500da07ec1198e5b0392022a02ecaaf0379010e3228ec909562002014c49f00f201440768ec9115a1a4415782ad03f600a40ec810511a50106362845908f60b8c7af8ec90b2a1a2c07a854907ed00fe209913e803b01e4a5e816b093e03b2004c097001207f433b864521c5002676d805101c207f432285d90d8e043466685990085001eac68c730351001605480e9008202640048007012219c4027801d005a0a6458181b704fa0884624800511ce00fc622400581d202a402080070132002400e8005188500fe22a840923e201b45aa92b300bd00167cf8fc7000a103c586401d815203a402080990012001c048801d01f600fc0db822104fa04a462182e711ce0174646412984fa114c8f885e318860b9c3db887b278a313a01fc0dd01ca00fc06a40fb960a2c4c584803f80ba0b9a00ec01d01f64a9475385a3007d03ee04c9466803b2c140158b1304fa4b542d1801c81d300b407480c9000e2c0a074c1b701520024074802d16de001c1108b03139a4c0462140e9836e001c0168b6f1606313c2d092d5007a168c9528c4281af104c23d401da4e63b3479992a508020072040c45704a5001e0db800708a602a413e939d01f60102003cc43036a035c00381b72b6e543402692650ce2331c074813a800f035c0949273036e3d4c3de8e3b0f8a06d4054812b008201ec04881c52c3202040038c4f037e304a0e2c685270e32b2094c1b72b6e30a2074c04d24ca024caaa84550802)) (q (ReplayFast.packedGroup 6 0x116400b80a900f200ec6248043008a2e046468035012201043d7809b117e00246374045802e00b422c802b005201e401d8c4924e631140488047008a314c39b86cf0e122b62023c45901d9010e0188b028083207c7f0917f086e010a01dc02b005200c400b8c49160600ec5b78c4b0ace137411381ab09c500ee02b80290056005c5c08ca7191a00d41938f2f182620843f887b118de026a014c02d005600a401d8041025206fc626403fa4e6313201dc02d0056100422c8077002e181c01480932aaa4b2c06586c50082126c6f78f5f025219142ca948d20e60fdc6e787370a8a154434a80a9052a0e1c01f803b18a50106016802b080200a40498459002e53e408280171892313c2828c40805300a4016802b006202a402080ce805300b401580532366124401f840108b200c400b80a908f6033c2b28b6f003a304c26f815b0a1200a44228237189500c600b802d0056103c01881390c7e011c93292a508b20174b0588ad10b616f4871405d881e04e44e6804724ca0584066885b254a2d5424f81cf0a8a15247ff81451c7a021c4504031805a0324015802d254a168c06680170062268c02e805f189a2dbc6248c4f005a00ac22c8c45089a018461491070f6e1ebc7308d931ece02b46298279110a03a202fc02b005a4a9442d86c50062181c2ec8595081e165c00b805d019a268c13880470152242422c806508f607d4261960a806300ac01692a50b8249cc42d840f08b2005c23d8c4916de017c018806d115e582a036c64721c500c6110803080bf00b40668c3e80634a942e0885b09222d54160801d00be191c60984df006100ae621802d0056024c22c809700da18fc03284db019600fc03f8b03187e0e4c614406d8056025c016845900da00fc24b8c4f160630fc02b8f4b10320af46de8c2929f23104388844b18960664609815d1b65025e064802c80ff18fc134900129a2442c0ab85a30e060542036c02d019600ae0158c428063558c0fe85652356304a015c02b002e2dbc624849704063cc2015cc4301522dbcaad8b6f01d606b40158017015255040188c29092e3cc440e8ea50c7e3ed4a588b07129e09840368703221500c60ea8c32805700b422c8017015206b4015803f006218fc532825d1f4a1c0c2d180971826137c03f81bd129e1aa40518151161231ec02b88c881472dd49e58ade80ff137c03f815b01462c2464180350aea3e22051d3cb00d9025e04b81a70bc101b601e8497162e15d42b5958100da2c3a03fcb7515be2e1424b83a10aea15ac4258b7d09be01b626b8c12807f005c624403185d22e02015c1a51885005e0028c51002e00ac0c2802c8057005c04980310056004c0b581d8805700ac0188017012602a47838f33094605c40cd8c13005a116492c80cb297e11e42ef8101273243ac29681b50e5a072a015c031002e10cc01880170152066c609802b019252fc036402b812600ac063807f084100c6016803f00f6005c05481710336304c018810b044500c60188c4c807f00c401f8017015205c40cd80c918262c3c58888cd02162c2a01fc017015200ac06380c1155e25040308f2f10521f140cd817c8063005c0548607007e01ec018819b0176028c0f581e08177304c05d8c430426015c01c90852292239465340bb80ae315462e8c611c5e05f2018c031007e005c054801301aa03940638dc51026364c0cd819c807f005c01f802c814707ac0fc403f81922c0a018c0cb002d00be0028c50802f001462880a9007e005c067401fa4de311200bc03116de00fc05480170146015c01a801f005a15ec543840d0802322c3988af719621e9c03e80511e66128c0959501298604b40b1802f127a0bdc195401f8062005c01f8b6f0146035c01a801f297e089a00fc0c1018e007c4a093d5119a04b46098051094638ca051c02b24b22c4200bc03116de00fc05486070146118c27280bb01ba18fc00984b103a62a1c18095790af6005c2008f330946203c0d9893d192230f4108815281bb028c01880a9005a2a1c200812a8177028c018860716de00fc054802b0af62a1c2008b0b0e622c5c36780bb09620c04ac79579127a26b406e40bb825600aa051c03116de00fc05180d7044e52fc609803500260394063848108a211f40008a5f1ed6128c108812d269a02ea06bc78f0061028e0548b0f0f1e06543c7847d182600ac4668b0b080227ea018c03f0152033c0188b6f01521312018c03f0152033c6218031015200fc5b7860701ae2a1c20c84630af61394075863f031e1d4c2588017014603c4abc8b03006a015c7da931b0f5201f4096817b1c3e223c1218c2902ae36b480191da82f704b424884d106c903ae0d18b6e81bb0ad448940a380622dbc01f80a90146033c26b80a901d606a406a40a38062135c5b780a90c0e06a406b406d9616233458740318062181c5b7803f01521314067403196de035c051806d182600c465288cd191500c601f8b6f0152035c051806d08324b3c22c80310c7e04e406781d7128e1722036c4590152034431f806c814702a401f8b6f01ae03740518b1118fa3294075847d18be088417940a3815200fc5b780d701ba00c40678c132b1e2c0c0518c7b19fa3ed40ac8c35038a4022051c47d033a1ef440a8c4305e623b41219294806300c4051817b18f6329cad28c5c82f700d4228847d033a) (ReplayFast.packedGroup 6 0x80411e95af001e055c0bb80f300ea07b40448101047e0bfc352802327b60154061818d1709003e062804d254a530445b85612b5e08f47e884010be6116c07d86a500ca4e4c0f989cb0092050405a8687001d050602694330171028e06280a2821b031413840f5809a01743c89460808b013404a845b0af6139402240bb8c8a02ea075c2d92061037604a87610dee1c4a061d5d901861dd43b88a9a81872a743bb8ad88183174c2e2823c8147037424a408b96e2084c5bf4041809a13c4032818b08ca42dc2b180410afe0e44991408181d6316a00ac02d002a022c04a804d09e20204a3a8479087a46ba040c04d00e648fc040408b809a005414984f103161194045812302aa4794069408b812a013400a84f10316119421e8562802b01340c5846501720084a02802d017e01bc00a81411d2e022c06180a309ae0314060814501a603d471482730e7a09948c584791c4204347e68add06c629a20a2d1e50099039662780c986a22dba062c0c90099025e29784f9012e50bc01e4097812e0312066c735079503160268095007201742bd846509ca418c87885e10cc6387c98d87a91042031402680950af613942328045096647ea062cc4503c6314201ec57b09ca000c03c8c51187e2dbc627803d0199000e0268c491896025c00180bf16dd000e04a804d09624d6c0014097812a0134258809729ae039204bc0950962313c04a80c50442025c38183810c6a00f473840c5809a031461f41438186013209fc07b053e09c41dd823d2912544c5044095812a013209ec449095a207c417841b07d104ce12791c68263354c609412f9ebe52f2095c57511f9045e1fd85f7022d003612a8035220e363400687b282532b744c682168243149c996852c822b0a8451540cd8c6e0332089c8a30501042e2488190820b37b4602879a807f2b4c01f8ece8047090c01189a28203004418e40f5831646bc71485c681e3160439480a880cb025422d806481db18fc1634081812a020434086ac81d731544498b7081bb08441098c2a80b308441098cd080173dc41734005806a51f43d98e3f0f5e36440ad82131d1639ec3748131025e002c02c814306fa28dc00240d78e9e220c444868d087619140918114800b044c00240d59c46120c37d40cf88ae086c069838f24150336127940f1ce1032e090879a8193031401640c79bda05fc39f40c1870a0d3406940bb8c021a32030c0610eea1dbc526404188b6025421b81330082158a057c09128d636b2053c5bd0b8a374c05385ff1d2e0b6c4468196803f146431f813d012a021c0098dad003e199a00cc01907ca025431f86671b5a062428c84f5027a021c87180e127b602ba00cc63f0cce36b40c4813d010e006402980af84da02b66d681e706aa4b6c0a680b5028902a63f1824322c643c43d98437102e1c6c33340a388b613c40c58854812f13942bd90f08127116c04a82088123452c28c408f8cce186456e408780f200b2000c079200a000203fc38d063a0e3c05c4079817e0132030ca210ece287a02fc4b9097e1a7416c86e0808f19bc0238a6280bb025429b405782f23972002c005030501360028bbc8093008400a8106808b011403240478e520eda022cd3f00821562021c6a109de010470c8558808313bc37b8064807f1d2ca81403b999a41f2006c00d1c8100de10580371c7e1f5410240318c7e2232017c31106660532015c4cd15c900a6acc805108021154a5e8fc707c2127c11e906511e21abc028840108aa52f40d891f3038d007e39a85171f2a09b2009c01308b218fc2e2960b101e085a00bc4cb14710016017802b000a005c01695991899005e002802b002e00b402180570c7e1164054801f005236d43d38fe1188900a60158005002e201c6144017802e00c445940178052010c002863f005600b422c8017007649e4807403ba02218fc5b68c33006a3f843d788bf1d0e22341218dac8053311401880a9005a001401580cf0086015c31f8459002e00a401b8db50f521ec4624803b296222fc620888d288a52f201dc017005600b40028043080200c405480290422015c6da8c490f4e00dc303803b03a655e45c286cf129a1bca01dc459080211ec2b2863f01ea17dc5be84dd015e085423e8e1704f222347ea81451b6e0f72014c02d000a00ac2008fc71851007e31f845901260134200955508f658144468048800b313c016802b006200a4002803b1606015c0268017007e3124622801f185231348dd82492b0a1ea43d385a31c76207c7b3926718a623dc625403f805a00ac01f803b989e010c02b8029000a00b422c8c450076032c61f8c290b5636d412487a90f4e38ec32b86351fc100ee00b802d005600a40028043188a024c22c8c49003e084c01d94f918824e94082834518a6011c55b8c4b08f2159c564403b800a00a401687090e22314c62080472232089a00fc02d000a032c61f400984423e9a003cc5b24de321a002c00700122a040148031000a023c581805716de00d474387af0f66364c40f8e3f188a0efc2268d9720f6499c77391bd223e394c1bf81e905e212bc3ff87c710ca1f3c2f481810b2616443ce813f0ff1001e0048a81005200c40038b8118722c4c7d68c8c800f00240218b6f000e30a2004c02b005a49cc6268009006200a45818c4f16de007c61f4009805a00ac93980290062))) (q (q (ReplayFast.packedGroup 6 0x318c8f38c5724ce3174013c5f301d1008e06280050b8a31849398c2b220e1edc730825524e9005e0628c3e801f01342009191006a00142d1809d0f6e371c73082790cae3a5c31a867f00c900160268fdb017e00149528b031e66014476d83e10922100423c800f018a01340518017006a006462f8c8b193a32bc110805b1d0e1ebc3d987b5103e38fc6de9267261201f465284ab099642dc8698c128033031401a8201042600ac6318c57260a016c41088290f621eb404d809d00fa055c0af8243025a1f7200bc0c50115003e02680c500a20f8423c84011db63f6c05f8005254a2c0c00b8241116e3884021801916ee2e0c2f2800f158a13245614019818a01349528b031fb63b6c00b805107c2100400288b72c06010cad7823d09223ccc01a802b0032008c0ab943b03a203840388026803303149528b03000a3ccc02883e10802010c7ed8edb002e090445b802b1c4208f423c80410032304c9c980570dd1010e02692a51fb601441f08401017e00fc5814017809a01441f084011db63ccc7ed80bf000a4a94581845b002e48940214017809a01441f084011db63ccc7ed80bf000a4a94581845b002e010e04a804d007e18249ec86031e220b5c16d807103ee40bc3be80db00d205e4609802f00862ddc5b681111705010e1108a51005500fe0628c5f19162dfc77382211f45005e02883e108f2100476d8fdb1bce0b647108017133500be062817518c5005e00b8a3c805703146508c87240e316a011c01f044202843d98e3f1dce32240c88c86803f031462d819118b90066026809508b6010c871400f83ba4c12002c079003200ac017803f000a03141388a0a800b0254026803f005e008c007801f227e100403c94c1000a4a94581805322d601a402c86090e7207dc300864511b5016603a8b7e807f031400c8023001e007c89f840129820014952823d116e56bc2b0916b007e1b6403680c5009a08f436c913f08b60194347868b090a0a4410c80ca807f0134062913f08b6384c059869f0c8a1e6c0328517007e3c2c082402f818a01e400c80e48057031400c807901ca008c007913f080253049528b030056016c64580c5012a016c02a82010c1201647888053029e45aa015c04d018a080400c8023001e007c89f840100f2530400292a508b600bc015805322d63ccc034808901220cdc02f8b7e812302541d6818706be4b62044c0c5012a0804015916b00a61e6c3cc83ad0ea2127c02680950d8201a419c86a4805f00bc3cd833704022c0c079805322d601a403a805f8c123c44adf805e80eb3a1c3d7881f194a499c645405f812a01340fb8f8f0e7100be04a8f33075a00bc0288edb093e031c0b280fb038100be58180350402028c029916b030e01a404e87b31c7e01f409681ae800f031464f80071939006600f807900ea0254026845b003e02441d687030c7e221c28c8dad04861cac31d8023001e44fc2008079298200149528b0322d6124401f83431156006402a80b10f4a05341008157031a2df4026851909b618fc22d80890ace2dea011c04d001e007c89f840100f2530491e802301221c8c3bf89a9024a01d47889468804701340628005001e007c89f84012982017c91e8079254a116c79980511db6129c6f492251bce0b5c16a830301f6019401f80e11f5e13d408381f1029205940a582772bee083c6718cfd11162e8c0d08a050a6627ba00fc00f2982530c026800508b6008c05780bb003e0254026863f0a3236b41d68edb11564fd47678f77005e02b205dc04d012a116c01183ad1e66576c76d40af809a025422d83ad001e01cc20083dd022e04e48b94023809a003c01184010d55008e04a804d018a02bc8798079001e5304002845b0186035c05d82170046268c1388a788047031406b80bb0772008c029916b2b7e067c87140bb870e0e2c05d892481e7028c58140d7818a0b5c16d83b8816707cc10c40af801e53049528b03016643cc0628079001e530495280af08023b3411e827113462802057c0af160502ce0628cf5042632c2057c0c519ea32c45c28cdb192102265bd8b7d16ee143c09e884480eb013406280ae804f031411e8ddd13962afa011c69f0c8e540a002c005001f014409a40059db602547e8840129820f640048e1d00090026026809508b61d3c06b80b3016a157c2ae843702462542002c04d017e0254062804d254a53047e883d9094e127c93d85f308b6003c00483b71c62361c0958089000a008c5c28027018a03cc962802a8047090c03a4005818a00241db812b2982005429792a51606008c67a8c1319460014658412b9b5a18fc1af86668047031495280091c62361c1db800f0046009e90f8357004e09c2011c0c5009a025422d92a529823f441ec84a7011200241db800f093e49ec24885f3160601d401180f3258a5222079ca07141e1dc45064075818a0d2c4d14009812a0134a6084a724f6116c00482431b5a022403a80c3018a24d467a4075970a013404a845b2982129c00482431b5a022493d80c28013031400792a529823f44200927b09222c0c0048b8516fe2dec5b886cf0aea084c51f4009818a2c0c03a8cf5196200246484075802a008c03a8c13006a04aa03acc9d04261b3c5244023818a00d462d80150256304a007c04d012a0314952801529823f441ec84a7093e49ec2f98b0308b6) (ReplayFast.packedGroup 6 0xfe0168009018200fc2c08729066e1e4c06e879f00b900fe23c8037000a01e401f80c3170a02a4689403f807e01e408880c100e21cbc38e803f00f20444060840701c6001400480bf1d52197c331862d040201bc66c839719aa01a45b7804500aa021473d81570f52063498d805880df00dc00280d5019201ba088c6a30c8216dc08391fa80e300dc38e875b01aa01e42038009007e02fc32f86630c5a032403c80e3000a01be088804500e2482c241813700d500fe30d8115005a0024071840700de0304302864305be0b5c16d950f007e01e423c90ed0eb6035406481170cc61e44035411788f210dc3c88524822b186c351869f0c8217bc2f691fb00ba199c7cc8759048600b402e8009000a038c059803700f20aec088c0951a61042e4d8801506ed02565c28c83196e02546484107a72600ba082c2d92b9e12fa04cc099189603dc071410185ce1edc7308221270a1c0c31b8e1f09221ebc1de9307026103fe028840718890256227809481df046c07740fb9d92019207bc09716dd00f600b82e70f6638fc943803d1919025e00b82211c3e025c9a840f3a4460d540b64093810e024a008c01100fd03c608f80ef8612543a074ccb700ea3242072c62101c9039e53e8115152103960f98307004d035623c82ba80f728342678a0280830b5c16a8040804f01ec013402380f6008a00ec07b0039007e00f8b02815710b40e5405f80be23fa052c36b0149029e3b18128811b4a7459d40858af60352009c01301cd02060b3802c80e300240c9405b832e01da01dc085007501663e8802a80a73a2c00b405180123582021c00908f500f675d80168053084c00b400d800e00341ff40198b361bea007c4371f963f9a001c02d00f2003c00c8003005a01e401583cd00a202040ab807128750066001802b005201449928052800700b403c802b00720024014800f00b6000c0298449007a304c0e48059095a499c3d08f871042006424887b125fa02aa01ec05b0006014c22484e127de00ac0168079001e02341de87b1102a1ff488b916311da056412185a30c9e029c98b8058800700b403c800f09f200ac297857b09ca4c6c001803d1042010c07291a109560112072c02d01e200ae0158005005901d6203807481c7050c581406d80f601b2062c27900d1025601c8e871c3e1ebc3d9881f1c7e0faa040c0c50101024e06280e4807b031401e404d81260132008c0950021036e04a81008077031401d4047818a011a032c065009901fe03f804c80bb01740264013812a004a055c0c50155036604a820881af025420840cb818a2482064c0c506c5031e0628250818303fc02640b7816e013205fc09510e502ee0628e30817302542f040b5812a177a059c0950b9102c604a8546815f025408c40ad8a320132053c0c519c5028e0628cf4813f51d40264091812a12c2045d165009902268c8804c81070314835407d900a013203bce97009901d68f3804c80e702540774071a11e0132037c0951f5501b606280d880d302e4026406780e20132031c06f0099017e233804c80b303146304057818a317a029c0c518b901460628c5a808703146314041818a0a5a01fc0c5076500de06283b6806702540314031818a09ca017c0c504d900ae0628ce4805303146734027818a08fa011c0c50471007e033804c803b031411e4019818a30aa00ac0b50099003e0628b70801b1184026400988b60132003c0730099001602680bf02862c0c5b7804d000e00142d182210012003c006840128ea178c00a8cad04263a1c43487b6802b0314003800f000a174ca44807b01820034110804d012a00142e98401232251d4039845b1402198423d80650a8a029c72d80770b320144019400d801e001c04c80050b4600342e99489007e08847438fa7002a1eca007c0050b8a00366278009800e00142d1813318a20134004840d001a001c78487af103e479c0078c3124ce009c61a400f809a002420691e7000e3c243d98e3f04163b9c6224009801a001c78487b31c7e088400285a329120024773800f002b00dc618400f809a192c002840128ea17dc097400d812a49cc0048007044200d404c800d001e52fc0fd801d297a327460e810b19490036026809524e6002400285c10baa014c0038f090f6638fc3d7881f0f6e3984110803501320034645805b24ce01f4652812d002a17cc87186a509da0dc40718635043e15ec2a1400d84423e9c6224009800a168c0038133044232bc7d3800f191d001e02680c5013200142d1845b0046317c0038c63001231840068053003201cc20091f3297e1df40f280c9013d0066062809518c600d462b805b1c5a3684375808300310026062807b000a174c0518029005d001e0268095018a00d4002845b000e318428c863f0b7a173cae0803109b63aa462e8c1303ca316ca3e81910ace1ebc2488051027a46cc62b4007809a03140118035000a168c0038c5d0012003402985c101ee0f7c62d849109ba159c0d5801f19c61f6c0f2400d818a30ac051800c8013013404a80c5006a001422d840107ae315c93388210f62441c055809b1856020c97e81e4800f031404a864b0046317c002802b080211e41ed80091b9e33d436788952a0215d4003402b818a008c62f8005291a373ca598cf4804703140268005081a49cc2e28c2b18c2441c3d7881f0046)) (q (ReplayFast.packedGroup 6 0x22440018c6713c201d463840138002024c4e2400780f22dba001c101013100060018007063e00045b74003802a000c3b1802d0012001c39a802f150e004c00e80d915ba007c011801b000e1cd40098763005a2a1c004801d01b22b747e680250042543ca3d91748043022401680430012001c39a82d50dae0104013806900421d0406d836d0a3e14542478fe700c9009e16a802d150e00240038735032e051c0688661004d008e00d8089000e1cd40098763005a2a1c004801d01b22b7401282d905be1b8c36f80cd0046023200dc02d150e004c00e8009003612fc82c8063010601a200dc02d004a001c39a80130ec62a1c004801d01b22b740788fcd013e00fc00d808e807f541ca4b86e2803b1d8c01680070e6a0304abc801c802700b45438763000e02ec01f8045015a030400984e709760222022c02d008600fc6678763150e0024003873501b20a8a01fc02d0ec62a1c00387350cce19bc879843719aa57e40dc82a2805f001c07a80070e6a00b423c80a92076005401280030ec60014004802f01b200fc0668045017627a40198047009a29e41238cbc809b001c1ab95f90091011e00387350c460c0ca3d930a808b2b7408e862900c2082c617403f8ec600b40048479005e0364003903b000a1cd403e803315ba373c93d930a806702ec0b7953b00d100be3b1802d000a001c39a863f015a442c87980c12af205a415b805f018617dcafc8ea90d8a0482012c0e30059000e01580150ec600b4003873501523fb42bd863f19aa11e43b1802d000e1cd415180e31f9a000c04480f10037001c3c89174802b00b400280070e6a314c62185810151003e0579602800f00b403c802d000e003c00a805d0f22308200ac00518f602645be4007801e00b40128055005a00940718017002a160406080071f9a00140078437003609e402080830dbe51ec8bc950f0b86055c337824300f20e845b780cb230a028410087e6803700b401280e3002a16040038fcd001e01e423c801b0112027c03b904301e2186407291850195006e00a802d0b0200dc0128007002e11e400d862501cd006e007866f048600b40028015004a038c21b8581018214bc0039115003600dc03c847907422dbc013917902ae02843d98e3f005e080455c8ee70e8a323a017c0e7002d009e16b830701da18ba012c01b005a00542c080370a5e003c23c8017003a55e400fc6e3146a0104073401d8012029c56e8397072a01343aa80770c7e02b405590f2803700b400a858118a50056007802d000a01e45b780a91885003e016801f0e5e1ca40048005008600dc00a800f000e035403e80b100d20a6c0488358801f005400f80e30e52010c03c80090e5e367c925861f05b2573c3118111000602fc3318b6f0036148c00784bf003a0e741258046803b001404b8c6480370024394924b003e01e4021861f022202fc3978ea900b1005600f804300f21cbc394801b086e0054332801d2a0e187c0838ea8803b0054332872900361394698851b0a2e13ac21b80a3003e038c01b804300f2001439780070d623aa408385f907e217dc012802f003a009c16a83050da100be08589e1005226aa00ac01b0a3613ac27384e5086e1ca4682801f006e010c00280090e3a19a40178007002a01f4034807f01d627048ed92e2805f188ca83401b8e5200dc00f80090e5e019405c8663005e148c019801b1b3e492c082800e806700bc0ab801f00f21ca406480650cc602b4682804301c600dc002872f008a033c5b78fe709661ac40038e391f9a0e7c4d084d1111e320a017c0650cc6002405c806f003f00bc00f8513015a14843978729005a002403280b9006e1904331801b1b3e492c16b82d5060e034c028807708f24a6a017c01f0a2602b42908729005a002403280b9006e198c02091790035007e2bd802c802b006c32f80150a26007a00ac72f0e5202c400d865f0576021c394872f0162005439480c8802b1ca4698802d00ca0054273851713e608cc035401f80ca00b200dc729000e36b443180d9007e021c00d85210a460aec01780c9003e010403381db01f201aa00fc729007e021c4318dad01b2006c29082bb0192148c8b5802f000e007c334872f00d201b402186b1001e049c01994a700b500ce16a950f00d5006e003803f003e1ca44318dad0e3a00cc00d8057203a01a200dc0410106006a019c0d90065006ea8780671e263f2400d810920060d2a033c1ef004d007e033801f1566216417c802680af001c6d6866910c6021c397806900a200b40719041044a296c013860913c20ddc02b40518a9e03aa01fc72910c636b406c8007007e014415d802f01460684a44806f0a4601ec0168079019101be877866900b31e442934051800e1ca46d68863007e162c290807908f22ab46638cff018e07244f089c2807f036400e8033805e038c2c5402f8576038c05e4007807e00b40048043150e030402c84370c82001c28e80b90cc61484319843f23f6022425a8e5b2c0623cc53a81cd0211001e016803f008601e40288a87006e0164060804d01c6001456e8d3100de001c0448e5b00e2198401780330c6501c601f802d000a038c03c805101822a1c021804d006e016456e8d3100de02243208643001246d4337808b0582402c0e4810327060292037c03715ba032404a4059801202cc02ad5d300c9) (q (ReplayFast.packedGroup 4 0x4a24a534007800e00b2006c02d00f22dbc000802d00f2004c018810d01260014012801d005600347848c7e801b00b403c80010026043401882c9004a00d43d98e3f003e003c55f8049012600740028015001a080401487490b7631f2006c7b31c7e007c000802d00f2004c018810d0592009401a800f009200240088abf01be1edc3f58093003a00ac02783a91dce008428e851700ca006400d802d000a131c0068c74804300b4004804b06da0e64a9d80c50549005601680090022000403c8013006204341d482c90029003e01680790002004c086804f0042008c0dd800e804700b403c800100260434027803107520b2400481df204e067c0088015810204ec06b836d0b0200540194021825a00b403c80010026043401281c31d8a01ca00fc001012600b403c8013021a00c400e8025009e0ea41648005001202d49a693f7021e04b400780530e923bcc687401d809e0b2470f916309221ecc9a693f7021e205c00788ed0b461d2200ac4a50a2203ea009c0150025006e012802d00f2001407b8c42802b00b40028c43004a00b403c8b6f0002024c8b187b3102e1ebc40f80050742005c7e080991bea30e4933813f000630c403a8c3a80270004049802d00f2001401280132a6a005c1d08b6f1826122c04e815901ee1ebc67e881f24ce) (ReplayFast.packedGroup 3 0x5a001c00280e3002e00040058c48800300b40028001189e001c0048017005a4a1c001802d18a201d46264009804a00e400b800902ae00b4000808702e62dbc212809b013200f43d7881f001a000c0078c8b18ce03fc01b80e900620e74531400f903e499c012400d804a00049338c8c801300240168005800a310a004c0010126001c8b187b3102e38fc006802d000a002401280b701c23a44007847900264bf4089922301e6004401d80fd0e6604b407780532672331c52988ec802700040499288802341048909222801f00340008093000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32298 : (runProg 6 (evenMask 217) (s32298,get4 s32298 0) p32298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h56 h72 h74 h80 h85 h102 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have good : Claims4 f s32298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R Z5317 u36 36),Z989,Z989⟩,⟨Z1845,Z7159,Z1845,Z1845⟩,(R Z2644 u123 123)⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3835,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1168,(R (R Z5577 u56 56) u120 120),Z1168,Z1168⟩,⟨(R u57 Z2076 57),(R (R Z7451 u16 16) u80 80),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2845⟩,⟨⟨(R u74 Z501 74),Z4316,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1426 91),(R (R Z6779 u16 16) u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R (R Z7585 u21 21) u85 85),Z2342,Z2342⟩,Z3155⟩,⟨⟨(R Z747 u16 16),Z4684,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1571 27),(R (R Z6943 u16 16) u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2475,Z3293⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,Z5372,Z1018,Z1018⟩,⟨(R u37 Z1879 37),(R (R Z7305 u16 16) u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2682⟩,⟨⟨(R Z272 u38 38),Z3890,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1206,(R Z5754 u36 36),Z1206,Z1206⟩,⟨Z2160,(R (R Z7477 u16 16) u80 80),Z2160,Z2160⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z550 91),Z4424,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,(R (R Z6807 u21 21) u85 85),Z1501,Z1501⟩,⟨Z2371,(R (R Z7604 u21 21) u85 85),Z2371,Z2371⟩,Z3194⟩,⟨⟨(R u65 Z872 65),(R (R Z4962 u56 56) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1628,(R (R Z6970 u21 21) u85 85),Z1628,Z1628⟩,Z2537,Z3322⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,Z5401,Z1041,Z1041⟩,⟨(R u37 Z1959 37),(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u72 Z385 72),Z4130,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5820,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2222 u123 123),(R (R Z7493 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2978 121)⟩,⟨⟨Z640,(R (R Z4540 u56 56) u120 120),Z640,Z640⟩,⟨Z1517,Z6843,Z1517,Z1517⟩,⟨Z2406,Z7643,Z2406,Z2406⟩,Z3210⟩,⟨⟨Z914,Z5091,Z914,Z914⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7071 u16 16) u80 80),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2577,Z3386⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3786,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1136,Z5457,Z1136,Z1136⟩,⟨(R u101 Z1997 101),(R (R Z7431 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2786⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4228,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6717,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2291 37),Z7552,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4628,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1542,Z6891,Z1542,Z1542⟩,⟨Z2433,Z7774,Z2433,Z2433⟩,(R Z3263 u123 123)⟩,⟨⟨Z934,(R Z5155 u36 36),Z934,Z934⟩,⟨(R Z1761 u102 102),Z7094,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2593,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1000,Z5321,Z1000,Z1000⟩,⟨Z1851,Z7164,Z1851,Z1851⟩,Z2649⟩,⟨⟨(R u72 Z186 72),Z3854,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1181,Z5606,Z1181,Z1181⟩,⟨(R u121 Z2102 121),(R (R Z7456 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2852⟩,⟨⟨(R u74 Z507 74),(R Z4330 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1430 91),(R (R Z6783 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),(R (R Z7589 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3172⟩,⟨⟨Z764,(R (R Z4710 u56 56) u120 120),Z764,Z764⟩,⟨(R u91 Z1585 91),Z6947,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2485 u80 80),Z3300⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z5377 u36 36),Z1027,Z1027⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2693⟩,⟨⟨Z300,Z4060,Z300,Z300⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5772 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2164 u108 108),(R (R Z7481 u16 16) u80 80),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z558 91),Z4460,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1505,(R (R Z6812 u21 21) u85 85),Z1505,Z1505⟩,⟨(R Z2379 u102 102),(R (R Z7611 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3198⟩,⟨⟨Z887,Z5026,Z887,Z887⟩,⟨Z1636,Z6988,Z1636,Z1636⟩,Z2553,Z3352⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3745,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1108,(R (R Z5412 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u72 Z392 72),(R Z4152 u36 36),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u74 Z1350 74),(R (R Z5848 u56 56) u120 120),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2229 44),(R (R Z7498 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z648,(R (R (R Z4575 u36 36) u56 56) u120 120),Z648,Z648⟩,⟨Z1527,Z6857,Z1527,Z1527⟩,⟨Z2414,Z7663,Z2414,Z2414⟩,(R Z3234 u59 59)⟩,⟨⟨Z921,(R (R Z5111 u56 56) u120 120),Z921,Z921⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7076 u16 16) u80 80),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2581,Z3441⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R (R (R Z5469 u36 36) u56 56) u120 120),Z1140,Z1140⟩,⟨Z2011,(R (R Z7438 u16 16) u80 80),Z2011,Z2011⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨(R u65 Z450 65),Z4256,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1398 27),Z6732,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R (R Z7570 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨Z1546,(R (R Z6917 u16 16) u80 80),Z1546,Z1546⟩,⟨Z2437,Z7803,Z2437,Z2437⟩,Z3268⟩,⟨⟨(R u27 Z945 27),Z5177,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1786 u36 36),(R (R Z7099 u21 21) u85 85),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2616 u59 59),Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1005,(R (R Z5348 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1860,(R (R Z7293 u16 16) u80 80),Z1860,Z1860⟩,(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3866,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1193,(R (R (R Z5713 u36 36) u56 56) u120 120),Z1193,Z1193⟩,⟨Z2117,(R (R Z7460 u16 16) u80 80),Z2117,Z2117⟩,(R Z2856 u120 120)⟩,⟨⟨(R u74 Z511 74),(R (R Z4356 u56 56) u120 120),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1476,(R (R Z6789 u16 16) u80 80),Z1476,Z1476⟩,⟨Z2356,(R (R Z7595 u21 21) u85 85),Z2356,Z2356⟩,Z3178⟩,⟨⟨Z770,(R (R Z4720 u56 56) u120 120),Z770,Z770⟩,⟨(R u91 Z1592 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2499 57),Z3309⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1031,Z5382,Z1031,Z1031⟩,⟨(R u101 Z1897 101),(R (R Z7402 u16 16) u80 80),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R Z2698 u120 120)⟩,⟨⟨(R u72 Z331 72),Z4088,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1235 72),(R (R (R Z5779 u36 36) u56 56) u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2181,(R (R Z7485 u16 16) u80 80),Z2181,Z2181⟩,(R u57 Z2953 57)⟩,⟨⟨(R u44 Z585 44),(R (R Z4500 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1509,Z6823,Z1509,Z1509⟩,⟨Z2388,(R (R Z7626 u21 21) u85 85),Z2388,Z2388⟩,Z3202⟩,⟨⟨Z901,Z5065,Z901,Z901⟩,⟨Z1650,Z7010,Z1650,Z1650⟩,Z2559,Z3373⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3752,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1112,Z5432,Z1112,Z1112⟩,⟨(R u37 Z1973 37),(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2762⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4164,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u27 Z1364 27),Z5852,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2236 44),Z7503,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u44 Z3072 44)⟩,⟨⟨Z668,Z4592,Z668,Z668⟩,⟨Z1531,Z6873,Z1531,Z1531⟩,⟨Z2420,Z7680,Z2420,Z2420⟩,Z3246⟩,⟨⟨Z925,Z5127,Z925,Z925⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7080 u16 16) u80 80),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2585,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u85 85),Z5487,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7442 u16 16) u80 80),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2806⟩,⟨⟨(R u74 Z491 74),(R Z4274 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1402 27),Z6738,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2317 101),(R (R Z7575 u21 21) u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z715 74),(R (R Z4658 u56 56) u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1552,(R (R Z6934 u16 16) u80 80),Z1552,Z1552⟩,⟨Z2443,Z7810,Z2443,Z2443⟩,Z3276⟩,⟨⟨(R u91 Z970 91),(R Z5212 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,Z7112,Z1799,Z1799⟩,Z2626,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1012,(R Z5363 u36 36),Z1012,Z1012⟩,⟨(R Z1868 u108 108),(R (R Z7299 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2675⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R Z1197 u85 85),Z5737,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 Z2131 44),(R (R Z7467 u16 16) u80 80),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z541 91),Z4368,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6793 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2362,(R (R Z7600 u21 21) u85 85),Z2362,Z2362⟩,Z3187⟩,⟨⟨(R Z774 u80 80),(R Z4911 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R (R Z6966 u21 21) u85 85),Z1606,Z1606⟩,(R u121 Z2523 121),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1036,(R (R Z5393 u56 56) u120 120),Z1036,Z1036⟩,⟨(R u101 Z1902 101),(R (R Z7408 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u37 Z2708 37)⟩,⟨⟨Z352,Z4100,Z352,Z352⟩,⟨(R Z1249 u120 120),(R (R (R Z5785 u36 36) u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7489 u21 21) u85 85),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z2974 121)⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨Z1513,Z6835,Z1513,Z1513⟩,⟨Z2398,(R (R Z7632 u21 21) u85 85),Z2398,Z2398⟩,Z3206⟩,⟨⟨Z909,(R Z5078 u36 36),Z909,Z909⟩,⟨(R Z1657 u80 80),Z7054,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2570,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1132,Z5443,Z1132,Z1132⟩,⟨(R u101 Z1987 101),(R (R Z7426 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4180,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u91 Z1381 91),(R (R Z5869 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7509,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3096⟩,⟨⟨Z679,(R (R Z4608 u56 56) u120 120),Z679,Z679⟩,⟨Z1538,Z6885,Z1538,Z1538⟩,⟨Z2429,Z7755,Z2429,Z2429⟩,(R Z3258 u123 123)⟩,⟨⟨Z930,(R Z5148 u36 36),Z930,Z930⟩,⟨Z1753,Z7084,Z1753,Z1753⟩,Z2589,Z3508⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨Z1148,(R (R Z5503 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u72 Z2055 72),(R (R Z7447 u16 16) u80 80),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R Z2827 u56 56)⟩,⟨⟨(R u74 Z497 74),(R (R Z4299 u56 56) u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1422 91),(R (R Z6766 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,(R (R Z7580 u21 21) u85 85),Z2329,Z2329⟩,(R u121 Z3143 121)⟩,⟨⟨Z724,Z4664,Z724,Z724⟩,⟨(R u27 Z1560 27),(R (R Z6938 u16 16) u80 80),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2452 44),Z7836,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u91 Z979 91),(R Z5225 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1813,Z7131,Z1813,Z1813⟩,Z2636,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z990,Z5318,Z990,Z990⟩,⟨Z1847,Z7160,Z1847,Z1847⟩,(R Z2645 u123 123)⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3837,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1169 u21 21),(R (R Z5582 u56 56) u120 120),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2093 121),(R (R Z7452 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2847⟩,⟨⟨(R u74 Z502 74),Z4320,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R (R Z7586 u21 21) u85 85),Z2345,Z2345⟩,Z3158⟩,⟨⟨(R Z749 u16 16),Z4688,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1572 27),(R (R Z6944 u16 16) u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2482 u108 108),Z3294⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1019,(R Z5373 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1880 37),Z7314,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2687⟩,⟨⟨(R u72 Z285 72),Z3891,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1212,(R Z5759 u36 36),Z1212,Z1212⟩,⟨(R u74 Z2161 74),(R (R Z7478 u16 16) u80 80),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z554 91),Z4428,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,(R (R Z6808 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2374,(R (R Z7606 u21 21) u85 85),Z2374,Z2374⟩,Z3195⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4963,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1629 u16 16),Z6971,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2541,Z3326⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3741,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1095,Z5402,Z1095,Z1095⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u72 Z386 72),Z4142,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1344,(R (R Z5828 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u44 Z2224 44),(R (R Z7495 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z643,Z4544,Z643,Z643⟩,⟨Z1518,Z6844,Z1518,Z1518⟩,⟨Z2407,Z7647,Z2407,Z2407⟩,Z3211⟩,⟨⟨Z916,(R Z5092 u36 36),Z916,Z916⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7072 u16 16) u80 80),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2578,Z3388⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3789,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R Z5460 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u101 Z1998 101),(R (R Z7432 u16 16) u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2788⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4239 u56 56) u120 120),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1394,(R (R Z6718 u21 21) u85 85),Z1394,Z1394⟩,⟨Z2299,(R (R Z7567 u21 21) u85 85),Z2299,Z2299⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u74 Z702 74),Z4632,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1543,Z6895,Z1543,Z1543⟩,⟨Z2434,Z7784,Z2434,Z2434⟩,Z3264⟩,⟨⟨Z935,Z5165,Z935,Z935⟩,⟨Z1762,(R (R Z7095 u21 21) u85 85),Z1762,Z1762⟩,Z2594,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1001,(R (R Z5323 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1854,Z7165,Z1854,Z1854⟩,Z2651⟩,⟨⟨Z191,Z3859,Z191,Z191⟩,⟨Z1182,(R (R Z5634 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2106 121),(R (R Z7457 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2853 u120 120)⟩,⟨⟨(R u74 Z508 74),Z4344,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1446,(R (R Z6784 u16 16) u80 80),Z1446,Z1446⟩,⟨(R Z2353 u38 38),(R (R Z7591 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3173⟩,⟨⟨Z765,(R (R Z4712 u56 56) u120 120),Z765,Z765⟩,⟨(R u91 Z1586 91),Z6948,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2486 u80 80) u108 108),Z3302⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,(R (R (R Z5378 u36 36) u56 56) u120 120),Z1028,Z1028⟩,⟨(R u101 Z1894 101),(R (R Z7399 u16 16) u80 80),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2694 u120 120)⟩,⟨⟨(R Z322 u8 8),Z4064,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5774 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2170,(R (R Z7482 u16 16) u80 80),Z2170,Z2170⟩,(R u57 Z2950 57)⟩,⟨⟨Z560,Z4464,Z560,Z560⟩,⟨Z1506,(R (R Z6813 u21 21) u85 85),Z1506,Z1506⟩,⟨(R Z2380 u102 102),(R (R Z7618 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3199⟩,⟨⟨Z894,Z5029,Z894,Z894⟩,⟨Z1643,Z6990,Z1643,Z1643⟩,Z2554,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z5413 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7418 u16 16) u21 21) u80 80) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2753⟩,⟨⟨(R u72 Z395 72),Z4158,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u74 Z1352 74),(R (R Z5849 u56 56) u120 120),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2230 44),(R (R Z7499 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z2998⟩,⟨⟨Z654,(R (R (R Z4576 u36 36) u56 56) u120 120),Z654,Z654⟩,⟨Z1528,Z6869,Z1528,Z1528⟩,⟨Z2415,Z7673,Z2415,Z2415⟩,Z3239⟩,⟨⟨Z922,Z5115,Z922,Z922⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7077 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2582,Z3443⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5474,Z1141,Z1141⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7439 u16 16) u80 80),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨(R u74 Z486 74),Z4258,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1399 27),(R (R Z6733 u16 16) u80 80),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),(R (R Z7572 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z706,Z4648,Z706,Z706⟩,⟨Z1548,Z6928,Z1548,Z1548⟩,⟨Z2438,Z7805,Z2438,Z2438⟩,Z3270⟩,⟨⟨(R u27 Z954 27),(R (R Z5179 u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1787 u36 36),(R (R Z7101 u21 21) u85 85),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2618 u59 59),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R Z5353 u36 36),Z1008,Z1008⟩,⟨Z1863,(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),Z1863,Z1863⟩,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3868,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,(R (R Z5734 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u44 Z2119 44),(R (R Z7462 u16 16) u80 80),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u27 Z518 27),Z4358,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1477,(R (R Z6790 u16 16) u80 80),Z1477,Z1477⟩,⟨Z2358,(R (R Z7596 u21 21) u85 85),Z2358,Z2358⟩,Z3179⟩,⟨⟨(R Z771 u80 80),Z4724,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1596 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2503 57),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1033,Z5383,Z1033,Z1033⟩,⟨(R u101 Z1898 101),(R (R Z7405 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2699 u120 120)⟩,⟨⟨(R u72 Z332 72),Z4092,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u72 Z1239 72),(R Z5780 u36 36),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2207,(R (R Z7486 u16 16) u80 80),Z2207,Z2207⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z593 74),Z4504,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1510,Z6824,Z1510,Z1510⟩,⟨Z2389,(R (R Z7629 u21 21) u85 85),Z2389,Z2389⟩,Z3203⟩,⟨⟨Z904,Z5066,Z904,Z904⟩,⟨(R Z1653 u80 80),Z7027,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2560,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R Z5433 u36 36),Z1113,Z1113⟩,⟨(R u37 Z1974 37),(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2771⟩,⟨⟨(R u72 Z402 72),(R (R Z4174 u56 56) u120 120),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z5853 u56 56) u120 120),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u44 Z2239 44),Z7504,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3074 u59 59)⟩,⟨⟨Z669,Z4594,Z669,Z669⟩,⟨Z1533,Z6874,Z1533,Z1533⟩,⟨Z2421,Z7685,Z2421,Z2421⟩,Z3251⟩,⟨⟨Z926,(R (R Z5134 u56 56) u120 120),Z926,Z926⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7081 u16 16) u80 80),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2586,Z3489⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u85 85),(R (R Z5490 u56 56) u120 120),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z7443 u16 16) u80 80),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2819⟩,⟨⟨(R u74 Z492 74),Z4280,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1403 27),Z6742,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2320 101),(R (R Z7576 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z716 74),(R (R Z4659 u56 56) u120 120),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1554 27),(R (R Z6935 u16 16) u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2446 44),Z7811,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3277⟩,⟨⟨(R u91 Z971 91),Z5214,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1801,Z7114,Z1801,Z1801⟩,Z2627,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1014,Z5366,Z1014,Z1014⟩,⟨(R Z1869 u108 108),(R (R Z7301 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2676⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3880,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1198 u85 85),(R (R Z5747 u56 56) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2148,(R (R Z7474 u16 16) u80 80),Z2148,Z2148⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z544 91),(R Z4382 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z6795,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2365,(R (R Z7601 u21 21) u85 85),Z2365,Z2365⟩,Z3188⟩,⟨⟨(R Z775 u80 80),(R (R Z4948 u56 56) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1615,(R (R Z6967 u21 21) u85 85),Z1615,Z1615⟩,(R u121 Z2525 121),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1037,Z5394,Z1037,Z1037⟩,⟨(R u101 Z1903 101),(R (R Z7409 u16 16) u80 80),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u37 Z2712 37)⟩,⟨⟨(R u72 Z380 72),(R (R Z4108 u56 56) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1307,Z5789,Z1307,Z1307⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7490 u21 21) u85 85),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2975 121)⟩,⟨⟨Z621,Z4528,Z621,Z621⟩,⟨Z1514,Z6837,Z1514,Z1514⟩,⟨Z2401,Z7633,Z2401,Z2401⟩,Z3207⟩,⟨⟨Z910,(R (R Z5084 u56 56) u120 120),Z910,Z910⟩,⟨(R Z1658 u80 80),(R (R Z7068 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2571,Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3775,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,(R Z5444 u36 36),Z1133,Z1133⟩,⟨(R u101 Z1988 101),(R (R Z7428 u16 16) u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R Z2778 u38 38)⟩,⟨⟨Z406,Z4184,Z406,Z406⟩,⟨(R u91 Z1387 91),(R (R Z5870 u56 56) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z7512,Z2276,Z2276⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z680,Z4612,Z680,Z680⟩,⟨Z1539,(R (R Z6886 u16 16) u80 80),Z1539,Z1539⟩,⟨Z2430,Z7758,Z2430,Z2430⟩,(R Z3259 u123 123)⟩,⟨⟨Z931,(R Z5150 u36 36),Z931,Z931⟩,⟨Z1754,Z7089,Z1754,Z1754⟩,Z2590,Z3510⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z1154,(R (R Z5505 u56 56) u120 120),Z1154,Z1154⟩,⟨(R (R Z2058 u102 102) u120 120),(R (R Z7448 u16 16) u80 80),(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,(R Z2829 u56 56)⟩,⟨⟨(R u74 Z498 74),(R (R Z4300 u56 56) u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1423 91),Z6767,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2332,(R (R Z7582 u21 21) u85 85),Z2332,Z2332⟩,(R u121 Z3144 121)⟩,⟨⟨Z739,Z4672,Z739,Z739⟩,⟨(R u27 Z1564 27),(R (R Z6940 u16 16) u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2463,Z7845,Z2463,Z2463⟩,(R Z3289 u56 56)⟩,⟨⟨(R u91 Z980 91),(R (R (R Z5273 u36 36) u56 56) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1814,Z7132,Z1814,Z1814⟩,Z2639,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,Z5319,Z992,Z992⟩,⟨Z1848,Z7162,Z1848,Z1848⟩,(R Z2646 u123 123)⟩,⟨⟨(R u72 Z184 72),Z3839,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1170 u21 21),Z5587,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2096 121),(R (R Z7453 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2849⟩,⟨⟨(R u74 Z504 74),Z4324,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1428 91),(R (R Z6781 u16 16) u80 80),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,(R (R Z7587 u21 21) u85 85),Z2348,Z2348⟩,Z3160⟩,⟨⟨Z761,(R (R Z4696 u56 56) u120 120),Z761,Z761⟩,⟨(R u91 Z1580 91),(R (R Z6945 u16 16) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2483 u80 80) u108 108),Z3296⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1022,(R Z5375 u36 36),Z1022,Z1022⟩,⟨(R u37 Z1881 37),(R (R Z7320 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2688⟩,⟨⟨(R u72 Z287 72),Z4050,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1222 u8 8),(R Z5763 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u74 Z2162 74),(R (R Z7479 u16 16) u80 80),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u91 Z555 91),Z4448,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,(R (R Z6809 u21 21) u85 85),Z1503,Z1503⟩,⟨(R Z2376 u102 102),(R (R Z7607 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3196⟩,⟨⟨Z883,Z5021,Z883,Z883⟩,⟨(R Z1631 u16 16),Z6978,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2547,Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3742,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R Z5404 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7414 u16 16) u21 21) u80 80) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u72 Z389 72),Z4146,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u74 Z1347 74),(R (R Z5843 u56 56) u120 120),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2226 44),(R (R Z7496 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z644,Z4548,Z644,Z644⟩,⟨Z1519,Z6847,Z1519,Z1519⟩,⟨Z2409,Z7648,Z2409,Z2409⟩,Z3219⟩,⟨⟨Z918,(R (R Z5098 u56 56) u120 120),Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7073 u16 16) u80 80),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2579,Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,Z5462,Z1138,Z1138⟩,⟨(R u101 Z1999 101),(R (R Z7434 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2797⟩,⟨⟨(R u65 Z443 65),(R (R Z4240 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1395 27),Z6719,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2304 101),(R (R Z7568 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3105⟩,⟨⟨(R u74 Z703 74),(R (R Z4636 u56 56) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1544,Z6897,Z1544,Z1544⟩,⟨Z2435,Z7788,Z2435,Z2435⟩,Z3265⟩,⟨⟨Z936,Z5171,Z936,Z936⟩,⟨(R Z1763 u102 102),(R (R Z7096 u21 21) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2600,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3616,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1002,Z5324,Z1002,Z1002⟩,⟨Z1856,Z7166,Z1856,Z1856⟩,Z2656⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3860,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,Z5661,Z1183,Z1183⟩,⟨(R u121 Z2109 121),(R (R Z7458 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u74 Z509 74),Z4348,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6787 u16 16) u80 80),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R Z2354 u38 38),(R (R Z7592 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3174⟩,⟨⟨Z766,(R (R Z4714 u56 56) u120 120),Z766,Z766⟩,⟨(R u91 Z1590 91),Z6956,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2487 u80 80) u108 108),Z3303⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,(R Z5379 u36 36),Z1029,Z1029⟩,⟨(R u101 Z1895 101),(R (R Z7400 u16 16) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2695 u120 120)⟩,⟨⟨(R Z323 u8 8),Z4072,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u72 Z1230 72),(R (R (R Z5775 u36 36) u56 56) u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2175 44),(R (R Z7483 u16 16) u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨Z1507,(R (R Z6814 u21 21) u85 85),Z1507,Z1507⟩,⟨(R Z2381 u102 102),(R (R Z7619 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3200⟩,⟨⟨Z896,Z5033,Z896,Z896⟩,⟨Z1645,Z6997,Z1645,Z1645⟩,Z2557,Z3359⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1110,Z5417,Z1110,Z1110⟩,⟨(R u37 Z1971 37),(R (R (R (R Z7419 u16 16) u21 21) u80 80) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2758⟩,⟨⟨(R u72 Z398 72),Z4160,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u74 Z1353 74),Z5850,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2233 44),Z7501,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3052⟩,⟨⟨Z665,(R Z4578 u36 36),Z665,Z665⟩,⟨Z1529,Z6870,Z1529,Z1529⟩,⟨Z2416,Z7674,Z2416,Z2416⟩,Z3240⟩,⟨⟨Z923,Z5116,Z923,Z923⟩,⟨Z1712,(R (R Z7078 u16 16) u80 80),Z1712,Z1712⟩,Z2583,Z3452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u85 85),Z5478,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7440 u16 16) u80 80),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2804 u102 102)⟩,⟨⟨(R u74 Z488 74),Z4264,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1400 27),Z6736,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R (R Z7573 u21 21) u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z707,Z4652,Z707,Z707⟩,⟨Z1549,(R (R Z6932 u16 16) u80 80),Z1549,Z1549⟩,⟨(R u44 Z2440 44),Z7807,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3271⟩,⟨⟨(R u91 Z964 91),(R (R Z5187 u56 56) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1788 u36 36),(R (R Z7103 u21 21) u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2621,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,(R (R Z5359 u56 56) u120 120),Z1009,Z1009⟩,⟨(R Z1865 u108 108),(R (R Z7296 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3875,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),Z5735,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2122,(R (R Z7463 u16 16) u80 80),Z2122,Z2122⟩,Z2858⟩,⟨⟨(R u27 Z522 27),Z4360,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1483,(R (R Z6791 u16 16) u80 80),Z1483,Z1483⟩,⟨Z2359,(R (R Z7597 u21 21) u85 85),Z2359,Z2359⟩,Z3180⟩,⟨⟨(R Z772 u80 80),Z4728,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1597 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2516 121),(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1034,Z5387,Z1034,Z1034⟩,⟨(R u101 Z1899 101),(R (R Z7406 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2700⟩,⟨⟨(R u72 Z334 72),Z4094,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u72 Z1241 72),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2211,(R (R Z7487 u16 16) u80 80),Z2211,Z2211⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z605 74),Z4508,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1511,Z6825,Z1511,Z1511⟩,⟨Z2392,(R (R Z7630 u21 21) u85 85),Z2392,Z2392⟩,Z3204⟩,⟨⟨Z905,Z5072,Z905,Z905⟩,⟨(R Z1655 u80 80),Z7028,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2563,Z3376⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R u101 Z1985 101),(R (R Z7424 u16 16) u80 80),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R (R Z4176 u56 56) u120 120),(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u91 Z1379 91),(R (R Z5857 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2242 44),Z7506,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3089⟩,⟨⟨Z670,Z4596,Z670,Z670⟩,⟨Z1535,Z6877,Z1535,Z1535⟩,⟨Z2424,Z7730,Z2424,Z2424⟩,Z3252⟩,⟨⟨Z927,Z5136,Z927,Z927⟩,⟨(R Z1737 u38 38),(R (R Z7082 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2587,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u85 85),Z5491,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7444 u16 16) u80 80),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2821⟩,⟨⟨(R u74 Z495 74),Z4284,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1404 27),Z6743,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2322 101),(R (R Z7577 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z717,(R (R Z4660 u56 56) u120 120),Z717,Z717⟩,⟨(R u27 Z1558 27),(R (R Z6936 u16 16) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 Z2447 44),Z7833,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3280⟩,⟨⟨(R u91 Z973 91),Z5215,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1811,Z7116,Z1811,Z1811⟩,Z2630,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1015,(R (R Z5369 u56 56) u120 120),Z1015,Z1015⟩,⟨(R Z1870 u108 108),(R (R Z7303 u16 16) u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2677⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3881,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1200 u85 85),(R (R Z5748 u56 56) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u74 Z2150 74),(R (R Z7475 u16 16) u80 80),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z546 91),Z4395,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1499 u85 85) u89 89),Z6800,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2367,(R (R Z7602 u21 21) u85 85),Z2367,Z2367⟩,Z3192⟩,⟨⟨(R u65 Z859 65),Z4957,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1621,(R (R Z6968 u21 21) u85 85),Z1621,Z1621⟩,(R u121 Z2529 121),Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z5399 u56 56) u120 120),Z1038,Z1038⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7410 u16 16) u80 80),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u37 Z2714 37)⟩,⟨⟨(R u72 Z382 72),Z4112,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R Z1329 u25 25),Z5793,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7491 u21 21) u85 85),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2976 121)⟩,⟨⟨Z622,(R (R Z4538 u56 56) u120 120),Z622,Z622⟩,⟨Z1515,Z6840,Z1515,Z1515⟩,⟨Z2403,Z7640,Z2403,Z2403⟩,Z3208⟩,⟨⟨Z911,Z5089,Z911,Z911⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2573,Z3384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3780,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,Z5447,Z1134,Z1134⟩,⟨(R u101 Z1995 101),(R (R Z7429 u16 16) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R Z4214 u36 36),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u91 Z1388 91),(R (R Z5871 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z7519,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3100 u123 123)⟩,⟨⟨Z681,Z4616,Z681,Z681⟩,⟨Z1540,(R (R Z6888 u21 21) u85 85),Z1540,Z1540⟩,⟨Z2431,Z7759,Z2431,Z2431⟩,(R Z3260 u123 123)⟩,⟨⟨Z932,(R (R (R Z5153 u36 36) u56 56) u120 120),Z932,Z932⟩,⟨(R Z1759 u102 102),Z7090,(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2591,Z3538⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3830,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1158,(R (R (R Z5547 u36 36) u56 56) u120 120),Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z7449 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u74 Z499 74),Z4304,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1424 91),Z6769,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2339,(R (R Z7583 u21 21) u85 85),Z2339,Z2339⟩,(R u121 Z3149 121)⟩,⟨⟨Z742,Z4676,Z742,Z742⟩,⟨(R u27 Z1565 27),(R (R Z6941 u16 16) u80 80),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2464,Z7846,Z2464,Z2464⟩,(R Z3290 u56 56)⟩,⟨⟨(R u91 Z982 91),(R Z5274 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1815,Z7142,Z1815,Z1815⟩,(R Z2641 u123 123),Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z999,Z5320,Z999,Z999⟩,⟨Z1850,Z7163,Z1850,Z1850⟩,Z2647⟩,⟨⟨(R u72 Z185 72),Z3841,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1180,Z5596,Z1180,Z1180⟩,⟨(R u121 Z2100 121),(R (R Z7455 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2850⟩,⟨⟨(R u74 Z506 74),Z4328,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1429 91),(R (R Z6782 u16 16) u80 80),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),(R (R Z7588 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3166⟩,⟨⟨Z763,Z4704,Z763,Z763⟩,⟨(R u91 Z1584 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2484 u80 80) u108 108),Z3297⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1026,(R Z5376 u36 36),Z1026,Z1026⟩,⟨(R u37 Z1885 37),(R (R Z7324 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2689⟩,⟨⟨(R Z298 u102 102),Z4052,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z5770 u36 36) u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u74 Z2163 74),(R (R Z7480 u16 16) u80 80),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z557 91),(R (R Z4456 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,(R (R Z6810 u21 21) u85 85),Z1504,Z1504⟩,⟨(R Z2377 u102 102),(R (R Z7608 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3197⟩,⟨⟨Z884,Z5022,Z884,Z884⟩,⟨Z1634,Z6983,Z1634,Z1634⟩,Z2548,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z5408 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u37 Z1962 37),(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u72 Z391 72),(R Z4150 u36 36),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u74 Z1349 74),(R (R Z5847 u56 56) u120 120),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u44 Z2227 44),(R (R Z7497 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z647,(R (R (R Z4574 u36 36) u56 56) u120 120),Z647,Z647⟩,⟨Z1520,Z6850,Z1520,Z1520⟩,⟨Z2411,Z7650,Z2411,Z2411⟩,(R Z3233 u59 59)⟩,⟨⟨Z920,Z5100,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7074 u16 16) u80 80),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2580,Z3403⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,(R Z5466 u36 36),Z1139,Z1139⟩,⟨(R u101 Z2000 101),(R (R Z7435 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨(R u65 Z447 65),Z4252,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1396 27),Z6727,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2307 101),(R (R Z7569 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z704 74),Z4640,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1545,Z6899,Z1545,Z1545⟩,⟨(R u44 Z2436 44),Z7789,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3267⟩,⟨⟨(R u27 Z941 27),(R (R Z5174 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R (R Z7097 u21 21) u85 85),Z1765,Z1765⟩,Z2604,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,Z5325,Z1003,Z1003⟩,⟨Z1857,Z7170,Z1857,Z1857⟩,Z2662⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3861,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1184,(R (R Z5689 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2112,(R (R Z7459 u16 16) u80 80),Z2112,Z2112⟩,(R Z2855 u120 120)⟩,⟨⟨(R u74 Z510 74),(R (R Z4354 u56 56) u120 120),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1470 u25 25),(R (R Z6788 u16 16) u80 80),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2355 u38 38),(R (R Z7593 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3175⟩,⟨⟨Z768,(R (R Z4716 u56 56) u120 120),Z768,Z768⟩,⟨(R u91 Z1591 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2490 57),Z3306⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,(R Z5380 u36 36),Z1030,Z1030⟩,⟨(R u101 Z1896 101),(R (R Z7401 u16 16) u80 80),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2696 u120 120)⟩,⟨⟨(R Z324 u8 8),Z4080,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u72 Z1233 72),(R Z5776 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2179 44),(R (R Z7484 u16 16) u80 80),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u44 Z574 44),Z4496,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1508,Z6819,Z1508,Z1508⟩,⟨Z2382,(R (R Z7621 u21 21) u85 85),Z2382,Z2382⟩,Z3201⟩,⟨⟨Z898,Z5039,Z898,Z898⟩,⟨Z1647,Z7003,Z1647,Z1647⟩,Z2558,Z3372⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3750,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1111,Z5431,Z1111,Z1111⟩,⟨(R u37 Z1972 37),(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2760⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4162,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1355 u89 89),Z5851,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u44 Z2235 44),Z7502,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z666,(R Z4584 u36 36),Z666,Z666⟩,⟨Z1530,Z6871,Z1530,Z1530⟩,⟨Z2418,Z7678,Z2418,Z2418⟩,Z3245⟩,⟨⟨Z924,Z5125,Z924,Z924⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7079 u16 16) u80 80),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2584,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u85 85),Z5481,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7441 u16 16) u80 80),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨(R u74 Z489 74),Z4268,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1401 27),Z6737,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),(R (R Z7574 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z714 74),(R (R Z4657 u56 56) u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1551,(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),Z1551,Z1551⟩,⟨(R u44 Z2441 44),Z7809,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3274⟩,⟨⟨(R u91 Z967 91),Z5193,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1789 u36 36),(R (R Z7105 u21 21) u85 85),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2623,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1011,Z5360,Z1011,Z1011⟩,⟨(R Z1866 u108 108),(R (R Z7297 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3876,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1196 u85 85),Z5736,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2128 44),(R (R Z7465 u16 16) u80 80),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u27 Z531 27),Z4364,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6792 u16 16) u80 80),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2361,(R (R Z7599 u21 21) u85 85),Z2361,Z2361⟩,Z3186⟩,⟨⟨(R Z773 u80 80),Z4732,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1598 91),(R (R Z6965 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2519 121),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1035,Z5390,Z1035,Z1035⟩,⟨(R u101 Z1901 101),(R (R Z7407 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u72 Z335 72),Z4096,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u72 Z1244 72),(R (R (R Z5784 u36 36) u56 56) u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2214,(R (R Z7488 u16 16) u80 80),Z2214,Z2214⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4512,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1512,Z6829,Z1512,Z1512⟩,⟨Z2395,(R (R Z7631 u21 21) u85 85),Z2395,Z2395⟩,Z3205⟩,⟨⟨Z906,Z5077,Z906,Z906⟩,⟨(R Z1656 u80 80),Z7033,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2568,Z3378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3757,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1115,Z5441,Z1115,Z1115⟩,⟨(R u101 Z1986 101),(R (R Z7425 u16 16) u80 80),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4178,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u91 Z1380 91),(R (R Z5863 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7507,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3093⟩,⟨⟨Z671,Z4600,Z671,Z671⟩,⟨Z1537,Z6880,Z1537,Z1537⟩,⟨Z2427,Z7754,Z2427,Z2427⟩,Z3257⟩,⟨⟨Z929,(R (R Z5144 u56 56) u120 120),Z929,Z929⟩,⟨Z1752,Z7083,Z1752,Z1752⟩,Z2588,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,Z5493,Z1147,Z1147⟩,⟨(R u72 Z2044 72),(R (R Z7445 u16 16) u80 80),(R u72 Z2044 72),(R u72 Z2044 72)⟩,Z2824⟩,⟨⟨(R u74 Z496 74),Z4292,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1421 91),(R (R Z6764 u16 16) u80 80),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2325,(R (R Z7578 u21 21) u85 85),Z2325,Z2325⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z721 u80 80),Z4662,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1559 27),(R (R Z6937 u16 16) u80 80),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2449,Z7834,Z2449,Z2449⟩,Z3283⟩,⟨⟨(R u91 Z977 91),Z5221,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1812,Z7122,Z1812,Z1812⟩,Z2632,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1016,Z5371,Z1016,Z1016⟩,⟨(R u37 Z1878 37),(R (R Z7304 u16 16) u80 80),(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2681⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3883,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1201,(R (R Z5749 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u74 Z2152 74),(R (R Z7476 u16 16) u80 80),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z548 91),(R (R Z4408 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,(R (R Z6806 u21 21) u85 85),Z1500,Z1500⟩,⟨Z2368,(R (R Z7603 u21 21) u85 85),Z2368,Z2368⟩,Z3193⟩,⟨⟨(R u65 Z866 65),Z4959,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1627 u16 16),(R (R Z6969 u21 21) u85 85),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u121 Z2532 121),Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1040,Z5400,Z1040,Z1040⟩,⟨Z1958,(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),Z1958,Z1958⟩,(R u101 Z2729 101)⟩,⟨⟨(R u72 Z383 72),Z4116,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5799,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7492 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2977 121)⟩,⟨⟨Z631,(R (R Z4539 u56 56) u120 120),Z631,Z631⟩,⟨Z1516,Z6842,Z1516,Z1516⟩,⟨Z2404,Z7641,Z2404,Z2404⟩,Z3209⟩,⟨⟨Z913,Z5090,Z913,Z913⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7070 u16 16) u80 80),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2574,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3784,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1135,Z5452,Z1135,Z1135⟩,⟨(R u101 Z1996 101),(R (R Z7430 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2784⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4224,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),(R (R Z6716 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z7526,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z691,Z4624,Z691,Z691⟩,⟨Z1541,Z6890,Z1541,Z1541⟩,⟨Z2432,Z7771,Z2432,Z2432⟩,(R Z3262 u123 123)⟩,⟨⟨Z933,(R Z5154 u36 36),Z933,Z933⟩,⟨(R Z1760 u102 102),Z7093,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2592,Z3539⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3833,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1167,(R (R Z5568 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u57 Z2070 57),(R (R Z7450 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2831 u56 56)⟩,⟨⟨(R u74 Z500 74),Z4308,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1425 91),Z6773,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,(R (R Z7584 u21 21) u85 85),Z2341,Z2341⟩,(R u121 Z3150 121)⟩,⟨⟨Z744,(R (R Z4680 u56 56) u120 120),Z744,Z744⟩,⟨(R u27 Z1570 27),(R (R Z6942 u16 16) u80 80),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2469,Z3291⟩,⟨⟨Z985,(R (R Z5294 u56 56) u120 120),Z985,Z985⟩,⟨Z1817,Z7148,Z1817,Z1817⟩,(R Z2642 u123 123),Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32298 ok32298)
