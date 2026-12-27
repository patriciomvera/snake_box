import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32653 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 131956697071716) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 9372063005305799114848) (lf 106115557138605) (lf 106115557138605)) (node (lf 132506789404901) (lf 130851279847436) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 106507) (lf 3424567) (lf 106507) (lf 106507)) (node (lf 12550791331) (lf 1035937875927810076) (lf 12550791331) (lf 12550791331)) (node (lf 9445602263833815416992) (lf 1112516660839645198) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332567834702) (lf 8560027928508030550048) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1677910025) (lf 3391869) (lf 1677910025) (lf 1677910025)) (node (lf 26941189365801) (lf 8265006128515753967656) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134423) (lf 882808893070671932) (lf 14430134423) (lf 14430134423)) (node (lf 2023635) (lf 8781713125362212110384) (lf 2023635) (lf 2023635))) (node (node (lf 122606352326811) (lf 138549740404776) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564823) (lf 9298185928430976794668) (lf 1564823) (lf 1564823)) (node (lf 6913040483) (lf 6493992579054663139336) (lf 6913040483) (lf 6913040483)) (lf 114852675792889672658419772))) (node (node (node (lf 872488965) (lf 3211529) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 7896161310237346398232) (lf 11342766215) (lf 11342766215)) (node (lf 4362592315) (lf 806221308240166920) (lf 4362592315) (lf 4362592315)) (node (lf 9150666052579048063176) (lf 8707601871202370748430) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961593097067773902854) (lf 3293509) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59927477723149) (lf 9298185919634883772444) (lf 59927477723149) (lf 59927477723149)) (node (lf 14362935430) (lf 846764694902824992) (lf 14362935430) (lf 14362935430)) (node (lf 1144046262788374702) (lf 127554087092256) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85231410240267290920763402) (lf 105563317338136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751783085) (lf 9371972902526925963304) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549304248956256280) (lf 1112516664463523908) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980582645) (lf 8781695121958818873412) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843072142) (lf 13423198254) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12416622761) (lf 9297996781644673400884) (lf 12416622761) (lf 12416622761)) (node (lf 130307766132963) (lf 8191237149027105013768) (lf 130307766132963) (lf 130307766132963)) (lf 69826438225983))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 7895963154052764991516) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325167) (lf 999873892053663752) (lf 17114325167) (lf 17114325167)) (node (lf 1958123) (lf 9445804900524521013262) (lf 1958123) (lf 1958123))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 130304812916909) (lf 7822194193255813709854) (lf 130304812916909) (lf 130304812916909)) (node (lf 12175328519692063621130) (lf 1062947929088426016) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507192107241) (lf 8707709969688055742500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 33537319477275) (lf 126454307012636) (lf 33537319477275) (lf 33537319477275)) (node (lf 434227) (lf 9371756731943835041836) (lf 434227) (lf 434227)) (node (lf 69825364451359) (lf 17180917811) (lf 69825364451359) (lf 69825364451359)) (node (lf 2023655) (lf 9445804950002544263272) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910169) (lf 136351925076026) (lf 106113677910169) (lf 106113677910169)) (node (lf 16845873339) (lf 1008916280579457088) (lf 16845873339) (lf 16845873339)) (node (lf 9003074085041039229124) (lf 84671790792716) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70927023841401))) (node (node (node (lf 1188963496369373188) (lf 3375401) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104447385737) (lf 9371720694350722990108) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197744801) (lf 16577036300) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104127639781) (lf 8560136011600552755226) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 954862087519273092) (lf 3342703) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12819243183) (lf 8264916056523206393896) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1062939679999754276) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314353) (lf 9445804912619148918820) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 18144022454295) (lf 136350046027806) (lf 18144022454295) (lf 18144022454295)) (node (lf 16443154597) (lf 8265096202707324796972) (lf 16443154597) (lf 16443154597)) (node (lf 140202699579551) (lf 1153052358504087662) (lf 140202699579551) (lf 140202699579551)) (lf 8523833435)) (node (node (lf 1368227) (lf 16644636792) (lf 1368227) (lf 1368227)) (node (lf 35738221912093) (lf 1144039663100477540) (lf 35738221912093) (lf 35738221912093)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841)) (lf 70926621089889)))) (node (node (node (node (lf 548871) (lf 9482770506747171700960) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 136354877866086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 9298194966416557129828) (lf 139101174472877) (lf 139101174472877)) (node (lf 132506789404873) (lf 8707908114877520871436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1206980094170578948) (lf 3440955) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128655344107682) (lf 9150539909450900865052) (lf 128655344107682) (lf 128655344107682)) (node (lf 1459221259480481796) (lf 1153019920428040206) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 110621361578709332299202606) (lf 96767761055776) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3825410057) (lf 3359103) (lf 3825410057) (lf 3825410057)) (node (lf 62125695688745) (lf 9371810772940340330536) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885333) (lf 1044938479656304700) (lf 8120885333) (lf 8120885333)) (node (lf 2056371) (lf 127555966140476) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326799) (lf 105564659515436) (lf 122606352326799) (lf 122606352326799)) (node (lf 2023575) (lf 9372026947921477763116) (lf 2023575) (lf 2023575)) (node (lf 15369789603) (lf 8191093033839028895752) (lf 15369789603) (lf 15369789603)) (lf 139105067180221))) (node (node (node (lf 4630618117) (lf 3326217) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 9150548914451132366872) (lf 11745419399) (lf 11745419399)) (node (lf 8523341883) (lf 806234502379896840) (lf 8523341883) (lf 8523341883)) (node (lf 9150666052579047833768) (lf 103363622961166) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96217938911367) (lf 3244363) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879686285) (lf 9298194926834138529820) (lf 11879686285) (lf 11879686285)) (node (lf 1646789) (lf 882803943993278496) (lf 1646789) (lf 1646789)) (node (lf 70926084202605) (lf 8707908125872637149216) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 85232590957989897410068490) (lf 136349643374616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 132504104607919) (lf 9371981909726180720680) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 1153029268759904324) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 127558247841886) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749213) (lf 138550143057966) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526425) (lf 1080973873812209716) (lf 12953526425) (lf 12953526425)) (node (lf 130307497681061) (lf 122054918258696) (lf 130307497681061) (lf 130307497681061)) (lf 115457101795695841518534718))) (node (node (node (lf 2617368583) (lf 3391773) (lf 2617368583) (lf 2617368583)) (node (lf 89464347826474012186542088) (lf 9150341751067296202780) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 70922862583857) (lf 1071955126732570632) (lf 70922862583857) (lf 70922862583857)) (node (lf 68727060930661) (lf 6936714446720102334490) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12147990675) (lf 3211625) (lf 12147990675) (lf 12147990675)) (node (lf 130304812884109) (lf 9150359766565317345310) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 806241101328810020) (lf 6375989263) (lf 6375989263)) (node (lf 16175194345) (lf 8707745998485074772004) (lf 16175194345) (lf 16175194345))) (node (node (lf 1279055281468424204) (lf 139648446742556) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1482931) (lf 9150422824656682041388) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664121374) (lf 1112516666208354398) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8658034793)) (node (node (lf 123705863938201) (lf 116561118134336) (lf 123705863938201) (lf 123705863938201)) (node (lf 9224227824150620029082) (lf 9298167925027583557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074083391570215076) (lf 87970325725196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 70927023808625))) (node (node (node (lf 1188972293469052932) (lf 3440943) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128105521160329) (lf 7084387479601361141788) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115557105825) (lf 1071955127001006092) (lf 106115557105825) (lf 106115557105825)) (node (lf 139104127590573) (lf 127553684439066) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 3359091) (lf 10268893331) (lf 10268893331)) (node (lf 131403519221927) (lf 9150359772062875484200) (lf 131403519221927) (lf 131403519221927)) (node (lf 981902380739747986) (lf 1153019921904435236) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 958515) (lf 107763951239216) (lf 958515) (lf 958515))) (node (node (lf 18144022421519) (lf 95668786282536) (lf 18144022421519) (lf 18144022421519)) (node (lf 417831) (lf 8265105209906579554348) (lf 417831) (lf 417831)) (node (lf 1144037465621446814) (lf 8190984947447971807240) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 16980599003)) (node (node (lf 55528894308389) (lf 131955623329876) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570745373) (lf 1135039060915486832) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642343) (lf 8781442889593360089100) (lf 66528037642343) (lf 66528037642343)) (lf 116061638510497148659695712)))) (node (node (node (node (lf 1106053) (lf 9482770504547611443392) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 139654083887216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905906333) (lf 9298276031209849946212) (lf 139100905906333) (lf 139100905906333)) (node (lf 132506789388457) (lf 6051252710184853962766) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95118293049477) (lf 3309885) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 9298122869240100470812) (lf 26941055082509) (lf 26941055082509)) (node (lf 116561655931012) (lf 16577151002) (lf 116561655931012) (lf 116561655931012)) (node (lf 132507192090799) (lf 7231970441589584003104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805780617) (lf 3473791) (lf 10805780617) (lf 10805780617)) (node (lf 62126769446957) (lf 1080973873006903336) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885273) (lf 13153894451) (lf 8120885273) (lf 8120885273)) (node (lf 9224480056518695862450) (lf 8781695117560772362300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218076303) (lf 123156845821996) (lf 122606218076303) (lf 122606218076303)) (node (lf 3825639449) (lf 9298023799943902789678) (lf 3825639449) (lf 3825639449)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069)) (lf 1153060609606975724))) (node (node (node (lf 11074084997) (lf 3260685) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 8264852999531353325596) (lf 1384489) (lf 1384489)) (node (lf 12953575611) (lf 882803942382665736) (lf 12953575611) (lf 12953575611)) (node (lf 7449960547) (lf 8560172033800502018062) (lf 7449960547) (lf 7449960547))) (node (node (lf 11678236815) (lf 3424599) (lf 11678236815) (lf 11678236815)) (node (lf 15906218149) (lf 9298275991627431346204) (lf 15906218149) (lf 15906218149)) (node (lf 1646729) (lf 12013797408) (lf 1646729) (lf 1646729)) (node (lf 70926084202545) (lf 7231916400593078714404) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 120409073901723) (lf 95667980976156) (lf 120409073901723) (lf 120409073901723)) (node (lf 132504104607913) (lf 9372080988917983051816) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070875) (lf 15570722920) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 129757942218856) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293657) (lf 131953475846196) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711622809) (lf 8855301948771138011194) (lf 16711622809) (lf 16711622809)) (node (lf 130307766132901) (lf 140746616209416) (lf 130307766132901) (lf 130307766132901)) (lf 140204578824415))) (node (node (node (lf 1122439) (lf 3211553) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 7084324429206577840156) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862469153) (lf 806241099718197260) (lf 70922862469153) (lf 70922862469153)) (node (lf 13429788193594314408036) (lf 8707601877799440515098) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12147957893) (lf 3244397) (lf 12147957893) (lf 12147957893)) (node (lf 61026184060967) (lf 1026930676807270430) (lf 61026184060967) (lf 61026184060967)) (node (lf 1835208) (lf 882803944261713956) (lf 1835208) (lf 1835208)) (node (lf 16175194289) (lf 130852890460196) (lf 16175194289) (lf 16175194289))) (node (node (lf 10537361549) (lf 98966650126366) (lf 10537361549) (lf 10537361549)) (node (lf 1482805) (lf 9298023798844391161900) (lf 1482805) (lf 1482805)) (node (lf 140202833862875) (lf 1112518865902731368) (lf 140202833862875) (lf 140202833862875)) (lf 1153058410315284712)) (node (node (lf 1008894837821505688) (lf 131954281152576) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723839311931) (lf 9372026958916594040896) (lf 68723839311931) (lf 68723839311931)) (node (lf 108203214782563847118798886) (lf 6936714439023520940044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 70927023743041))) (node (node (node (lf 110511187370117) (lf 3260721) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 8412553052910864777244) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197695665) (lf 806241099852414990) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135037413930598572) (lf 8707863086577828479002) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 8412526037910170271784) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685304900) (lf 11811577904) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 111830139851395718072385586) (lf 127555160834096) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915351) (lf 13423149096) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 9371909854331165917228) (lf 1564857) (lf 1564857)) (node (lf 6510338081) (lf 7231817306008113594376) (lf 6510338081) (lf 6510338081)) (lf 17114816699)) (node (node (lf 95119098552483) (lf 139652339056726) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115557187765) (lf 9150548947436481200212) (lf 106115557187765) (lf 106115557187765)) (node (lf 62129454227497) (lf 8707709956493916209164) (lf 62129454227497) (lf 62129454227497)) (lf 141304358969537)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 6641530511643681980440) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808194401632412) (lf 9298276037806919712880) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136905372803273) (lf 6936714440123032567822) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11544002701) (lf 3547567) (lf 11544002701) (lf 11544002701)) (node (lf 59926672416781) (lf 9371954881531346681884) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430052487) (lf 738678303241830432) (lf 14430052487) (lf 14430052487)) (node (lf 140203773485231) (lf 107762877497376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 828750302635278472) (lf 1144040757645852739) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11216124826914795126824) (lf 9298167911833444024360) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967193) (lf 1112511166905303108) (lf 8120967193) (lf 8120967193)) (node (lf 8389566565) (lf 130855037943876) (lf 8389566565) (lf 8389566565))) (node (node (lf 7010483411371519295630) (lf 138550008840236) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8120705081) (lf 1117002670428586030) (lf 8120705081) (lf 8120705081)) (node (lf 57731139018789) (lf 8781442887394336833544) (lf 57731139018789) (lf 57731139018789)) (lf 1139548161054703804))) (node (node (node (lf 13221601413) (lf 3211535) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061861) (lf 6862945485923151052828) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819325103) (lf 12013600776) (lf 12819325103) (lf 12819325103)) (node (lf 16846266603) (lf 129751902421006) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237139) (lf 3277151) (lf 1237139) (lf 1237139)) (node (lf 103915728511141) (lf 900812295054360606) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 1044933530578911264) (lf 128106595131529) (lf 128106595131529)) (node (lf 70926084153393) (lf 8781442902787499622436) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 981886983818403986) (lf 116558702215196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1080969475564880044) (lf 7084360466799689891884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1826911) (lf 15972810803) (lf 1826911) (lf 1826911)) (node (lf 974951) (lf 140753327095916) (lf 974951) (lf 974951))) (node (node (lf 10625756967207516225560) (lf 105565599039546) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11585104751532957909018) (lf 9298167921729048674362) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134706081079493) (lf 9445777875628221857800) (lf 134706081079493) (lf 134706081079493)) (lf 9445881521099733975230))) (node (node (node (lf 1237127) (lf 3326241) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 8486276978811053899804) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691421857) (lf 1112496869495832588) (lf 106115691421857) (lf 106115691421857)) (node (lf 13429788193594314358828) (lf 8560081968405024210970) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 954848893111255172) (lf 3211631) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 61026049777679) (lf 9298239963929923944478) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 11006828580) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 8781695104366632828964) (lf 17248952557) (lf 17248952557))) (node (node (lf 103914654638221) (lf 116558836432926) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622757) (lf 1080973873275338796) (lf 12416622757) (lf 12416622757)) (node (lf 140202833862815) (lf 1153049056546578536) (lf 140202833862815) (lf 140202833862815)) (lf 1153058410315186360)) (node (node (lf 1335331) (lf 15034024032) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 1117015866312949856) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257831) (lf 8707601870102859120652) (lf 15638257831) (lf 15638257831)) (lf 70926889590849))) (node (node (node (lf 900812293645844612) (lf 3391797) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12550791341) (lf 9297996768450533867548) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595545776) (lf 12013649934) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826572574823) (lf 6493992592248802672672) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429642887) (lf 3449251) (lf 14429642887) (lf 14429642887)) (node (lf 131403384938639) (lf 9297996775047603634216) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1044933531652653104) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8560289146082511536176) (lf 2007251) (lf 2007251))) (node (node (lf 86441664369572614550765582) (lf 125355600674856) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564851) (lf 9298167914032467279916) (lf 1564851) (lf 1564851)) (node (lf 141302345490593) (lf 7231844327605877866504) (lf 141302345490593) (lf 141302345490593)) (lf 70926889607277)) (node (node (lf 125906229436579) (lf 136354475212896) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 9150666047623862812768) (lf 139100906021045) (lf 139100906021045)) (node (lf 13282160193960349040680) (lf 8781532961585907662860) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 141304224751841))))) (node (node (node (node (node (lf 155653) (lf 141303956250817) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 136354743648356) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115557138589) (lf 9372081019704308629600) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835916005) (lf 140746884644876) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 122891) (lf 3473719) (lf 122891) (lf 122891)) (node (lf 102266259734690) (lf 1117002669220626460) (lf 102266259734690) (lf 102266259734690)) (node (lf 565315) (lf 1062947927880466446) (lf 565315) (lf 565315)) (node (lf 110621361578709332567834670) (lf 8707601881097975398432) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 31338296188937) (lf 3416479) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416622125) (lf 8412580081105698816040) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038103) (lf 12616958003) (lf 14967038103) (lf 14967038103)) (node (lf 2023603) (lf 107764756545596) (lf 2023603) (lf 2023603))) (node (node (lf 88521357582479) (lf 139649252048936) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023615) (lf 9371972904725949218860) (lf 2023615) (lf 2023615)) (node (lf 7181492323) (lf 6936714436824497684488) (lf 7181492323) (lf 7181492323)) (lf 14020102025499227619388))) (node (node (node (lf 2483101701) (lf 3227913) (lf 2483101701) (lf 2483101701)) (node (lf 15503532199) (lf 8265096191712208519192) (lf 15503532199) (lf 15503532199)) (node (lf 4362592303) (lf 806222407751811080) (lf 4362592303) (lf 4362592303)) (node (lf 9150666052579048063144) (lf 8781388847497343172622) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961593105863866925062) (lf 3342661) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11068532865974057410596) (lf 9371972895929856196636) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 15436677254) (lf 846775146974248992) (lf 15436677254) (lf 15436677254)) (node (lf 1144046262788341934) (lf 129753110380576) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 85232590831888008332066826) (lf 13423018008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132503030849709) (lf 8855473075661373751336) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 1062957276212330564) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 9445777908613570691140) (lf 16712114405) (lf 16712114405))) (node (node (lf 8191210140077751713934) (lf 123156980039726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416622745) (lf 8265006135112823734324) (lf 12416622745) (lf 12416622745)) (node (lf 128108474425541) (lf 8560172030501967134728) (lf 128108474425541) (lf 128108474425541)) (lf 115457138711704186634747966))) (node (node (node (lf 1006706695) (lf 3277079) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 8412471988117571960860) (lf 31339370061833) (lf 31339370061833)) (node (lf 17114325151) (lf 1044933528968298504) (lf 17114325151) (lf 17114325151)) (node (lf 1925347) (lf 87971265249306) (lf 1925347) (lf 1925347))) (node (node (lf 14161240211) (lf 3408231) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 7895981169550786134046) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925339) (lf 1062937480976498720) (lf 1925339) (lf 1925339)) (node (lf 141303419363565) (lf 8781496945983028166692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 33537051025421) (lf 131951865233436) (lf 33537051025421) (lf 33537051025421)) (node (lf 483379) (lf 7084387488397454164012) (lf 483379) (lf 483379)) (node (lf 69825364418591) (lf 17181335680) (lf 69825364418591) (lf 69825364418591)) (lf 2023639)) (node (node (lf 123705863954585) (lf 138550948364346) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001394393243) (lf 8855401031261475225664) (lf 138001394393243) (lf 138001394393243)) (node (lf 9003074085041039229092) (lf 8559982881516640485388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70927023841393))) (node (node (node (lf 1188972292462395396) (lf 3408169) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 101716705222793) (lf 6862972507520915324956) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115557171377) (lf 1044933529236733964) (lf 106115557171377) (lf 106115557171377)) (node (lf 139104396091621) (lf 107762474844186) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080579607) (lf 3408241) (lf 2080579607) (lf 2080579607)) (node (lf 11879702671) (lf 8412490009113151242280) (lf 11879702671) (lf 11879702671)) (node (lf 14698602707) (lf 1112518861339328548) (lf 14698602707) (lf 14698602707)) (node (lf 16175145137) (lf 7231970450385677025328) (lf 16175145137) (lf 16175145137))) (node (node (lf 18144022454287) (lf 138549069316126) (lf 18144022454287) (lf 18144022454287)) (node (lf 9002857885867424759972) (lf 9150539918246993887276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144037465621479638) (lf 6493884492663606050824) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 8523833403)) (node (node (lf 1859747) (lf 16913072252) (lf 1859747) (lf 1859747)) (node (lf 68723839311917) (lf 1080990367828803686) (lf 68723839311917) (lf 68723839311917)) (node (lf 62129454243941) (lf 8191147079233580695564) (lf 62129454243941) (lf 62129454243941)) (lf 70926621089857)))) (node (node (node (node (lf 286739) (lf 9482770506747171700928) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 139653412798566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472861) (lf 9371981942711529554020) (lf 139101174472861) (lf 139101174472861)) (node (lf 132506789404841) (lf 9445777877827245113356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1206988890263601156) (lf 3522875) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128655344124066) (lf 9298113862040845713436) (lf 128655344124066) (lf 128655344124066)) (node (lf 11953940565910645915652) (lf 806241100657721370) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 110621361574202983892762670) (lf 8560081971703559094304) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805780631) (lf 3383707) (lf 10805780631) (lf 10805780631)) (node (lf 62126769446959) (lf 1008916278968844328) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 1112516663926652988) (lf 5839167513) (lf 5839167513)) (node (lf 1859795) (lf 129754989428796) (lf 1859795) (lf 1859795))) (node (node (lf 87421577519247) (lf 13423181868) (lf 87421577519247) (lf 87421577519247)) (node (lf 9076653869361316282518) (lf 9298276000423524368428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15772475619) (lf 8707601867903835865096) (lf 15772475619) (lf 15772475619)) (lf 141304224719085))) (node (node (node (lf 4630814725) (lf 3178765) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 4228243487) (lf 806241099449761800) (lf 4228243487) (lf 4228243487)) (node (lf 9150666052578913616040) (lf 8560136005003482988558) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95668115988614) (lf 3293515) (lf 95668115988614) (lf 95668115988614)) (node (lf 15906250925) (lf 9150666010240467468316) (lf 15906250925) (lf 15906250925)) (node (lf 15638012101) (lf 882793495881351200) (lf 15638012101) (lf 15638012101)) (node (lf 62129856946225) (lf 8781695102167609573408) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 102815008792731) (lf 86871887822876) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751766697) (lf 9150666016837537234984) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107586587) (lf 14899634270) (lf 6107586587) (lf 6107586587)) (node (lf 16980549845) (lf 129757271130206) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528793629) (lf 139649654702126) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711688377) (lf 9298167918430513791028) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 127552476479496) (lf 125909316706469) (lf 125909316706469)) (lf 141304358887647))) (node (node (node (lf 9597689991) (lf 3522845) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 9297915703657241051164) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738221944865) (lf 1153019920025387016) (lf 35738221944865) (lf 35738221944865)) (node (lf 62129722662957) (lf 7231862351899992031258) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10537345157) (lf 3309929) (lf 10537345157) (lf 10537345157)) (node (lf 8707709976289488437388) (lf 9371720695450234617886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731087) (lf 846775147242684452) (lf 7449731087) (lf 7449731087)) (node (lf 132507192074417) (lf 122056797306916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805813403) (lf 92369580261406) (lf 10805813403) (lf 10805813403)) (node (lf 1532083) (lf 9297996777246626889772) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424395685918) (lf 1062971569863491678) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 113643749955258445950943288)) (node (node (lf 123708011454621) (lf 117660629778496) (lf 123708011454621) (lf 123708011454621)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 9003074085041038983332) (lf 8560009903114404757516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 70927023808609))) (node (node (node (lf 92919001325703) (lf 3178801) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 900822190524940316) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197728433) (lf 1153019920293822476) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135039063399416036) (lf 129752707727386) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10671562903) (lf 3391859) (lf 10671562903) (lf 10671562903)) (node (lf 131404458762415) (lf 9297933724652820332584) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 1153011673151234084) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 8560172052492199690288) (lf 1007667) (lf 1007667))) (node (node (lf 52229017165847) (lf 98967321215016) (lf 52229017165847) (lf 52229017165847)) (node (lf 417815) (lf 8855401020266358947884) (lf 417815) (lf 417815)) (node (lf 1144036915530088606) (lf 8707493781512778776584) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 16980598971)) (node (node (lf 88253503491431971867082756) (lf 138552693194836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95507501207548606221221916) (lf 1144046260170244208) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129454243881) (lf 7231970430594467725324) (lf 62129454243881) (lf 62129454243881)) (lf 116061638501487749844697152)))) (node (node (node (node (lf 1204357) (lf 9482761497348356702400) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 138555109113976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7084401006900703232156) (lf 9372063007504822370404) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835899593) (lf 6936696425724523053070) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 94568470126724) (lf 3350935) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926672416805) (lf 9371909845535072895004) (lf 59926672416805) (lf 59926672416805)) (node (lf 125357748953220) (lf 1112511164086730778) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507192058031) (lf 103364830920736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416458905) (lf 3539327) (lf 12416458905) (lf 12416458905)) (node (lf 62126769446953) (lf 1117002670025932840) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967253) (lf 13154803780) (lf 8120967253) (lf 8120967253)) (node (lf 8389599349) (lf 122058944790596) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592731) (lf 125355869110316) (lf 122608365592731) (lf 122608365592731)) (node (lf 8120639541) (lf 1026930677881012270) (lf 8120639541) (lf 8120639541)) (node (lf 59930162520133) (lf 8191147077034557440008) (lf 59930162520133) (lf 59930162520133)) (lf 9445872513900345131196))) (node (node (node (lf 13221568645) (lf 3293453) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 8412426952121298173980) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575599) (lf 882780301741817864) (lf 12953575599) (lf 12953575599)) (node (lf 8255299691) (lf 8707745986390446866446) (lf 8255299691) (lf 8255299691))) (node (node (lf 95668115988614) (lf 3227993) (lf 95668115988614) (lf 95668115988614)) (node (lf 12684992653) (lf 9372062967922403770396) (lf 12684992653) (lf 12684992653)) (node (lf 15638012041) (lf 10738393120) (lf 15638012041) (lf 15638012041)) (node (lf 70926084186217) (lf 96768029491236) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 837756402579759250) (lf 102265050841116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864788446912544936) (lf 900815594528817196) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 16577790056) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 130857453863016) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625612834976808796184) (lf 136351522422836) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1531963) (lf 9298023806540972556346) (lf 1531963) (lf 1531963)) (node (lf 134705812644037) (lf 8560289124092278980616) (lf 134705812644037) (lf 134705812644037)) (lf 140203773386943))) (node (node (node (lf 10134610055) (lf 3244321) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289447) (lf 900814493943431196) (lf 128104984289447) (lf 128104984289447)) (node (lf 96718788228421268288241712) (lf 1112485874379390988) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429734148749317144620) (lf 8781388854094412939290) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14295670937) (lf 3309933) (lf 14295670937) (lf 14295670937)) (node (lf 34637904994319) (lf 1080973872335814686) (lf 34637904994319) (lf 34637904994319)) (node (lf 1966280) (lf 882795694904606756) (lf 1966280) (lf 1966280)) (node (lf 141303419347177) (lf 140748495257636) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12684861595) (lf 102265185058846) (lf 12684861595) (lf 12684861595)) (node (lf 11363716799950966136882) (lf 963880282963492908) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123710025195679) (lf 1071984266676387944) (lf 123710025195679) (lf 123710025195679)) (lf 9445854497302812360888)) (node (node (lf 1008911880453079196) (lf 136352327729216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 33539064504365) (lf 9298276011418640646208) (lf 33539064504365) (lf 33539064504365)) (node (lf 13208400238713586335782) (lf 7231862344203410636812) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 70927023611969))) (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 8486340029205837201436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197695649) (lf 846775145766289422) (lf 141300197695649) (lf 141300197695649)) (node (lf 1135039063399366828) (lf 8781650062872800903194) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14429642899) (lf 3375481) (lf 14429642899) (lf 14429642899)) (node (lf 12819226767) (lf 900822191330246696) (lf 12819226767) (lf 12819226767)) (node (lf 14295916741) (lf 11812134960) (lf 14295916741) (lf 14295916741)) (node (lf 2023669) (lf 129754184122416) (lf 2023669) (lf 2023669))) (node (node (lf 52228882915343) (lf 116559507521576) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515687) (lf 8412724198492798189612) (lf 1515687) (lf 1515687)) (node (lf 8657838113) (lf 84671522357256) (lf 8657838113) (lf 8657838113)) (lf 16846250171)) (node (node (lf 99517145063587) (lf 125359358771296) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187757) (lf 9150593983432754987092) (lf 106115557187757) (lf 106115557187757)) (node (lf 66527500738601) (lf 107761535320076) (lf 66527500738601) (lf 66527500738601)) (lf 141304358904033)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 7822194189957278826520) (lf 6912598055) (lf 6912598055)) (node (lf 9298010295745849426076) (lf 9372063014101892137072) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136905372803241) (lf 7231862345302922264590) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 94568470126724) (lf 3178821) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538124849165) (lf 8486529180390187106332) (lf 33538124849165) (lf 33538124849165)) (node (lf 15503794311) (lf 806234503990509600) (lf 15503794311) (lf 15503794311)) (node (lf 140203773452463) (lf 8560172043696106668064) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 92369177608216) (lf 1269787) (lf 1269787)) (node (lf 11216124835161333678124) (lf 8486529186987256873000) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549291054145634328) (lf 1044942872669356083) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566549) (lf 140750642741316) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191075032088930599054) (lf 139649520484396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3825541145) (lf 7084387492795500675124) (lf 3825541145) (lf 3825541145)) (node (lf 64328745918533) (lf 7231970428395444469768) (lf 64328745918533) (lf 64328745918533)) (lf 1153060609204256956))) (node (node (node (lf 1351813) (lf 3244303) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 7084306414808068325404) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 9127780360) (lf 12819325087) (lf 12819325087)) (node (lf 1941739) (lf 130851414065166) (lf 1941739) (lf 1941739))) (node (node (lf 1269907) (lf 3318163) (lf 1269907) (lf 1269907)) (node (lf 97318390243469) (lf 7822176178857304195102) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 1044923082466983968) (lf 15638012041) (lf 15638012041)) (node (lf 13577380161132323242088) (lf 7231970443788607258660) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 981886983952621714) (lf 117658213859356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1080969475564880040) (lf 8264952087519248678956) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825498701911) (lf 15973376110) (lf 69825498701911) (lf 69825498701911)) (node (lf 974935) (lf 140753461313646) (lf 974935) (lf 974935))) (node (node (lf 10625756967207516209176) (lf 116560715481146) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819341499) (lf 8486529196882861523002) (lf 12819341499) (lf 12819341499)) (node (lf 134706081079461) (lf 8781713103371979554824) (lf 134706081079461) (lf 134706081079461)) (lf 9445881518900173848766))) (node (node (node (lf 1368199) (lf 3195173) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 8855211860285916020764) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197744829) (lf 9395658764) (lf 141300197744829) (lf 141300197744829)) (node (lf 132507057873125) (lf 8707655920994969059354) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 954862087519273106) (lf 3260783) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11142328850567662002214) (lf 9372080983420424912926) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167571) (lf 16577232932) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 9445777891021384646692) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12684861581) (lf 117658348077086) (lf 12684861581) (lf 12684861581)) (node (lf 134702591025317) (lf 1117002670294368300) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202699612375) (lf 1071986465699643500) (lf 140202699612375) (lf 140202699612375)) (lf 8523849851)) (node (node (lf 11208532131) (lf 15302459492) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860061) (lf 1035953272043389028) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911075) (lf 8781388846397831544844) (lf 16040911075) (lf 16040911075)) (lf 70926889525345))) (node (node (node (lf 7379454317793297612932) (lf 3424565) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772016813) (lf 9371783744745506291740) (lf 15772016813) (lf 15772016813)) (node (lf 9445602264933595545760) (lf 9530433550) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129856897071) (lf 6936714450018637217824) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131404458745999) (lf 900825489865179176) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376054807) (lf 1062947930162167856) (lf 6376054807) (lf 6376054807)) (node (lf 2007219) (lf 8707863098672456384560) (lf 2007219) (lf 2007219))) (node (node (lf 88521357615255) (lf 126455112319016) (lf 88521357615255) (lf 88521357615255)) (node (lf 1466535) (lf 9371954890327439704108) (lf 1466535) (lf 1466535)) (node (lf 17248821409) (lf 87970057289736) (lf 17248821409) (lf 17248821409)) (lf 68727732019261)) (node (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399599773) (lf 9298240000213807661152) (lf 103916399599773) (lf 103916399599773)) (node (lf 13282196222757368004648) (lf 122055186694156) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 141304224751809))))) (node (node (node (node (node (lf 155655) (lf 141303956119745) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 139653278580836) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 8855473108646722584676) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108608659625) (lf 8560289126291302236172) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 221195) (lf 3359035) (lf 221195) (lf 221195)) (node (lf 128654538801314) (lf 1135017067730141212) (lf 128654538801314) (lf 128654538801314)) (node (lf 1613893) (lf 1071955127135223822) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 8781388857392947822624) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214797321) (lf 3441021) (lf 2214797321) (lf 2214797321)) (node (lf 62125695688749) (lf 9150449844055423057960) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 12617932860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056419) (lf 8560172059089269456956) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326807) (lf 95669054717996) (lf 122606352326807) (lf 122606352326807)) (node (lf 1368215) (lf 9150620983040286703660) (lf 1368215) (lf 1368215)) (node (lf 15504023779) (lf 7231862342004387381256) (lf 15504023779) (lf 15504023779)) (lf 14020088513050675347516))) (node (node (node (lf 4630585349) (lf 3260681) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 9150539907251877609496) (lf 11745419427) (lf 11745419427)) (node (lf 4228341807) (lf 806232303356608520) (lf 4228341807) (lf 4228341807)) (node (lf 8855486620552901755048) (lf 9445471634152094990350) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593105864873598986) (lf 3162443) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879686309) (lf 8855473069064303984668) (lf 11879686309) (lf 11879686309)) (node (lf 126458200129670) (lf 846764698862321696) (lf 126458200129670) (lf 126458200129670)) (node (lf 1974385) (lf 130852622024736) (lf 1974385) (lf 1974385))) (node (node (lf 85232590957989897477251082) (lf 123155503644696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751783081) (lf 9150620980841263448104) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376087635) (lf 1112518863486812228) (lf 6376087635) (lf 6376087635)) (node (lf 16712114389) (lf 8781713136357328388164) (lf 16712114389) (lf 16712114389))) (node (node (lf 1318945) (lf 131953073193006) (lf 1318945) (lf 1318945)) (node (lf 16711622837) (lf 8855301945472603127860) (lf 16711622837) (lf 16711622837)) (node (lf 128108474425509) (lf 8707745983091911983112) (lf 128108474425509) (lf 128108474425509)) (lf 115457138711704186634616894))) (node (node (node (lf 1543577607) (lf 3162395) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128457) (lf 8486258964412544385052) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 1112516660436992008) (lf 1581121) (lf 1581121)) (node (lf 2056427) (lf 8560009910810986151962) (lf 2056427) (lf 2056427))) (node (node (lf 10537345171) (lf 3424615) (lf 10537345171) (lf 10537345171)) (node (lf 130304812884133) (lf 8264916051025648255006) (lf 130304812884133) (lf 130304812884133)) (node (lf 1917146) (lf 1112518861070893088) (lf 1917146) (lf 1917146)) (node (lf 16175194349) (lf 107763145932836) (lf 16175194349) (lf 16175194349))) (node (node (lf 33537319477261) (lf 136349911810076) (lf 33537319477261) (lf 33537319477261)) (node (lf 417827) (lf 7822257251347178405932) (lf 417827) (lf 417827)) (node (lf 105785658228184424664186958) (lf 17181892736) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 2039929)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325083) (lf 8855446067257749012544) (lf 12819325083) (lf 12819325083)) (node (lf 8707908163813707907236) (lf 6493974566855176880140) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 70927023841377))) (node (node (node (lf 9740061028098481635332) (lf 3391789) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521225897) (lf 900815593455075356) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557171361) (lf 1112516660705427468) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507057823917) (lf 8560172040397571784730) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838725143) (lf 3457393) (lf 5838725143) (lf 5838725143)) (node (lf 16040468655) (lf 8486276985408123666472) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1071955128611618852) (lf 14430134419) (lf 14430134419)) (node (lf 17248952497) (lf 103365904662576) (lf 17248952497) (lf 17248952497))) (node (node (lf 34636831121435) (lf 139648580960286) (lf 34636831121435) (lf 34636831121435)) (node (lf 466995) (lf 9298113870836938735660) (lf 466995) (lf 466995)) (node (lf 1008928926708973726) (lf 6936606350433440595976) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 17114833147)) (node (node (lf 1351717) (lf 17047289982) (lf 1351717) (lf 1351717)) (node (lf 68723839311901) (lf 1117019164847833190) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500755045) (lf 8560081960708442816524) (lf 66527500755045) (lf 66527500755045)) (lf 70926620958785)))) (node (node (node (node (lf 548883) (lf 9482770506747171569856) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 136355548954736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103915996946589) (lf 9150666049822886068324) (lf 103915996946589) (lf 103915996946589)) (node (lf 136905372803301) (lf 8781713105571002810380) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1206988891270258698) (lf 3195197) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 10335182874) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192090855) (lf 8707655924293503942688) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10268893321) (lf 3408255) (lf 10268893321) (lf 10268893321)) (node (lf 35737416605737) (lf 1026930677478359080) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967255) (lf 1071960077420576828) (lf 8120967255) (lf 8120967255)) (node (lf 1859763) (lf 130854501072956) (lf 1859763) (lf 1859763))) (node (node (lf 122606218076311) (lf 116559775957036) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515577) (lf 9372062976718496792620) (lf 1515577) (lf 1515577)) (node (lf 15504007331) (lf 9445471630853560107016) (lf 15504007331) (lf 15504007331)) (lf 141304224653501))) (node (node (node (lf 9463472261) (lf 3195149) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 6346391615862070296604) (lf 15503515783) (lf 15503515783)) (node (lf 8523341871) (lf 846775145363636232) (lf 8523341871) (lf 8523341871)) (node (lf 1925227) (lf 8781496933888400261134) (lf 1925227) (lf 1925227))) (node (node (lf 10604372102) (lf 3342667) (lf 10604372102) (lf 10604372102)) (node (lf 12684992677) (lf 9298239962830412316700) (lf 12684992677) (lf 12684992677)) (node (lf 13490495625) (lf 1112496870838009888) (lf 13490495625) (lf 13490495625)) (node (lf 70926084202601) (lf 8781713116566119088160) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 120407194837147) (lf 92369446043676) (lf 120407194837147) (lf 120407194837147)) (node (lf 132503030833321) (lf 9298275998224501112872) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967070931) (lf 16577708126) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 130856782774366) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342749209) (lf 102266661453876) (lf 35736342749209) (lf 35736342749209)) (node (lf 12416524441) (lf 9298239976024551850036) (lf 12416524441) (lf 12416524441)) (node (lf 134706081112293) (lf 129751499767816) (lf 134706081112293) (lf 134706081112293)) (lf 141304358887615))) (node (node (node (lf 10134560903) (lf 3408159) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 6420241642551826022428) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862567473) (lf 806222408020246540) (lf 70922862567473) (lf 70922862567473)) (node (lf 68727060930605) (lf 90170288537626) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147990681) (lf 3178861) (lf 12147990681) (lf 12147990681)) (node (lf 1433647) (lf 9297942726354516951070) (lf 1433647) (lf 1433647)) (node (lf 16175079625) (lf 1112492473059868708) (lf 16175079625) (lf 16175079625)) (node (lf 17248952559) (lf 127554355527716) (lf 17248952559) (lf 17248952559))) (node (node (lf 88521223397517) (lf 94568603549726) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466531) (lf 9371783753541599313964) (lf 1466531) (lf 1466531)) (node (lf 105785658223678075989245982) (lf 1153057309192093790) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 141303956283625)) (node (node (lf 123708011454617) (lf 123158187999296) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026805) (lf 9150666030031676768320) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892455) (lf 8707583855704349605900) (lf 1892455) (lf 1892455)) (lf 70927023808577))) (node (node (node (lf 110511187370119) (lf 3211569) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 7822257242551085383708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197728417) (lf 1112477078420455438) (lf 141300197728417) (lf 141300197728417)) (node (lf 1080994218402152620) (lf 130852219371546) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268893319) (lf 3424627) (lf 10268893319) (lf 10268893319)) (node (lf 131403519221903) (lf 9371720700947792756776) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 846775148047990832) (lf 5704933445) (lf 5704933445)) (node (lf 811091) (lf 8781532981377116962864) (lf 811091) (lf 811091))) (node (node (lf 34636831121423) (lf 102265856147496) (lf 34636831121423) (lf 34636831121423)) (node (lf 93696104730989123072213014) (lf 9150548925446248644652) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843297) (lf 6051171642093026263048) (lf 1843297) (lf 1843297)) (lf 17114816747)) (node (node (lf 88255274378863047984037892) (lf 139652204838996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 95509714816837451367415836) (lf 1135043458961997944) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66527500754985) (lf 103363488743436) (lf 66527500754985) (lf 66527500754985)) (lf 141304359002337)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697964) (lf 9372081021903331885156) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835899561) (lf 87970459942926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10470137988) (lf 3408193) (lf 10470137988) (lf 10470137988)) (node (lf 33538393350157) (lf 9150593952646429409308) (lf 33538393350157) (lf 33538393350157)) (node (lf 125358554259588) (lf 1112516661644951578) (lf 125358554259588) (lf 125358554259588)) (node (lf 140203907735727) (lf 8560136014899087638560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393353) (lf 3309953) (lf 12416393353) (lf 12416393353)) (node (lf 11215908654132681343016) (lf 1135017068535447592) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510256153) (lf 13154312260) (lf 6510256153) (lf 6510256153)) (node (lf 8121131093) (lf 127556503011396) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 131952938975276) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543145) (lf 1035937877135769646) (lf 4362543145) (lf 4362543145)) (node (lf 59930430971973) (lf 8560081958509419560968) (lf 59930430971973) (lf 59930430971973)) (lf 1153060609606975676))) (node (node (node (lf 1155205) (lf 3326221) (lf 1155205) (lf 1155205)) (node (lf 22542605918217) (lf 9371657643955939688476) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 1112496869227397128) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 122055320911886) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3277145) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 9372080982320913285148) (lf 15906349229) (lf 15906349229)) (node (lf 15638012101) (lf 16577200160) (lf 15638012101) (lf 15638012101)) (node (lf 62129722695729) (lf 8191147092427720228900) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 981871590655615122) (lf 105563585773596) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8855301943827497320616) (lf 9150368781461153497132) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846119067) (lf 15839158380) (lf 16846119067) (lf 16846119067)) (node (lf 991351) (lf 140753058660456) (lf 991351) (lf 991351))) (node (node (lf 10625756950164884652056) (lf 138550545711156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11585104751533025091634) (lf 8486457139288823463994) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134705812644005) (lf 8707863076682223829000) (lf 134705812644005) (lf 134705812644005)) (lf 9445881521099734106334))) (node (node (node (lf 11208351879) (lf 3277089) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 7822194192156302082076) (lf 128104447402121) (lf 128104447402121)) (node (lf 96718788228421268288241696) (lf 846775145632071692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314407980) (lf 7231916395095520575514) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 12147990661) (lf 3342701) (lf 12147990661) (lf 12147990661)) (node (lf 61027123601455) (lf 9150539910550412492830) (lf 61027123601455) (lf 61027123601455)) (node (lf 1966304) (lf 11006271524) (lf 1966304) (lf 1966304)) (node (lf 16175177961) (lf 8707863092075386617892) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805813389) (lf 105563719991326) (lf 10805813389) (lf 10805813389)) (node (lf 103916265447589) (lf 1026930677746794540) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202833862871) (lf 1153049056546455603) (lf 140202833862871) (lf 140202833862871)) (lf 1153058410315284664)) (node (node (lf 1008911880453079192) (lf 138551351017536) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723570860085) (lf 9372062987713613070400) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257891) (lf 90169349013516) (lf 15638257891) (lf 15638257891)) (lf 70926889590897))) (node (node (node (lf 756688309476966532) (lf 3326257) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118009301034107016) (lf 8855274910680699322396) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 141300197630113) (lf 882803942785318926) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 9445777885523826507802) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 16040583343) (lf 7822257249148155150376) (lf 16040583343) (lf 16040583343)) (node (lf 16443416773) (lf 16577331248) (lf 16443416773) (lf 16443416773)) (node (lf 2056437) (lf 130853695766576) (lf 2056437) (lf 2056437))) (node (node (lf 52228882882575) (lf 117659019165736) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515671) (lf 8486511174787770613804) (lf 1515671) (lf 1515671)) (node (lf 17248821471) (lf 6493974564656153624584) (lf 17248821471) (lf 17248821471)) (lf 16846119099)) (node (node (lf 125905424130211) (lf 126458870415456) (lf 125905424130211) (lf 125905424130211)) (node (lf 139101174472891) (lf 9150593984532266614870) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642281) (lf 8560172032700990390284) (lf 66528037642281) (lf 66528037642281)) (lf 141304358904001)))) (node (node (node (node (lf 89070240841860) (lf 3383707) (lf 89070240841860) (lf 89070240841860)) (node (lf 11342766243) (lf 8264916047727113371672) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808193998979228) (lf 9372081028500401651824) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132506789159081) (lf 90169483231246) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 8855464061865049227292) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503908999) (lf 738678307805233184) (lf 15503908999) (lf 15503908999)) (node (lf 1144046262788374758) (lf 8707745996286051516448) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 32437673631771) (lf 94568200896536) (lf 32437673631771) (lf 32437673631771)) (node (lf 11216124835161333678120) (lf 8855464068462118993960) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1549304248285167640) (lf 1044942877702815812) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 8389566517) (lf 8560289157077627813956) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 102266258800686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120639529) (lf 8264979113515059462196) (lf 8120639529) (lf 8120639529)) (node (lf 59930162274341) (lf 103363220307976) (lf 59930162274341) (lf 59930162274341)) (lf 2089087))) (node (node (node (lf 1613957) (lf 3260687) (lf 1613957) (lf 1613957)) (node (lf 57727649128485) (lf 900812294920142876) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325179) (lf 16577003528) (lf 17114325179) (lf 17114325179)) (node (lf 16040943843) (lf 140747018862606) (lf 16040943843) (lf 16040943843))) (node (node (lf 1728659) (lf 3342687) (lf 1728659) (lf 1728659)) (node (lf 130304007577765) (lf 8412471989217083588638) (lf 130304007577765) (lf 130304007577765)) (node (lf 745551) (lf 1112516662047604768) (lf 745551) (lf 745551)) (node (lf 111225898279995991999184944) (lf 103365099356196) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 1080969475564863656) (lf 9150395803058917769260) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53332690001951) (lf 15972884590) (lf 53332690001951) (lf 53332690001951)) (node (lf 2040055) (lf 8707908159957497610334) (lf 2040055) (lf 2040055))) (node (node (lf 106113677910173) (lf 123157785346106) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559963) (lf 9298194943326812946490) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497435301) (lf 9445795890026731372552) (lf 130307497435301) (lf 130307497435301)) (lf 9408965512754617893054))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 9150359765465805717532) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115691323553) (lf 12013633548) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104396091627) (lf 8781442897289941483546) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087250788484) (lf 3285391) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 11142328850567594819598) (lf 6862963506918730334248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 1062939679261089828) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 8781713118765142343716) (lf 16175177905) (lf 16175177905))) (node (node (lf 846764701413228684) (lf 123155906297886) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058213) (lf 1144024268058640428) (lf 12685058213) (lf 12685058213)) (node (lf 122610245099679) (lf 1112519965682810988) (lf 122610245099679) (lf 122610245099679)) (lf 8389615707)) (node (node (lf 1351843) (lf 15436677222) (lf 1351843) (lf 1351843)) (node (lf 35738221977645) (lf 1080989268317175908) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911015) (lf 6936768482219049484300) (lf 16040911015) (lf 16040911015)) (lf 70926889525313))) (node (node (node (lf 900812294652502150) (lf 3359031) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12550774947) (lf 9298023790048298139676) (lf 12550774947) (lf 12550774947)) (node (lf 9445602264933595480224) (lf 16577052686) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826572574767) (lf 7231862355198526914592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715618958) (lf 7822284270745919422504) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856248672278) (lf 1071955129416925232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 8707908134668730171440) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615247) (lf 131952670539816) (lf 88521357615247) (lf 88521357615247)) (node (lf 1466519) (lf 8486529189186280128556) (lf 1466519) (lf 1466519)) (node (lf 140752589668512) (lf 8560009900915381501960) (lf 140752589668512) (lf 140752589668512)) (lf 70926889492541)) (node (node (lf 95119098552453) (lf 139653010145376) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021037) (lf 9372026976508780085344) (lf 139100906021037) (lf 139100906021037)) (node (lf 13282196226605860044840) (lf 127552744914956) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 141304224686305))))) (node (node (node (node (node (lf 286727) (lf 141303419248833) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 131956831289446) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557073053) (lf 9150621013826612281444) (lf 106115557073053) (lf 106115557073053)) (node (lf 136905372803303) (lf 8707863078881247084556) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (node (lf 128655344124076) (lf 8412670146501176623132) (lf 128655344124076) (lf 128655344124076)) (node (lf 1459212463387459588) (lf 1112519959374577678) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 110621361578709332567638062) (lf 7231916398394055458848) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3825475609) (lf 3539325) (lf 3825475609) (lf 3825475609)) (node (lf 35737416622121) (lf 9298023796645367906344) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 16577429564) (lf 6510272597) (lf 6510272597)) (node (lf 2056403) (lf 122058407919676) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282383) (lf 102266124582956) (lf 105014166282383) (lf 105014166282383)) (node (lf 2023591) (lf 9371981911925203976236) (lf 2023591) (lf 2023591)) (node (lf 15772459235) (lf 90169080578056) (lf 15772459235) (lf 15772459235)) (lf 141304224768237))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 8265105198911463276568) (lf 15503515811) (lf 15503515811)) (node (lf 4228341791) (lf 1112477078017802248) (lf 4228341791) (lf 4228341791)) (node (lf 9150634525732254580904) (lf 96766553096206) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723245044522893318) (lf 3195211) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12685025453) (lf 9150620974244193681436) (lf 12685025453) (lf 12685025453)) (node (lf 15436791942) (lf 882793492458659872) (lf 15436791942) (lf 15436791942)) (node (lf 62129856946281) (lf 140748226822176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85232590957988797898440714) (lf 131951596797976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 132503030849705) (lf 9298194933431208296488) (lf 132503030849705) (lf 132503030849705)) (node (lf 8255168603) (lf 1071964475467087940) (lf 8255168603) (lf 8255168603)) (node (lf 16712114357) (lf 9445795923012080205892) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022470681) (lf 136351119769646) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953526441) (lf 9298023803242437673012) (lf 12953526441) (lf 12953526441)) (node (lf 130307497681093) (lf 8781532959386884407304) (lf 130307497681093) (lf 130307497681093)) (lf 115457138711701987074490430))) (node (node (node (lf 1543626759) (lf 3195163) (lf 1543626759) (lf 1543626759)) (node (lf 89464347826477860678582308) (lf 8855193845887406506012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356162593) (lf 1062947927477813256) (lf 35738356162593) (lf 35738356162593)) (node (lf 1941613) (lf 6493992588950267789338) (lf 1941613) (lf 1941613))) (node (node (lf 12147957907) (lf 3457383) (lf 12147957907) (lf 12147957907)) (node (lf 130303739076749) (lf 8855211861385427648542) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1071955128343183392) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 8191237164420267802660) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1279055281669775386) (lf 138548935098396) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 417811) (lf 7896044227642150830124) (lf 417811) (lf 417811)) (node (lf 105784551419033653416149022) (lf 1044957171353976926) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8121131113)) (node (node (lf 106113677893785) (lf 13423345728) (lf 106113677893785) (lf 106113677893785)) (node (lf 16845856923) (lf 9150593972437638709312) (lf 16845856923) (lf 16845856923)) (node (lf 9003056068993060733092) (lf 7231844329804901122060) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 70927023841345))) (node (node (node (lf 1188972293469052934) (lf 3359023) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128104984289417) (lf 9297942725255005323292) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197728441) (lf 1062947927746248716) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104396091565) (lf 122056126218266) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84023517438318590189256710) (lf 3482023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524477583) (lf 8855211866882985787432) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569875) (lf 1153011673150677028) (lf 14698569875) (lf 14698569875)) (node (lf 9445818464107210014896) (lf 8707709976285125509168) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 52229017165851) (lf 94569274638376) (lf 52229017165851) (lf 52229017165851)) (node (lf 516147) (lf 9371900847131911159852) (lf 516147) (lf 516147)) (node (lf 1144037465621479582) (lf 76974940848136) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 16980599019)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810925) (lf 1117024662405972080) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273498665) (lf 8707655913298387664908) (lf 57731273498665) (lf 57731273498665)) (lf 70926084087873)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9482770506746634698944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 138554572243056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 9372026978707803340900) (lf 139100905971885) (lf 139100905971885)) (node (lf 132506789388489) (lf 84671925010446) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887652997285959254020) (lf 3277117) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350181) (lf 8855401011470265925660) (lf 33538393350181) (lf 33538393350181)) (node (lf 125358554284229) (lf 12013748250) (lf 125358554284229) (lf 125358554284229)) (node (lf 140203907735787) (lf 8781442900588476366880) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520954929289) (lf 3441023) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695672361) (lf 1035937876733116456) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272537) (lf 1112519962461585468) (lf 6510272537) (lf 6510272537)) (node (lf 1728691) (lf 140750105870396) (lf 1728691) (lf 1728691))) (node (node (lf 105014032031887) (lf 117659287601196) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362543157) (lf 9372080991117006307372) (lf 4362543157) (lf 4362543157)) (node (lf 1053968771944571042) (lf 7231916385199915925512) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 139104664527037))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 7895918118056491204636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 882780298319126536) (lf 8523341855) (lf 8523341855)) (node (lf 7449976939) (lf 107761669537806) (lf 7449976939) (lf 7449976939))) (node (node (lf 11678113926) (lf 3424597) (lf 11678113926) (lf 11678113926)) (node (lf 11611185293) (lf 9372026939125384740892) (lf 11611185293) (lf 11611185293)) (node (lf 1908937) (lf 10737836064) (lf 1908937) (lf 1908937)) (node (lf 62129856913457) (lf 6936768495413189017636) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (node (lf 132504104607917) (lf 9372062974519473537064) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846151899) (lf 15570108467) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 140752387571806) (lf 16443547861) (lf 16443547861))) (node (node (lf 35736342732825) (lf 105565196386356) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711622825) (lf 8265006138411358617658) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132933) (lf 130851011411976) (lf 130307766132933) (lf 130307766132933)) (lf 141304358756543))) (node (node (node (lf 11208302727) (lf 3178785) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 6862963500321660567580) (lf 128104447402149) (lf 128104447402149)) (node (lf 70922862567457) (lf 806234502648332300) (lf 70922862567457) (lf 70922862567457)) (node (lf 68726792429613) (lf 8560027925209495666714) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295474329) (lf 3195245) (lf 14295474329) (lf 14295474329)) (node (lf 26941189316623) (lf 900825489194090526) (lf 26941189316623) (lf 26941189316623)) (node (lf 16107962568) (lf 882795691481915428) (lf 16107962568) (lf 16107962568)) (node (lf 141303419363505) (lf 129753378816036) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 103914654638235) (lf 95668115193886) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466515) (lf 8265006130714777223212) (lf 1466515) (lf 1466515)) (node (lf 123710025195735) (lf 1062977067421630568) (lf 123710025195735) (lf 123710025195735)) (lf 141303956185273)) (node (node (lf 864779649745649816) (lf 125357211287616) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738222026797) (lf 9298239982621621616704) (lf 35738222026797) (lf 35738222026797)) (node (lf 61029942616163) (lf 6493992581253686394892) (lf 61029942616163) (lf 61029942616163)) (lf 70927023743073))) (node (node (node (lf 92919001325701) (lf 3244337) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 8264979100320919928860) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115288670369) (lf 806234502782550030) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135039063399415980) (lf 140747824168986) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14429659287) (lf 3473779) (lf 14429659287) (lf 14429659287)) (node (lf 11745419407) (lf 900818892795314216) (lf 11745419407) (lf 11745419407)) (node (lf 7852433477) (lf 882803945067020336) (lf 7852433477) (lf 7852433477)) (node (lf 811059) (lf 122057602613296) (lf 811059) (lf 811059))) (node (node (lf 52229017165839) (lf 105564391079976) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515699) (lf 9298122878036193493036) (lf 1515699) (lf 1515699)) (node (lf 8657838175) (lf 78074452492296) (lf 8657838175) (lf 8657838175)) (lf 17114816731)) (node (node (lf 88255274414894044026257412) (lf 123159664394326) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 95509714830349899516968988) (lf 8265105231896812109908) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 66528037642341) (lf 8560136003903971360780) (lf 66528037642341) (lf 66528037642341)) (lf 141304359002305)))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 139654889193596) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401697948) (lf 9150666050922397696102) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108474212521) (lf 8560009904213916385294) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11543879812) (lf 3440961) (lf 11543879812) (lf 11543879812)) (node (lf 59927477755949) (lf 9298167905236374257692) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503909065) (lf 1062947928685772826) (lf 15503909065) (lf 15503909065)) (node (lf 131407411994799) (lf 8781496943784004911136) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 101715631349897) (lf 3342721) (lf 101715631349897) (lf 101715631349897)) (node (lf 91882494649641645491191848) (lf 1144024267790204968) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120868889) (lf 16577495108) (lf 8120868889) (lf 8120868889)) (node (lf 8121131061) (lf 129755526299716) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 136350985551916) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362543129) (lf 1080973873409556526) (lf 4362543129) (lf 4362543129)) (node (lf 59930430971941) (lf 8707655911099364409352) (lf 59930430971941) (lf 59930430971941)) (lf 1153060609606910140))) (node (node (node (lf 11074117765) (lf 3162383) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 6346436651858344083484) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114341567) (lf 9127223304) (lf 17114341567) (lf 17114341567)) (node (lf 15906726115) (lf 127552879132686) (lf 15906726115) (lf 15906726115))) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (node (lf 15906218125) (lf 6346436652957855711262) (lf 15906218125) (lf 15906218125)) (node (lf 13490495625) (lf 1044923081459916832) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186161) (lf 8707655926492527198244) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 981886983952629915) (lf 13423050780) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1080961229026328744) (lf 6862999537914772619308) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1126021967331868826) (lf 16577822828) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1040503) (lf 130857722298476) (lf 1040503) (lf 1040503))) (node (node (lf 10625756967207516225564) (lf 139650057355316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 94905178124558541550665754) (lf 9150539925943575281722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474179749) (lf 8781695088973470040072) (lf 128108474179749) (lf 128108474179749)) (lf 9445881521099734106302))) (node (node (node (lf 1171591) (lf 3293473) (lf 1171591) (lf 1171591)) (node (lf 101716705222821) (lf 8264916049926136627228) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421873) (lf 882803942651101196) (lf 106115691421873) (lf 106115691421873)) (node (lf 13429788191944845590572) (lf 96767358402586) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 810733705035399300) (lf 3162479) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 61026184060943) (lf 9298194927933650157598) (lf 61026184060943) (lf 61026184060943)) (node (lf 16107962568) (lf 12013830180) (lf 16107962568) (lf 16107962568)) (node (lf 132507057856689) (lf 8781650068370359042084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12684894365) (lf 13423067166) (lf 12684894365) (lf 12684894365)) (node (lf 12685090997) (lf 1035937877001551916) (lf 12685090997) (lf 12685090997)) (node (lf 123710025162911) (lf 1153049059969204328) (lf 123710025162911) (lf 123710025162911)) (lf 1121531563521933496)) (node (node (lf 1008911880453062808) (lf 139650862661696) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 33539064438813) (lf 1080987069293920352) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040927463) (lf 8560027917512914272268) (lf 16040927463) (lf 16040927463)) (lf 70926889590881))) (node (node (node (lf 900803497552822404) (lf 3375413) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468579) (lf 9150422815860589019164) (lf 11745468579) (lf 11745468579)) (node (lf 7121298999747529801888) (lf 9529876494) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856929839) (lf 8781713113267584204826) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14429708439) (lf 3424633) (lf 14429708439) (lf 14429708439)) (node (lf 16040452239) (lf 8412553059507934543912) (lf 16040452239) (lf 16040452239)) (node (lf 134154714497220) (lf 999897535378866224) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007267) (lf 140749300564016) (lf 2007267) (lf 2007267))) (node (node (lf 52231030431759) (lf 123156577386536) (lf 52231030431759) (lf 52231030431759)) (node (lf 2023609) (lf 9150593961442522431532) (lf 2023609) (lf 2023609)) (node (lf 15101321377) (lf 6936696422425988169736) (lf 15101321377) (lf 15101321377)) (lf 2072701)) (node (node (lf 99517413499043) (lf 131956428636256) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 9150612004428334268512) (lf 103916399665325) (lf 103916399665325)) (node (lf 13282196226605860044900) (lf 8707745985290935238668) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 141304358772929)))) (node (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 9150359763266782461976) (lf 11745435815) (lf 11745435815)) (node (lf 1564735) (lf 2023475) (lf 1564735) (lf 1564735)) (node (lf 136904835670185) (lf 8560027918612425900046) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961448981879698046982) (lf 3227973) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 9150611967044938924060) (lf 59926403915789) (lf 59926403915789)) (node (lf 15436792008) (lf 806241101060374560) (lf 15436792008) (lf 15436792008)) (node (lf 1080995317913796782) (lf 122056528871456) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 50029859676187) (lf 98966247473176) (lf 50029859676187) (lf 50029859676187)) (node (lf 11216124835161333661736) (lf 9150611973642008690728) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956272664) (lf 1044942873676283972) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 7852564565) (lf 8707908145663846449220) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104910) (lf 105564793733166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526453) (lf 8855274923874838855732) (lf 12953526453) (lf 12953526453)) (node (lf 107598678076773038304280612) (lf 107761266884616) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023726687))) (node (node (node (lf 13221798021) (lf 3293455) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 7822176177757792567324) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819226783) (lf 999873890375589896) (lf 12819226783) (lf 12819226783)) (node (lf 16846282987) (lf 8707908115977032499214) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511117) (lf 900814494077648926) (lf 103915728511117) (lf 103915728511117)) (node (lf 876623) (lf 1062937480237834272) (lf 876623) (lf 876623)) (node (lf 13577380161132323242032) (lf 8560136017098110894116) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 18143888236557) (lf 125354795368476) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 69825498701855) (lf 16577839214) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089207) (lf 9445777922907221852254) (lf 2089207) (lf 2089207))) (node (node (lf 123705863954589) (lf 131953878499386) (lf 123705863954589) (lf 123705863954589)) (node (lf 12685107355) (lf 9298239979323086733370) (lf 12685107355) (lf 12685107355)) (node (lf 134705543946405) (lf 78074720927756) (lf 134705543946405) (lf 134705543946405)) (lf 2105473))) (node (node (node (lf 9740061028098481635332) (lf 3309861) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128105521160357) (lf 9297933718055750565916) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197744817) (lf 9396215820) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057873069) (lf 103364428267546) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087519223940) (lf 3309935) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 11879702695) (lf 7822194198753371848744) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1062947929356861476) (lf 14698586323) (lf 14698586323)) (node (lf 17248952553) (lf 9445795905419894161444) (lf 17248952553) (lf 17248952553))) (node (node (lf 1302559) (lf 131951999451166) (lf 1302559) (lf 1302559)) (node (lf 134702859460773) (lf 7896161321232462676012) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202699612319) (lf 1153051258992459884) (lf 140202699612319) (lf 140202699612319)) (lf 8389615675)) (node (node (lf 15235063971) (lf 16107765872) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311925) (lf 1117018065336205412) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076870068535266394278) (lf 7231916387398939181068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 70926889394241))) (node (node (node (lf 900812294652502148) (lf 3408183) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15772115117) (lf 1026930676673052700) (lf 15772115117) (lf 15772115117)) (node (lf 9445602264933327044768) (lf 1044933529370951694) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438291503) (lf 90170691190816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619768329) (lf 3375485) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 7896071247040891846696) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 1112519961656279088) (lf 14967038163) (lf 14967038163)) (node (lf 2023651) (lf 8781695110963702595632) (lf 2023651) (lf 2023651))) (node (node (lf 105014166282395) (lf 136350717116456) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564839) (lf 9150611975841031946284) (lf 1564839) (lf 1564839)) (node (lf 1859683) (lf 8707583853505326350344) (lf 1859683) (lf 1859683)) (lf 14020102025499227619436)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 9298276029010826690656) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860028456) (lf 129751768203276) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 141304224686273))))))
set_option maxRecDepth 524288 in
private def p32653 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42fe13f84c4a17b077414448c591f2231285dc641050d21d64498874a173074c0e883a908f142de1ac8208a16b137438850b384ba045403a503b8c8240ea475c8eb0de142c601a81510176037a857c0190419417e00c8208919f233c47e905ea15b164432950ab91ba2092854c0290b2a2062853c9d1099a271a852c2452147041403348238322413a034c8f11046019e034800100cd425625a9094a1430e0423b4fbf81d63efa84fc03d0929427636484ce916323e4458507990ea41e47c9509b83ba083a84cc6430989425e32286430e21425636f84cea1270064141509185ee4172847c13d1f9921664498858a11b131431ec63f0c7a1c42845c44b036d422631f84c4a10f078c14550858f561a82841c7210f31418e01b9062a1030774141507f8ae204140dd507d83ba08220a6c14d0129223647e888ca0f70ea423b50799126235283bc57b202d41d60888076a0e7111418d50718ae206da837c2af1f7541b601b81dd20b141ae298813aa0d315d426a5067809602ba447c8dd111d20d64498834a0cb00640575063855e026a830c8dd10a9417e436831aa07b1904145903d050d417632086a0a0b719042625059855e082282bc2f720ab190450d5053809602b2828c6410515413e05d904d8a6204d2825c021011515ae3a1873f0ad541263a1873f0ac5411e0ee801ca08b0dec38685de8bf300942cc82410bf21222821c81b11412116044882b105a23ec47e88451042048c0028062a0830bb4057503f8042018a81ec1dd059540ee0ee828aa07308f47d05037855a40d60ee820ca06740b4045503188c211cc1c5502f869e0d3400e502d982e1952815c23b03d53e7e01082451f3d40a62eb84ab0945409e07e81b100f608c418f502585ee02ba439c8bb10e5408e134811500f540860c181870715407e60b865291a722ec469501d875a04622b2c4c30ac91a3e34784c4a03703cc2824fd58e7e10f47ea47b98e7e1ee280cc75b0e6e1f0c33e87a2a02f1b3426a501580c220de41b88fb103d22b645684c0a02710dc23c461f8e7a187a808c043011620bc0318fe991e2208a3acc73d0eb124267f48908a01f20e4806c8fd119d3dce39e8f729faf3f5c1a9500b87623dca1dbc343023a0eda804c343076d401e1ba8371033140164858908a00714a40b98122a0030e0423f4fff9ff2022a44ec8fd11393ff67a3882a9ff7120c7d4c0291ff6022230fc61f1f513fee2438ff9906a224c4514ff7870a066243dc8f910f5221648588849fbf18447ef4ff58b421c420cfc19f06a53fce39e86150ea53fc639486630f213fbe38387949fdb110434f48798e5221e27abc24706da3d5c430435386820d4a7f5c73f0eca1ed27f4c90b11e53f9e333879691ef23e447b4fe58e521e5243cc6630f25067e43c88f48337066c1c0819e9fc706d47f0c82d11fa21427efc7290cc6170438287909fbb1cb43ca4fdb9cd237f409f8ea09fb316142e048c791ce231a474c73d0e4e0e943a9481d903a23a43784fd7912a21e648188789fab1dc43dc487d903a21f41b648e591ce23927e9c70907150d8e1a4836296131094582c75f076b0d0c1da4aff8eca1eda50fc63b14370774142479b943e144c50d47978f361bd43cb4afd8e8603bc26e850494471cf43918a228b971cac3cc458d8e82089c2c685de8b8b2c1457f850915f912062e286f70b9511f6240837108f92c065848b010f962c125fecbcb17fa1f8c6004fd186e20dfc1384fcf979a30643e38c1a830306047e6c0bb02693f2e01c80949f931cbc2e04fc78fee10dc3dc4fc5875a09ca0aac1551f813f0e0678fc1806a02527dfc3a903820462238c47108be0e2a465cf950b2a17e645085f91037206c4654fbd858e3eee01b80969f733e4c7dbcf951f6b23447d9c8f1113d3ec61d587589f5f00e42494fad8e7a3ea27d5c039012d3ea61d7875894571bd438384f694530aec04b4a2581de046213ac3ad069e03a4111426f84de0dcc13a4a23875e1d5a283ca23144a28a42838a2a944f0ec43ac4a239442289c2848a22944314342898a209f4f08ac2c285de9f4b1c8c3a84fa381ee158422185050e0e1ee27d0c02705223e7e0458f9d86323e6e41688fd10d93e6635a8f929f2f0b9434f4f958906165401284889033022c4178819113e12227c9c5950ca53e46241859d005612227c7c4df0e213e36011824100c53e2e31d84c49f1318d42624f87856e19b27c2c6dd09a93e0e450885f9176217a7c0c52d0e210ef61de817f02653dfe36286350cd93df616b80a29ef714c42624b2b804e2cac0454f798d92134a045c08101153dde00a8f6a9eeb1b543364f738e421d527b8c0151edf0adc04b40a38106028a7b6c02b047a16640f64f6b8552025a7b4c2e3015d3d9e00c80151ecb099c03c4f63875e09aa7b0c07900ee3d7e1d6826c9ebb0ea423f4f5b920623aa7acc6ab0ca53d5e485887c9eab096403c4f538bae128a7a8c01509253d3e13080789e9b1b142694f4b90563d2647d8836821f043c1c54f4791f6211260bc8d3117620ca595c1ed105e2176478885c81971c6c3c140c5818a032c00e42238e82088c1c54b25887a1dc41e441f583ea080c00e45e38bc6305c2f88b248bc7178c2f38b2a9e8b178c5f34f438446177a132c0ef0a09094e1328253071507f61c783cd08a507c60f881fd0039) (ReplayFast.packedGroup 6 0x475e31c91d58c6e1c42454c7491151474e7ff918aa3a3035c06c873306c5473e0889134a31322748c451cd83c6171a8e5c6390989472617b828aa38f1c2c28251c58a6a0f1c09c51c389923d128e0c1e700c546fe155866ca37b00f424951bba29a20dc02f51b9874a1d528dbc26f12e146d62659183014546ce2de90ea81c307ac1a880db81c2004c06d51b1856208328d7c2910476412c8d6d0f7207d46ae0108241231644ac81f51a98cc21312461c5330e2122de17b8a1e8b3f230c45b859ea32b18d415e9194a2fb18ec155917ca34f18ec3365179806645e28d2c25100e91e2e3c58710a347138c2ad8504a343010c031519f8022124a8cec7650f79466e21e87710f793fd62d68ff4918f1abc7cf48c18b0a177a441c59f1182220a1b6c8c706d9466605680530715465e26e8504a32b1b1c33651938dae171a8a6c4cb2299464631a86c10cd9463e1228063231b44ac243410f822e043a8c5c599091146262c88488a30f1b5c2d8866ca30b033c2485183859a287a8c0c43921a545fe3958794a2fb1b5c2d7866c857700dc15d8092a2f7194c4688fb3091145e6256917780a201da8bac7ab0ac545ce3ba83c8a2e30e2c8b7c0f101ea00728b6cf49014145ae39785c8a2d31c2c2e4510b8552442a8b3c5d7093d459640a881f00c5458e24891618e5e170a8afc051003945768568492a2b7008c11d8062a2b344ac24451578906167488651559eae01d28a9c2a9012545461548faaa29f00d4049514d80863df28a5c4c30d39452645f88c2a28f052c7e6514580ae0b34059514383b600728a0c14b225944fe27987108f531ea41da89139116244a485c14b121544f62d585bf0e2144b601d912ca277237c3425139806601442568078a26b00c489a51378462018a89ac25900e9445622e9114a1bb008404450a98222437282cc029090d41162eb869ea047010c05050038532412a7fdc10b02260e2a7d4c04300c13d1602180a29443015c812491580ae02ca485c0bb01b1240e29184c091af05cc46b8901800a028247ec62f05ae1a1a128c25104c60e2a47dc057015923e6021882b1e92028a478c05122410e6e010839a91df00dc82c48ed81023ea2475c4832151239e0408ffa9033120c40c48dd805e408a46bc085200522be28c8a208ba71ce42e945d18e721742243c483090d122e241848a8913120c24443b986860ee227ec73b09f91d2e39a874a8f4b1cdc3d247a78e6e1e9a3d4c7370f511e8e39b87a2825302140944121810a0482093c085024d04960428124913317947a24123810a048a052c0830149027e041809e814f020c05340a1810602820fec42103f902260408088811b0204046408f8102023a445c8991115212e44c884a8de323e4378484391f2210a449c8f9115d21064498840898323f4260485b91fa216a460c8e7118122fe48188ea9177240c48048b7920622fa443c903110d219648188649093240c42448679216219a45ac8bb1229224645d889081cf237407348b391ba22d2007c8f1001d22ae47888b290ff23ec43f481591f62052453c8fb11ad229647d88b68de323b4378488391de1bc2260c8a70981220645584c090ff2294260436d91060db2421c88106d9205e43f836c81cf210c073400f902e003a40ac815001d406e0198492a0171cf48055019885a4062272c4e520352bfe39f8afe9fe70ebc7f94fc78e7e3f1a7d1c73f1f45289e39e8a269f4b1cf47d24fb18e7a3ec27d3c7411f4d1ed639f87b48f7b1cfc3de47b78e7e1eda3abc73d0ead1d4e39e87528ea31cf43a847bb8e7e1eea3aac73d0ea93d0e3a08f428bbf1d042ef42658e860992282c7430a09288e3819044943f0ac450f46158c2a288a899c0571ed144c6343854911b7236c45cc8dd117109f600d827d027144be1528a1aa25b0e2c089835901ad44ae44e8820a2530a94106512784b6083286dc08b105b20b447e90da91531e7c60d489f913e23c441d88a90142047c26051258e922832891c2e1078a421a890c031208d447e1528208a23b162400e511b85ce0e2a46fc8bb11bd44662d185b30e21445e3cf8686a22b11bc7ab51138076083240cc029053e167440c51118ed60a22887c083104220e403080a101fa057c0e84f57809a013c1c5439ba07e01841cd8f56a21b12247da8652812b00b404a4829912620a203fc26700fb01f4008807ea217190417282849eb70db43788f5b10fd084e12f838a8417084c00a820a85f3015417c80aea213137c29b510783160e2a882c0291031440e1cf80dc84d309a41c55083901e420c40850ab8076426a423c8fd108d21568558854a203006c06e50878c86421a87fc05505de02ca87ecded21f73a4c09f8e5ea1f3091403350f7904243d647e882ca1e711444e350f19a0a341c1c550ef83fe09ba876d0a7139943ae01f8492964b0d2c59250e99bf6050c73350e78ede1ee2872c021048a022c598cf9b063d21160108844965b2cb458c87cb1661438e7cd831aa1c30bcc1c550df809643760178074a1b7208403050cd886a43340d043c9869610ec1e450d7a1ae05140a08dc0a1b30bdc05950d79b92050c72150178aea405a86ac9d7139a1f2c4e950d386960f22868c2f7219f190414250cd86ea11da865c77d1c7943261a880dca18f41840d950c588960c6a861c82d11fa2084860c10500c1)) (q (ReplayFast.packedGroup 6 0x4cde0af9144a357010c8d5533583ba0efc14453338532022a998c451261d4cbe05681d500a60154818532d91a61942995c4dd265303dc28253278c023e9a992c4a909214c8e2ba86d9099d06260c488faa64302247fe8124a63f1e34339531d88c6095c19e531b91f6155c4ec520f80b2483a98cc6e30c554c5e0a188d6a20300ec880821096c32ddc28b8b60a62b07741085313a1360b2a988c02524094c3e2b981baa61b04fc95b530b80ae128223dc3a908f54c261c0837102314c1e0f381e907dd24ee4a289390a1224ea86dc04321b54c16258930380a201e2980c9450a2624f297fc03b01ba4bf600d820ea5f7187413752f98066125297bc069105d4bd60b99022a5e708c403352e7855e025a71fc72b0f2138ce7198e1b1c3e16547104e339c6616642ce8e3e9c6738cc2cb8e308a0f14142834df1a27a2f9601f8494961f2f9458985e9161d2d6e15e929496a3010c8b6806296872d645aa85ef16b52cfe9738df096733b046f34b37966e2d4459f83cd16952cde59b8b4307aa2ce259bc3d107be2cda86dc02121b54bc623681d281d303b4074801ca5df3d5c00e52ed8052022a80ac043202a028a975cc6f008630a2974c2f105ea0e2a973c2991d81235e7a38f490992235a972c59509114b8e3619294a5c31644900c02924014b7e079801ca5bb14142534ee78bb6129a2fcc4830bf12fce5f98ddc9d5f0a8414f8eae9d833b04773829b1d6d3b0614a82911d8137c696a8df11c130a3c6ec450d9322263c28689969baf375c2ce8e08a5b7010c04f52d98eb64a743c188bb12194b5e1b78756a5ab0a6414982971ba14b4e26186c30cd5493638b924c954b17b455252d1910a23fa5f2c5f50bd62f927ffc0291ffe121a8c7c7410e7e1a725fac14301192fce14e8dce97e301642514bef8076035a457c0b901ad1446012918e8a1f16542cb8cd08a0f141c28888af0a1e142c5f948af97e214545fa45118a2e22bc2888beea27700ec06d80d9069244ea967c4910b914b3696692cf17ba17cc5f352cf8be217d45ef52cd96222c4c2f78b0c92031b34267486785321aac32a42db9202048a123c24705b6219c43052cb863621b443590f51e92022c000809ea4830b5c92052c9827e0a6404640f581ea03ac03b52c78f3e1522962c3ad04e140b6816808ea5870adc8e8c63b0511469625884d088df0444017845d08d211bc8e88f5701724692960c17d01594afe01080431e8a028481f80610856038c180821707354af608a835701ad4aee419883f0116000405052b980360a2295bc02901114ad605d83bf02714ace3dd87b506e21bd43aa52b18d264abe11585de9f8f15547e3870704c94ab600e902f044a0e2a3b4c7670ed21312955c3b102314aa6008801904214a9e25980511ea549ee013859724f544162419104a54b190489752a38ec64022950c43121a54a7e02b80aea53b1d6c3d1529b8e5a1dac86983710872287c1b1468f8d1e1eda94cc12b07914a5e94b8b13161e17945865297a52e17cc2f68bdaa52f2f942f38bdea52b18d433752938eca1ee2247c4af091e124430092658022128a432c6d5099d218e04181730a52499405042a3848e0a8c4328862a24f00fc0ee85b7224d4a46013928f853e022a595c59716554a3622187bc945300dc51445658aca158c22187b6a497492c7e6528b898619b289fc4f5227d4a2629881511f9945b68b6881e8303052c0c052878e7a188a8eac6730cda1d9c8ea5285801e20ba941c47506794a060b180a0a4ff4034329527d804249ee3299279982e022a93bd1df0e2149d60d4831aa4e70c6405292719e9221aa937c585094549b62ec838aa4d73d24052510d8906165435a910ca4d314c40d052678c6a1a82932c841115949463989250a39319048e4513b81720e2a440d13b1101498e0038062a4c31ad47dc525f8ed6434a7b6c02b1ed93e0e7c181eca4bb08c419b525b9052018a92cc1950159495e2c28710a48714bc92152558a5e14b49225253805616742455251840a0d8a90cc105243147ae25c91eaa49f0b5c0524f7d89963df2926c3930e953db68c58f831ed91dc62758486887b1dc421e87b6a49710ec09c524990aa06d2923c5350a6649162d385b90e21490e32284c4a483058c26580a5247f1a1446f883ea47b058c81152198086486291dc59d1eb148e6291887ea46f20d404752358716045486f4f598c5e3d62919c04b1ed109a612a8268a23702b488d80aea463476c04751b183ba46c2870c2ef21c148be0ca81970715446e21f911aa45b0b34057522b817604e2914c82121ea4372913c0bd09fe13a2912c1f90039488e02980550715441e0c79106a443475c262521f8086430a90ec1151ead486e31e8f7aa43305bc2b89217a41a48560da9213a0c220f2908c81f1e924832907c05b07154836264816f0141482e0508f4b011119ee317867b0ca544a60ee9128a41318d47bd520787460462902c1051f51480e01485952403476c04451ff8c823dea8fec2850512087c8fdc43905f947e62d78faea3ef175c31251f5856e026a8f9c83700c547c6148808aa3df18b414551ed83c6163a8dcc727237147ae2d7901aa3d300bc03b51e7874e09b28f2c2df0509478e2648173014947860f9801ca3bf035c39980d8a3a700a414891d2a3bb022c8edcff90911476641c90f50115) (ReplayFast.packedGroup 6 0xa42418083068e0d146788c37008650a440a8d391056207c36091f119aa018c2d8933f04624d2c33942a38bc20bfc06080c30796191c014848301060d941a38369068a30dc02188151056207c44d904b0912018c8e082a281833ff48c380c3056a18ec04e833f183e33c46978051287633540188a1f03ba4cfc478939d077603049d2936a818318ec99f83c103ba287c15a92e901e60304773934d0e220d7c108543b8b3250ce014943a9ffb51147fe8caf096650caa22d18701860ad431d809d191a0efc9a18289044a4a9c17e843f02a64f4aa19c05120e946d650a89d70fb2285a8c3c2ff28914596234833c9ffb0d1c1a1813f1ff905ee021824522c9030e0618d03288a00a42418083068e0d146468cf1052a022c419882b112220549de8041008632bc61b84b1090a02740bd40c38186461c007c0290906020c1a38345186e34bc02191ab001e335441d91b481870aac0614f5580a212c47aa40c3a30e340ca228c8d1a5e307c19f943319aa0964018863b11e2077499f80c3041a0f1c9a654338b3250ca8c3c2ab230d51462579340a30f340ca2780290906020c1a38345186e010c40a882b01160a6c8c38cd4a86700a414d94330115513e25d9340a89b03ac0d05445a88a050c681544b8aee3e12a24d43719e1511e25884d2a88b0d1c1a192b710563d1c09385231f153ff60b192b71ffa0482a21c4510635510621982fca87f0e7c23f543d8d561a12a1dd1f1052250ce419885f286550e631d866ea36b46d49528d38a36b010c8da543789624f9a95cc3bf257204caa1ac677014505ee0178181029604449ba817f02f641d40d043bd81760ef4234814b256a0efc15384c327a60a24209828702f6006400a8357255950a60418347068a010c8a69373801e20ea280c0ef0a024dca9dec29528514a161a3834500524a1495b4fed9fda1a729dcc031277901fe25d807f0dc6099c9dc84d68c0b16143028f42a72702ec9c9535980764d62a19c3450682009c0f754318db219baa17c039013550b625b901aa6d34da403c860b27d540ae1a28341205550a61a18341028a50a2a15c7f9201550a622583eaa4770a4c91d43bd829e0ef2a13c2a707760b8414154258c760eec143542380a212c483ac02f20e93d560188f54a84312ec269541f806209840ee85b10419507616b8fa0a753099c25d80512751506e1d88754a83303bc2505417856e4d8aa0ac59912f1504e44d88a31e9220a495f54118daa1352a07c043221d5036063801ca817010c90654098b22444aa03c2bd230f18ec8c354058e521dac3ca45258a4a1e0e40e88ff0f05500e14c88eaa7074e0c417521180864844860525b848a496c7ca540189523eba9ffc7250ea14ff6137897c9ef312d47bc53fb896a134a9fbc4b527ed4976166925ca7f319043658f96a7ef16dc87553f58da2134a9f9c5590f7106062988180a7e312d443245af896a16bc24953ef8ed21e529f6c63b05094fae25484d2a7d300f499253e78dba134a9f2c033095a12429f1c4a9099d45ce09891729f073e0c24453e1817604ea9efc4c90141496e92d88a2a7bb18bc3538652a7b71b4425b84d2a7b312d48de53d78522023a90bc16f242d03d6025905301ea419a9eac1c108f5244e2148763076a244c3d153d3817604ca9e8c14b021605ec9ba514380b6450a9e7c57b09a91a6634c84c4a54b0b9495253cd8ebe1e0a87ed0d721f94f2e1ce874aa793221458253c7910a21da9e2c7130bea1d2a1a9c71d06a5186e30d8faca7870e7c9e0c72d06c54efe3fd83ab1ee54ef612c820ca7771c843a853b9839a0cf23ddc4410f751e963ad87a4a51f22ec47a4ff980524a3c7fc9252a76f110494952298ec61e925adc021008648a403146c78d8e2d6a9dac4af1ea54ec639393b0a75b4eb409153b3808e012442153b1874a1d5a9d7c3a50e4e0d8a447c88f10614eb625e80a08db71b6c809c78d0cdd1fc61d587f1202503d621f807700f203d408a821f07154eae26192b4a75300bc03c53a7863e3e6c04653a584560bf29d1ca271f5a01f245ec84111794e861d6838aa73f101c23e5271814a49c418d400382c604fc052883921ea211c044800302414e76018835504ba08221cac319072a0c6a9cdc02723e147ce8f9914ca7330d741055397871643841dd8282a72b08ec148831ea45b015c9165393877e04ca95ac15325694e4602b801ca71f05447e0538d82a2026a9c5d14d05ae4e2297ac4c925e94e269388318a70b00dc9c2538782b63f0204bc0370586025a9c2c2c301354e0e7f490a2a70315dc268537f8ffe075a9bec5e512fd4dee1e28282a6f303f40dd516da2da01829bbc11100f94dd605d91470a664dce8ef84f701b142be00890aea6e300642c684a285530aa49b0536f806244a27b5c02d1ed54db62e6936b89624da602884a2a6cf13344fc53658e9227829b1c02d012d4d8601a8096a6bf04ec00d8282a6bb3e740464005800a048a9adc0bf02f604d29acc35d04114d5e1568a1aa6ab054c411535382ae11b420e5351849a076c104534f858a18ec99a534d8b7616a4388534b87f2082a898c0ad015e057c1669130a69306fc47d5347843216042e9534582de2d429a1c3bf050d4d0636a84d2a67f0ac485e533d8c5e18cc44151918b620b1c8c842c98592026299dc02d0566025a99cc145011d))) (q (q (ReplayFast.packedGroup 6 0xae49cc5279805249e2071c4cb008620ac4178f491fd2028405180e300c149e693c8f92a9ab075c07581d2a9a71b949e754d18c5e1a9c7dc54bd8572340a3d6c6e10bae52f45f887ad04a5533e1668334a97b1b84a5e54cd8af6135aa65c25b220a53262c894c783ba0a9488954c5a8ae3672a61c2b9067953061cd87290c5552a644e94a8a97f515c71654bd8bae3d4c3148bf100b61d3c1c587ad85d610ae3d686a2873718ac31485850b910b660af82cd25b5038e071842b05b20e6a9fcc5d727f152ee11492aca97312bc26b54b78e6e1ce434054b5805e03d2a59c8b700ae00bc81780f4a6a70d749a94f4f80963d3aa58c8191b01038600380e097b346e45ec52f784764bdc9cd54af84c200c425988f1018e01eaa56c5151ffd13a626184e90c7952ae05c80dea92f525c28254a98912164498a54a78c5e1a9c7c952e580524b92a41c0b92905510e46a883527354cf60ef801c8c671adca2145278c66149c43f4a9d8be62a727cecf9d266514ae29587828c6318c499e54a58c8a0a12a4cc17d293115363ce854ca9470e7c1c554a18b224412a4fc34b069a41427a7c0311e9d5256a4a814ca93b18bc3bfc4c70efd526e05e84f6a933307c1df814f098604daa4bc4dd01b1525600892c0a92702b400b80d7073e073aa48c35901b5523e3a1873f0ad109a6134810f00f93ed6592903c82f3107413c8416822f00c408b81788caf12247da8656a91b02e400e548b80362fba931c0251f221674149823b11463e0c4149262a913201c23e548782ce14a42a454858bba129aa41c0bb033917f628b85fca903228c41490a2944b030c06f80d907462892a3fc1df0b1d51f611890a2a8f718bc32a5035806e0abc81a5479841e006c06f522b81be006c10845d182a248aa2cfc5810b3e1742a3bc35925fd51d644e84890b22514a1aac1dd055a0d5410854738f32202a9d5d3ab183d519e31786ab28cd51c62258141288a14540d9545b822a516aa37c8a111a61962a36c70b0b8151ae2ce85951d0151a62ce9454817f02fc00e546780561674149917aa8cb0d241a6820ea8c70d241a686fb0e1a17041075461805e043405c80d8a29313b48a4545f81722fbaa24c25d049a0e2a859c153027106560ca90b328915176075838aa8b70d645f750c5852e4312a2bc1dd28ad516600e80b921c1515e1569358a0af0ab482b54558c5e45eaa24d33f033949b609e908a91bb12cc46e926d09450656018804b032a5122859c031009642cc88350b78062097485b5337a66e0c6aa29c2ad26295126859838aa88b0504845543b85f62452a19c0c300394f869f08658a8530774a144213849e084aa14c3bf055a0a0a9f0c31f27ab403443653c5910e205a9a9c0bb02a62fba3bfc0850efd4d1e29893e0a5e716741498652a4b3030c4785225886a11da8dfc145036d446e0258031205d44061039224a1f70d241a68210a1bf157425350d7895e177a815c08721ae43ea6a0c9ff140217a45014d2f80a64962681c35d02ae3236234841c936f130c33749b380aa446a45bc7410e86015c253488f9e1a050c736484d8222437a40ac63b237d1dfe294887e8dd70d74880820b01fa4bca280c20b25520c9c05743ed869e0d2c09c436b8c7619aa1b3c00f05620d9c007828d0052022c419885f19aa40aca1d836a801f003c9e2434183ba04820bcc25d00e9003e9ea81790682003c678434187da164490083ed27aa05e46788591286633542dd85010bc218ec1a0813d06ba22dc37586630f1a26c435c8d408dd70d049a98d41083610744da843108ca13143a9877513661edc3e089b682f305e49ea888e82f30fb42c88179268e32ba0bcc3ed0b224f54678943302f10fb61f6931519a91ba605d815300760d7406f43ed86ce0a449cd943b1066217c815836b9a5e513c61b4367a7aa33c20f5c535118505e69a78cd482430a248c08284801f0694007836b068e1bac1b386e906860d0432380291a060a540458833105622447a381eb191a050c090812707da0fac294844d02f21dfc45d884c83d700a42418081068a0d1c6818295011620ac40a804103d602ec01d9046a57318ec95c50a9803604ca0f5c347068a0d04014848301023354148939b106620ac42f8815205607ac0208c37046242a29dec4c30ce1223e0148d0319e232bc14a93bd111e022a98ac03b06ba4c52a12c03b0421507e3a48520a7ab44cc9e2c00f18ed4f0e1aa820aa6eb1cc41b151998dea1c142e35021a04246629a8c74301ee0e2a943c741250d4d1e9a39200a69704fc9005347827e32329a2c63b05120cfc8e65117898e445a99fc10d21bd4ce6356879f1421140666a85b11a5d03ce07985009f0700ac7c1533582964dd2431c4c910c54af62649344a4f70a7c93d52ab804a430247ec6ab11f93d9625d8f64a057008c81552a38faa4f1294dc02126712fd61508bf49d5f0a647575229805e4af28c5c02b231547c6011918aa3db0ac4a0f51c189763d9a8c3c2b52849449e21a93d49ffb00c49a84ff3885248a2773c5e7268d307e15693348d830a9489344e587f24a6a077c0ef25550da621492a286cb10149e1433f8c764cfa151c039092105ee32191ec81871d0c27240c18e463fca007c0290182030c007848301060d1c1a28cf11a5e05ec61b400f8186030400740c38546030406182b50c76) (ReplayFast.packedGroup 6 0x40c045881900c2393c8998e1e9c9f206408f8e811c2320bc123cfe9262101860148103011620bc7f48fff09d644142c88819023e1b8c12382e3015e02c400b801100820154029903f00c208c407e833b086a4aac7084e2b8692528a708c6e3250e326c881838a848f040c40c82470052022c4178fe9220a16442578e1128fa4c62708c029011620bc25786e30e8a384402084a109f222ac082851f0ada133a708c029011620bc652cfe9255532861729050848f047c17f80291932327470894dd1d09040e1238102920700a49cc835d26b2164400d848917de228c07e88291f51091e150828d0c8e091c48182e303ba0a0c1a5912f0c8652ac7844903848e4a94150828d05fe240c900859119422d6c652823128ae3c42650d3151c55240e1238ca105420a3471b8043005212f41188063104222742448591262a3c22123c28d0dc6096c7a0825b03ba0a3412394092401091e12d8ca105420a3412384bd83ba4a94014803b26b244a42c884891136228c7a488291f52069c81184cb1e19091e12d81dd26b238a2081d13319420a84146881905fe00a40818ebf1c3e240c76c82e50c8252fc1438e4f0766416c09f81630a464c82081cca10542206417f8e131206040c9fc8ec282070bfc650890300860a3440c80291d2e2d6c044882b105e3d247a38fe9241a3ea408182471ca652fc95a82e50a623b5a123d23d02c612f409292db042e10941234e97827e394ca5f82e51da1394e9fc8e5292070a8440c862f194a240c75e4ca58c5e010c40c80290102120c94280892402192c652490389960204241813f19aa336472694fd12064ad2709c8191c393286150828d023e191ca808ca11c2632e4a748e949c271b8c12d8f4099435404150828d1032047c0148ca1197632dc74a8e17254a3aac26594a929f9328608f88190542540412d8ca0994b20cc46f80e3099652da650c03b00524a9489494570b22384c74b8ca1194a122426594129d0b4fe47425501823e206473f46eb85721baaa78c231041553a6171912f0c8652aaa69c7ab20bb0b9482e54c980760d749cc93590036077c7e480dea9570774242803b28a60d74a2b85911f921704125825724021bcc9cb813d2955531ea648488a97f4ad42619342a15f0a9417190af015d528612d94c6a8e71fe48dc546f8f3a43543e687d313f1517e37986fd0e7e51ca9dcc34b069a0a2a9b7c62f0b2a1a9c8bd51cf88ea1b9419c5135829653c280fc62d0ca140463be947a9e830b8c19b411fa266047a712d04b0c5e389276dc5d722ce2fc434e8fed0a0a1c1c3dc4e41899221fa716c5c90c4d38962ce901e9b7301442524db78e0e1e422d2c5a51aa935661fc82889aab17540bd4d0f84b24dba666d46f0911321e07180888caf3114621838a823f3334a7394d3023e195c47592a5190d323612c90af239d321e8828c8703ca0bfc0148591191a3d046aa8d5929ba36e412c94e9239d32362c88c8d0efa3c22646c03b03ba0a94014820d277208c464690111b6d3236a3d88d5106a412c6d54c87a9420ae498a4657823e3334a6980290cae321c2ca84891142234ca5392a51c5a3b6c7204c87a9ce38da32bc11f199a539c01483cb08d20ae40ab835d191a104c3bb940f0b2a195c3178c86823f3334a73828d0542517ca5f9501254a047a16cd1152269047e16c8e252a06117401485950912228c414889d113600ec3238081090a120c021903f240608c408f8d0d1a1e0774104820d06c217043828587024244bc05d93d105be44b208fc0431e9218bc265887f221e028429181c5023e451c72f42d98052165424488a31052226c7128f4905b2540e7aa8d9caa030a84784505f8076044412c905f226952fea698ccd08d20a340ab835d082632343b5864728a61ca43c8545f854238a401494e7199a0a84a07859509122284469828d08d2055c1ae8c8d08261ddc7708c87a54a321a770c62f0d4e1942643c34b06ba055ca5f8c8704ae092c1dd8ee0a81f31fc6408e2b03ba45b6a2b815706ba509c12b824b1dc33feca2f838a9db71acc3be86589c4b04f490142d980863ea481f80fd0462073c16c83329c33010c8b64ccda9a6539c70c8ccd1c4744146c6c59d0b2a3b32666c647090a120414f82a11c463afc78785950d6600a424488a3105222746658ccd2402276c500813d099a1b446c68ec308de132ca078d829c4700a47118489114620a40ab8469053e0a3432384850902276c4e78d8d1c4a1a9419e83390c3e280c3f18edb05ca1a9c7704e258c8e121424089db099a28026c6c9cf03ae27cc07e81111f52289c6c687e51405388e2ca829f1d993866a738647090a38cc8828e1908d200a4323848529ce38cc24488a111a61204a698e229c33191c24294e71c663862711c29f1c3e389435989db139e280426686d113e6388c3ef862f0ca1386640c910505423862a7fc3570715522e1ae948aa9fb208441c92bea9f7096ca2b54f986920d2c209439b8df61d541cd51f7895e47daa7bc4bb26ed53d61528994a9e7052c9e894f1817644b2a45d48b26b153be2bb84d4a9db15dc26b54eb8b3a51bc7c854e9854a42baa3dc6a928f5539e37194e5895e134aa71c591225151562ce86a928a953862ce9104a9bf412c87b8fa8a9bb038c82554c388d2530aa6dc59123b9536639e873f1021535e37f85c0a733)) (q (ReplayFast.packedGroup 6 0xa6c1e5828d00c21b8c1cd802f04ce12ec03f8f65066e0cf4881807d009e013421983a92632337c7ab439b8dc6027c14d806100520bfc1cd8145097a48042c894a10112362c66e8b5b1dba08c48fb439b813e0a6c661839b1889330e371809f053601840a18e39188a096c1468c45007601840148485254a44a42c884891136228c7a4882919c2330c65f8d7f1d5a343e26592be99c300ec85783371e820b7c7358d3729e531160308ece92074b8468744bd80c238841cdc03b04b6538c900409f87363c2425e809f04c712ec9f3409f897a0e6c131809f034f1b74a55409f9c52501c14686dd005218ec40a866f0b22122444d88a31e9220a476c813d1f52027c07e81a7059a387c9f683650036005406b44bd87363112231c4c91c310e6e1318485097a0e6c36e94ab27521b74670439b897a098c1468061090a0e6ca13813d29450e6e13386e30976470419e910326b2115c231846b0736487225ec263097a240c36e94ab090a338609f828d1cd218ec40a8c87877e19bc3c793449207532c25ec2630dc612f41188903190e338437180291fa1240e0308dad04c612f4118825b19723a045ad44bd8dc6098c4818c87097a3386a55813d027e35cc61e8c3901764b6a25ec2630dc652ac014828d0dc618ec40a866f0b22122444d88a31e9220a404f82cd097a0cd2643d4092981240e14680611972321c9cc8591240204f44818dac990f01846d682ff00c2098c3718cb90052120c04080431d024a149008b5b0b22079c6708c8723ee3b72740c1a5051a018409e813f1cd634d469b94c51b5a00a495a8e81105e3fa47d991a10912079c7674e818052022465ec13f1cd532e60308e3884c7098ca738f08988b0184785426380c2121462293a91d020964131815722c9098e740826304b24ea4017828d197232f475486dd0c76205433787290b8e4d140f183bb1eae52341285165851a121408894cb0dba18ec40a866f0e52171c9a2870b07f213dc06d4e81805e4c1270bc4cd03ad3116a738c45027a055c6be8e1716b64804118859103ce4e647404c45a9ce5374a0786dd29ce0a340149165046231146be8fd1a3124682709c4890b222052622c6dd08d253e47e88029102a164424488a310524b1c6228e129fa31b742348339043e3f44138837506ee0eb4a7451658dba0a348b28ea0a81f1b741468e1708d2459419c821f281e11a46408c7f1fa209c47fd837529d3073c0eb83bd0aee068aa6ed4e72997018479854c5a97e0efc05d84c30a6614d429882e127a60a240d0801524ef078c0759276a5b74b6c95a54c18dc652ae9708814a5b7471496d8814a31320848c48814a95312cc25054a3805e04fc7358d351a6e02ec95a94bf077e471491484c30a660b8416f82890716078c0869276a85714c495a5413821a4552a04c28d027a1b5ca04511580ea445419e50c190524302a04c13f1c1e31f463c9321a56a02ec8e2928b25b714cc7fa525d9136228c7a4882924b94b1e01489030462468292ed1a124ba3d1275fc70109ed33766708cdd01c6362a70fc04325b6018c1668231066935de265852902e64b1a030d32111d601846bb8e1f281135dea098e1f1aee3afc0a28e1f00c2509e017805109624dac03b93f5126e16340624ebf90323afaa09ce1f023e3a82a04cd770c8e1214977c2a525dd4c860308d771c3e4c84a04828d0c8e1214977c259006242bc68781dd041242dc39885c10dfe1c142c38121050a02ec17092eea813165432384850902408a990c0611aee387c14f82a11eaa3afa90ec02f00f2487403e5319a15e0cdc19e843308e211ea7a0c2a505c20cda74bc4370d41387e74b80611c3e00c413394e322093a5e0308e1f0062099c14690af0dc612ec8e08f65066e0cf488190b708663d5a70fc06109761b8c7a0806104ce191c2428e1e85d30ba474b4f4180c2099c32384850dc612ec7a0531582a63f326bbc0611aee0a9c258898a9ed315d426b4e1f89ae01f47b48e1ea2071d0439e86289c3f441470f89dea15f0d241a682089d8706440564d7780c235dc76185e10c8e121424080610b2a408a7cbc6411f2d408e25889da9e8301f426b8f411ed350aca604ec380c235dc030829f090a3b3414686470dc612ec133833d08c611ac7618f4193be19344f14ec39ee6530274bc2eb071535de12c9456897b0fd414340619d2e23ac6bb8e9700c212f476c9202897b12f40308c3d1872384a6bbc2a100c2047c6bb811f00c212f46128c271c253a5e0308dab1d2e3b0a76cc1451b393b5e8dc820a9d87532c25e4e9780c236ac25e82a100c2096ca624e53854e52fa25ec0611032361a030c061226612f2709c1dd284e515c12581dd0076515c12b838b241e523225ecf95114620a42f08647090a480c475813d051a0a847098e971ca6010c81f82310979394e7298e289d2f3e54451882911d60a84709811f1c2a3a4c7ca88a31052010c81f823111d60a34901813d0bc2191c24294c89ca751f4a644e139032047c73f93111c25027e0218fa9034e027a727c5751d3d040e2c584c480c3393c03080290206022c4178fe9220a164472980411ed1394e81f8231215d393e08180611c9e394c014808b105e3fa488285910076428c742c2312251394e0148819023e0bfc65d8cb71c2e53749528eaa9c9f018408194ca9c3f19244f140618052) (ReplayFast.packedGroup 6 0x541e159942e878714d41e1526fa85a12b4028926f2a0d54a62259270aa4f14c498a55258bb64582a8ac033203612443979514aa4712c426751f5806a47d2a90cf491ef9547e02884a30c0a01e2a8ec4b72701546e008805b1182124aa8cc66509a5038e4158f4901c5545e31d95158c86170a071d14d01c5544e0c88fef04f202c2a88c6ab2189543e09e8fc0aa1b1b449f550c1804a010c86088a2aa171e3497155098aea2402a83d42d22c24f92a82c8fb09a2155c98555038aa61352a80c6c509a953f692a84c4a9e70adc9b054e98042023aa2cc1dd28b15376919800e8c1b200c3068752a997089c00e54c98c0e1d443ac86f706e6177aa62c60d1f49516ea2d829505223aeaa2dcee305363ac2823c0bb28b63afca6080311eae02ec8234ebf8de63afaa60c70f0df613da5ead4c117aa2f1c3e88c0097ab1f3c3f38bd4a9831f8c3f087c9179552ae01d835d042103b607580ed0159528e3e089d4a94351bc4fe458f8c6e163aa4fc0af087e02b2a46c763076951f62a884c4a867050c14a808ea7bf010c9ef496992fa25bc1858968a84f0d341a582a50505503e02b84a2a8130d2c1a7817d029604ca9e8c6fb0e1e0d241a784f701bd4ee61a683490076083a9ccc241047a30aa9c8c15905914dee1a6834f27214a161bd837925094cfe2cc8cc89ab70b3416b8d5aa5c317a42fa897aa5bb0d2c19f52db869a0d242de820ea58f12ac24952c38c764ee295fc2cd293d4a1631d82fd277149ae1a6834b2391356e1a6834b20a2356a43dc87b121d49a61628414a4bb01bc035801ca4930a348e85237856a47461a6834b23a12e8e1b7837d06920d3c5d15235855e48ae1bd8379069a0d2c14182890c820bf28afc34b069226be4d789b907aa2752835cc49047633927ebc34d06964b0a5cfc3df07a22e7a6a5c039205d325e1a5834f192e41ac6a54baf805a2eba650c34d069632821f6c37906fa0d2c1a7813324d20fb27b2c34d06960aac8e84e81859a41425dcc2591d012ebe1a6834f22bd2eae028922a94fb012c7b241fd879a3f5c0fe4a6994fa0f54534491f820a247a5d1c11901ad2e761a5834917462e745dc83cd17552e761a5834907a20f7c5ce4ba386960d245d18baf07aa2f22915c02f205d475606c83a301bd470602b930b26e250ca859d24900cd0f0e05d83c32165462615090328f5f204c407874f0f5e0e2a8b2c4eb0dd1450615090108b6b162c2ef435b86b616d410551158b1a0832888c0bb02b9443e09f8e62a0bf02f406f502387520462716ce2d105d139627280de9fdf06449a34fd3817642ca7e8d23711a93f2e37184d29ecb00cc8174edd9f9600bc03b80cf05453ab601984b701e92dce2cb8b7c96772cec57081e916e53aae150829f1d753a162cc8f309d0300c48574e2d9f66122a710cdef0282372a5becb7d15c617b45bf4e1f827e39b26aecd5b1aba0e2a70bc6f91fdd384e3878a2325b9331699f923499833304662838a9afb1dac27290d307fe035a681c5570a0932e639e87410de61bfc7164c458dfa3f4a5f1ce15028a38a21f0c35d07c12c3e6bd813f1ae523b65878be717c617b458843e180760f8204fc72f09ee1c2c2e3407f80fe027c65c807f001e01844768c451b59323678581431cd5311601d8029011620bc7d984890b223fa474291a0920749a409c48ed80c200a4045882f1f66462c76748798dca53ba209c4cb1c31092e12b824b071501fe622800f0bc201fc481828d090a04f46be92ee80ff311401d8cb900c201fc2098dac8dd70b849bd4413a402164443c407f851a32e4622807f0826018425ecf0b028a3a8a209c0610052120c2099201011223b42c8882f09d63fa43758dac88270d7401d8061005204f46d692c7104222741f0c489090e1644275922a80ff311401d828d001e178424283e102220964646905f215e01f42c883612402170409e86ff097a01fc70b43e1801e0a3465c8c45082601841f08dad2402164401d88799d0a2d6a1f0c0611b5a01847858043027a00ec1468061005212141f483e107ae050c69a8d371cd64a9405d93d11e6e47142658d030b22122444e925d221e1b9443c84cd13c5340e05d81dd00760834108824b06c245043cc845d078a2eca209c5e1090a055c2348d0306ba5324a7c841304961dac01d84851c3e006c05e82110e5217043c884f70dfe15ec8e78e1301b5387e06b80df0e5613dc3c887010af6473c709cffb087e074a622c061001e32e470985e1090a120462285992045384e6d691ab1d9d362e7f4947c9afb0964a644d0f902a19b2670c05109621282643d2ad04520e2a640c82b02c649aa40ac63b190d1b5e888812088df0aac337439b805e518406f834f0715003ea6e86dd001d0b6616086730f1e4752007c029001e022c4178fb31c25069e19683270509027e01784b1260a262c19684d280ff044416c846e801f1b5c7aa86d7073601fc04f8c81034e0a6c1e581450dba0a340078029067e18ec50f81dd254a20541a5866f05be0b842c8876b0912048444d88a31e9220a46708d7d1976343c7554ce1817600ec24293d11a664502640c6d7073601fc04f83cb051a31fc640833f0c76077436e866f102a33763b5934d024214cc26246d787361b5c04f4cc38dba205236bc29b1d9912f6017811122290e6e03f86d729c901fe0308f31013e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d43d387170bc60cbc194909303c25032173ca930bca17cc1734a93971629741ed8b48951b2b842f98b76946b28d41ec83e9147217cc53b4a35946a0f5c52585f3156128d65de85e715f128c66098c110f8a2fda481c5ed12f11fd648181328e2f089c33f45e38e2e178c6068b1b180d04d6218813507460d8c3798e2b03c20e8c1a4920f281919fe116940c8b3f0154057442d8e32192433f859e85cf291457283e9164d05ee1ce842c826b10c409a817b0746034c23b80cd05760534171c73d04ff1d0c49d417b874610c40ee80cd02f60d24a068f571f7d05ee13f83a3086204d423b81dd054a0b7ca52817b254109fe1d18431026a11dc0ee80fd1c56311495080cd1f9a0a9426185311436503415d832905c601040a684d50ada34b465a921718f905366308d07028a32d209ac13501a20e8c21895b71c563114950814d18c105ee1c3836106923f343ba853305ce50343888205045a05ea09ac1cd0382031c0688135228609fa173c4c3281a08a450d427f886238aca478d2c826b0b9c0e681c10222071c21881dd01fa14e451881352b6e38ac61e802104fe0f7413c80b129be31f213fc295054233d47c28d36826b10c439f8fd5164a1fd48678e2b04f209fc09a940c946310c43a195b71c5528be5178a31151a150c54c4a318a7e14f45494a2f946228bc29d8a3485cf031c06883a30862450c87840ab80aa0b9c0554135802e08b409a85310d3e466a703c5091419378e6f1829505423bea6f1cde3052e381aadbc0d12b6b031c8a150cf88620e7c1a4873f233638ac0f092e9219d56ce8809374ab630e8c1a4838b0443088410e940d81a250323d3c2210f4d2c164438b04ab5f4abc25355ad8aee54f2ad5c5030b1e2372ad4c5752129422624f84a10b0a08b438888c10a6a4222231c16f08c5476601491d92419569e36c8f0a99bb18ec158833f03ba19b466e866ea3b700948ed904aab4b1d447d287210cd5568e0b7924ea1770b9485d4909899a24da3d3c21d003910b633e87c9085a1d2c48487a68edb1db43da55a1843e0bf2399c03f03ba44bc15294a50c8644f46f887110e6608427e8c0291fa2529aacfc63b050d5676011805e82431dd4090557bab363accabd8d86ab37566c778823b1b55566e11e82411b2156662ce85971e29565e5159108ab2b12d47d755939d2a165c73d439987323a6aac8c70b0e0a14daa35c48528d60e6475442eda53e0b9c02b88fb05da2b6e2ab8553094e16d42624acd95b22b3433e8ada980b20142be4b238e161bdc27b4b1b8bd62c7a38bc71716362c742f28b22963717cc2f68c048e2f17d42f485ef16350e661cc8e830b323a721ccc5950b2e39f20fec3990e2e07f224ec0c3093a0072ac7c8e5122107a60f48ecc8593056c164558d86fe0dc4135525b804a496a910d2552441541e0ad9506a33b124424984f32339562e01e84b7285a1244397925509e64882ac4c17d20a5491601e92450925561e01e85aeab0b12bc26848d7827e235c415930cab07059c09f8fe326194a8e9c39548a49b221495144e18c760d0217dc2fb016504e627084df027146769219118a01346845d0c821113a47c25cdc75f0f022dc6968900896d31a6c7d34acb86920e841c54ac5886a07140d04ac3888246721f3c3e707b22e6a0cfc717033e49321eec3dd16d22b142a18b7a87bb0f74561853b15950f7629e853f16e10f3e1e783e307ba2e82ac0c373070a04626eecf0b25aa3abc6ee50698db241a2abfc033095a014403d557d847655ee1228eccaa5b1f34a9651f78d9247daa59c4b129654ae615a92b8a63b0ae498e50d78456435a47ec4cb11f9077e2d481de8c1b0eac306524b8176492aa46c1451a094b6e01f92daa54710a4a46435b84be0d6a756ca7d1d59489e29692269e9f12ec7a75131873a4a8a422c4c7226102160428844aaf31db426255779036209aabad29f281e4c9c2694069848a01a2ab9c26f12cd55c625490eaa8434dac01694210c164c12823c0bb2496411aab7c4f3223155b63a4954d13c155ae26480831e9221fc004920c91bb014446e55698c5e131ca1e458f83260f149a341df83be176c2c747ad89561eb2ab3c70b0b85559614981ecaac71a747f690e6aac31b24a72555f807216baaaec2af26c5556e0089541092124062bd8900aab312a48d9555788a23c3aaaaca2b22fd219e3178866aaa71abc16b9038aaa31b7ca72554f8dba4faa7e5c4b51f9555367d293ff213d552e41b90f8aa93409432082f700321314058917320a14276257909ca49f132c9274e119c224adaaa3c6dd00fd551625894b4a61f1144082930eaa8712dc26850c7a18e20f2993c693264d46368c68fa8aa83127ca9fcbf1232d54f625484d0aa7712eca66c6df299942f615690bcaa730c4c4b34be78e921acc5f35537804e022aa9acfc90e5e1c2c27b55338d2a3b0622087b69d5f3abc76055318032005403c552f85220a647674fcf88720a2260ed1b52a623f3c60e952eaa631f243e887c317a530763f187cd183954be3e487c1179d30763ec8c1caa5b1f043e58bc89c5b0df438785049bb300a47164dd79bb2375a716ce2d011d4e2614f82991d6137662ca85991bb14ac69c480a2994b329441d51c7a616015c25184d311f602bc07b91c72561524e05680b1002208a47fd9493204154ae34b822b0b69) (ReplayFast.packedGroup 6 0x11ec1d18095023114f66b98d670286367223dc135140e0b8c21a8461237204f49e980d308f6256429e895b13e228d63b48fdc93e327ac4f6c5131425256e4ad83db1376144c4e0495b9e1e397c3eb811d138125668dc89bd13f227f42b3852f1fba27ec1ed8a3488f704f49e9895902aa11ea4acc47104ca1be4383879512b226f44ae89fb023a0f6c72f49598a7a14fc50a85438a2627b229ec9590a77144c4b044718a8611c44b2853b12b511ee8748f0688e314f429f89f085c702ac09a80d3074611dc71581c1038e1bcc1b180d127a60b8a22fc0ab026a034c1d1843308ee07040e380d1086638ac37993d306c60b8e9738b1b05c511760e082e7886a067215dc433045238aa13fc8991c55088e0e082e68157117c15d84cd074609fc1b186f3018e034422f834908e22b9415d8329065e0e8c13f83630df2034c9ba909f019a3f040558223026a449c22e811108f60a1cacf84370986159c1328a2f1e7a3c740308e0488bb0e8c13f83630de6031c068834902321174715920f1131295e1ec8a5695cb1b8c15dc3a304fe0d8c37980c701a2117c1a482bb08e311d4238811900da22660f0801c86cb016ca4242bb874609fc0699375213e0d949d780cd1f8202ac22f822305762b944d9889908ba4c2425d8f2329ba382a572c4371133226423d49b3954a1f543e08aae857709fc9d780cd0156251213fc0ab019a0aec8dc89b304fe25124d9c0cd0156034c49c4337818e03441908433066d09fe289827f0156033449e427f857646e41d180ab019a117c0e683e9141201cca0684cd01a2034c0fb81db04fe4c6215dc3a308be11d408c806d03ba5032055c0ab027a04d49e981c1136502ae055813d177a0aec055822315f2117406880c715ca0cdc6858c950286319219bc3a31c5656c4a5d833695cb02ac09a83a306522b945edd08126e92b96194822305762be40e080d3213e02c4572800f1bf90aee37182ba977b03440494b1b98c2341c4eec14319210aee4ee813d08be04d41d18b1b0e624dd40fc86130b6216dc5de83830dfa1cfc5ed87991012449c23d93d30576318468b811f19192f6e22f83a3141250325dec9dd07462c6c9ba81f901560cdc2198e2b177708a4a0649dd815604f409a83a30692096c1b180d10de6024c4ee8252963702ac1a492871636188c9d791132372076c2384b1b963602ae09e8fc107464944111832f1776117423a832b237202ac6308dfd1c561c5c31140ab977604d422e81c1177a044414683a301fa2f6c0a18c911ae638ac01080ab29be383a5edd0f11b3a02ac01094df1c512ef609e93d2977704f44d98fc121f926ce09e813507460d240638fc113ba05344d98e2a96ef200c4744b29828639a222fc3a3165204d422f832f065242041b14b43aa620a0a594c22316523c24371845e9653117c379872d01a20cbc0668093018e04d41d18349148a27747158b2913674f4c0e089b305cd2ca622f872d026a0334068832f0126291487e81cd09a127be52a8a6d07b22a2a22fc4d708be1cc406880cd0e4e1bcc09a834913de18ac19582530126277449b49ef819a03448a98223039a033406381350746046491982e727a62be449b425184a2487222fc3a306c6117c23a91b913de117406380d104462ca41908325168634cc7154b4383b608a4880820c96530e8c1b18135164d27be12d862b0c52081458d454393fa27bc2a1895c964f0a948404b1b95260cda57ccaf91c42370a57ccaf91cc205147224af9828604fc74a4ae59cca3c140a18df4954f3c0c3be8f16954b2ab455887c91569117e22f8aa489d313a43504a9b9e122a6c7504aa587462a9423d8f4106c52a9623d8433026a0e8c1b1832b2101117e1d1836308be096408c445f8746117c3a187411b72046222fc34908be48749034a9b828239a2111c5e12762088a522ca8514d60f6452945eb8bba18d450386a087bb0f742f58a450bd2291a2f5c5f515490f765248aab0bd62a9a173c435146d088e173813504460f7254cc569145e3c1a540ca3d0bda2a02504c06d07d1281e39f84371c55240e3e587d71829088e481822306522a4c50485f50bda281a504d2e112f9240e111890306522a4c50485e2952710cc3a0822b1c5528264818329044617841d18349152625fc50685eb14112a4e3a082e91f4d28de3fa819893bb10d422e93d321f9240e09a82e707bb0f7484043e9839a04621eec22305ce07dc102832f259a178c24d940c84470b9c12c920705ce080419883dd07460d2422e82231a810f76173813507ba0c9419581f305050f76173803b29c60b9a1ebc3d71472292c1ec8a3687af15a487483dd07d20f5c57c4899839a1352173c3a306c61bdc37980cd06ca4ebc9ba85e1026a0d245498e2b08e210dc173828d1132240c85d85de920727744818bbb1536301c6048c0b07ae28d63e08f0e9207240c50149dd946a3c3c4ee85e726f9277650485f3164e1f04594489987460d8c37b93af26ea17841988271153201cc44c8bdf17b617a45ee489991322772173c3a3275e4dd42f082e706620cac138807316852a6682e8f4285cf03340638435026610dc1d183630dee03441b293af26ea178417385df20ba0cbc85d42e788ba17842f1832f01262df41738a990dba3c2c2cb95931ba204fc7244a9994ba179452c4a938746031c06893af26ea)) (q (ReplayFast.packedGroup 6 0x1164087846d026e04d40ed42218156281c035840508024ef420183f1240e07340e0845908da04dc09a8e2b03b71cf43a1847119263534110821c82e311fc0a3c433230d02ae0358405080202ac33983f10652567a08ed10f1d3102ae055806b080a1004339840307e20f2c1d1814716ee076c06980d1018e0d7408e822300aa05c208ec67306fe01bc323957b125a26044b9897f12ee25b44a587150fae109c08e8b9a8603358c6f282411b9d08861108301023a24f43eb89468603270c3eb89bc844325743eb8962843b25144e0811d12c1081e47f8885040e0da450a854313f9081e4e08207137507ce496893f03ce24ba0edc06b080a100433983a306fe01bc8d2417186fe0e1c95680ae828f01ac20084050daa19ca09ad3bd0acd02ae0358401043e08741f8828280df0734403847e80d701ac11083a300d601bcadb93c080df01bc1d180ab00d60dfc23b81c7038211e409a8147275e1fc440193d302e207cc18081db17750c0618083db1cbe04744a7894b0612257a180c96d137e0c244ce41f3815601ac0ed8387026a3b941ed940d057608b435189c5137e267433e8ef482e30e8c055806b06fe11dc09a81c1038e01bc4e181f3074602ac035837f028e4ebc0ed8479100605c44c041f383e604744b14171818e03440358387141e007418482bb1351051e0b88147026a27041d180ab00d60dfc23b81cd026a081e28989bc828f05c41d180ab00d60dfc23b81cd00de11e43df81c1040e1c6c1ed817b120e212c0a342e3884e0eda0a3c1a5028e047429d895c840f0e8c055806b06fe11dc0e689fb13da05c20f9d3d31cad05c606989eb00de0e8c055806b06fe11dc0e381c1026a034c0b88ad5176e04741ed93d31cbd05c603783a3015601ac1bf84790f7e11dc0e0813501a61c4c0b881f30bda081c1ed8ee5048a04446ce420781a61c5c5da41f38f7e1c4c9e588f5117626ec0bdc3db279905c655d8af5084e04741ed875f16e24f32037c06f015601ac1d1837f08ee071c0e680d30c9624f2037c171074602ac035837f08f211dc0e38215070e04d49d787f110061fec0f281db276205eca0682bb00de2b944a389431262252449f842d128101be312925100dd05ee0ed867e82e317849d88171074602ac035837f08ee071c4f84171874601ac9ba82072b6901ae0b885e1276205c406380ab00d605ea037ca3d148a299452983011dc901ae2f083a304da3f14037806b23c105ee0b880cd08f627c44ac8a83019a05ec05581f312b605c4063847b05c610d45038135074649441b1845f08c2126454c8a6307ae17b45398aa907b22962230c3a326ea07e4a06445f893656ca1b1c3a30e624dd41039251015607cc4ad817b02e21784066847b01a612445408fd911824b8c23e811108c107ce0b880cd08f6117c06983a303e61cc4402937483e711ec54180cd02e20f742f0845f015604d41d181f306c61bdc2ef85eb207907ce23d80cd02e24b341ee81710bc2031c171838308be281c06983a309aa28241b08349281a163424b84e882f705c41d193c1015605ec2f081f31f8a01aca06417b81a6117c171847b019a05c439683a3278202ac35e87ff100a1aec21a8a0702f62512402c0d10bc207e410083dd0b0a177c2f58fd9281a126c24847ff8ffe28d235dc0cd08f6034c43e4171874605c439688050d7521f649c8715128920163fd87548d7702ac0b886bd0d76033423d80d3127a144c49c46bd839a200423e46bb88f6033454a847b019a034c325c87d127105c635d8a071506192c0b880ab08c21af408882cb08fa1b6440446bd83ee0144a064461819a034c23d82e3074604642308a908d770e8c32580cd08f60b8c1c183490e4e4ebc0fb875520620464a06806d126d05c632580cd08f60b8c21a845f140e02ac09a81cd12b611f43df880512620e8c069841f24a21af435d8a7114662a8c5438a9f152e05c452181fb2b1a01cc53f46bb8d76250a0b8c75f068605c235dc3a301a6107c92886bd0d76252238fc05d02311aee324867d2032244447286ba8d7b29e455a8a6715162a845568ab10ec61c7c33e87a3121e23dc9e58a4b023201cc542464b9506033423d845f140e02ac09a8af90b2229545268bdb13de07344ad847d0ce61efc35e8a5f155a192c52b46bd8d7a193c52bd08116711af65308a5b0cfa4064324958f0d7927be06989ef14ae2fdc603851316362972603c64f2b3e3bca5fbc51316362ac25edc13508be11ec54180cd0156281c52a8bdb052e0a54acf8dfe97b711ec066892e94ab034c58d8bdb14be29545308a4f14ba1d7c3e0924d11fe032a5edd59f210237725dec94712921f044a24af9819a11ec22f813515f12c6e84093ae95f30e8c5ed893e95cb184c9d84a6394ee2ac41ec8a5c949b298c53383d914992a5e38a871b156114fe57685f3170505ee49889490a7e250c496893f0bde05ea541c47b0156034c541847d039a071c548c93923724c0243ec513128905c610b8737073a4f2c4798885200a21f41dc81710f492a0e066809506920b8c1c19031240d29be5588a910a122a2a52bca6f14ae2a5a540ca81150527c649f89450be624b24acc0cd12b1256e0e694888a7f24f4495853f1291256609a82e3086a4f4a23dc2e3086a04d409e93d308f60734a8790fc88f704f41718435026a11ec9e990fd027a) (ReplayFast.packedGroup 6 0x10cc23f80d3012628fc2848a410e860cda049c06b080a100c10381cd01a605ec1d181370236032c54983dd01260fc41e581f314f22ab410a89b3156a4f2c1b488f2842b3f1c53741f380d610142018207039a034c1d18137086611fc065840107e20f2c0f982df140d07ce0bd89b32796109447a88bb08b62abc2148b04823701ac2018931040e01ac20183f1080a046a0bdca970e262a2a08dc3cb125a251c4a289331612222447b91311212250a072c7c31565024e03584010806024c49740cb88660ca423f409380d610042028999040e01ac200899700d610041f889870236024c035840112ce1d7c1a187350e3601ac20083cb073a032c21382e31112222c483817b0f8207cc5038fc7042a210c0728b6b099a2d4a0f9c06b08022e242668b5c81971c6c0358401079607cc11080cb13350886445890702f61f044cd41f3826e01ac20081f31299032e3af87c1019623fc8028499158e133455f411b81a6081c035840107e22b7c5b18b45073a1d7c1108b670f82046a110c0d300d60fc42008b450686081c5b18735026e0f2c5038fc703e608545af8ac1084e0b8c07293c482370734069806b07e210045a2875f040e2d8c389813708060f2c1d1817b11fe221417181191582031c1eb83b726aa088a049c0d3040e01ac20083f10236024c56f8b63168a44c438987d5251e05ea049c06b07960fc4200813702361c6c0498fc703e611743ea8221226223d445d817b0a122d1a110cadd04422ada22ec71b040e01c4035840107e20f2c5a48b6d06861d7c39d84db15920b8c444888b11261bc4483857f0f0a191c398835d09e212142e441f3886e15643dc83c308b9024e38d820700d610041f883cb03e62d245c687c308524b6433e8679012507ce3ea81f3120a23fc47b8885200a44c45768add0eb612641718ab682371a94069820700d610041f8840515d62e2c5b28b4b073a17d438a846b171e1f2408d88f30e9511ae035840501a610045b2820717163f1c2848b6e82372214802811a86d31d8c2148885200a0da43d18a670cf22a4c554445b8ebe19343c08a970e262a22212ca4f14ea29e453d8a6d14ee19343ad8a970f02241447b913114720f645354369884a0ed208dc06b080a0f2c214876305c60da47f987a3023614e422e8acd15b22a4c33c8ad687b301cc1f4413787b201ac22d846b039a100420183f10746046406880c706ba04dc22f8e2b19b633d41488c6089330da47f9811b0a7211720f9c71b03e50f6603580c701a21fdc40380d3040e10041f8840507960e8c1ec8997131a09fc2848743131d081e03580c701a21cf420083f1040e46e223dc2c9285e1722238c11d1be50aee21b87b884ff10cc15d92ac80e3034c038420788b6081a10ecdff1be616746ea41f382f6032c3ad8b4c815732f4751407180e2276c038821d13c201ac202840100e2262c13f806b015611c40f9845b1e7111c6038806b0802262c035840513c6193c3e081f3086e279213fc64f13c507ce055806b08020fc469b81f284431d7c17192d102f5087603887270e7a01ac1d1834927621d54236845b023238ac12a921c80e301ac20083f1074601c439e87270eaa116c0f9c0d103e638aa103c45f1c5507ce063845e81272cd45498b8480e301ac20083a300e212c41f4820680e308840f980ab00d61004201840508e21264039807100da0874049827f1c0637846ff84690c9e37241ae85731baa079c58c427f815601ac23d8457018e0d74274829f1a6e09fa274ccdb04fd11ee23d8ef2893302ac035840108060e8c08c80d106ba11a40498eb31de60a7c6f0421d844202ac0358401080601cc0388093043a3bcc6f0847b853e40dc759421d80d6100c055847100e611a422b80c706ba0fc491982230fea101410e89f30a26279a238c3a309620fa222fc89903c208a41414221815601ac200840304420734068835d0126117a230ca07026a38aa22fc363040d10b63eb87c51719088617f81f3015601ac2008403080a0f2c1d1847f01a20d7420f84370866024c1108363aa5e10b2110c207099a08820f9c0ab00d60e8c236811901a2031c039806d06c607cc44c8a06885b37fc1498dd483e71004201835d08d611b41f88405079607ca1edcfd30786230a0f9c09303e637fc6ea8de10526081a0f9c1f31d1239fc14882079322265c289898c83e720243df942d0dbe0f6c0f9813f040e10b414f82911de510b64cc8987132e1c4c9e643db9d663b3476794031d890d8e035840108060e8c23680d101260d74063811908b602ac1f88807085a0f6c2f18ecd25f20d8c9568d5118ca206469043639d9a02bc3fa836287b71d041ed442d8c464a1c1edc7171c550ede21a83b703310876509897f1406087432781e71ca10f661108985084a261a1ebc435158a0ede919847e844326144ca8999132e266c33e87130f864b620edc433050d051e0e69206826b523c0ed40ab826a02aa09bc02d013504d6035840507e210049de8fd2815701ac20284010156281c1db834907464ef41f88403044204dc09a843526a2158c0ce413580d6101420080ab140e0edc09a83d7028e38aa1ebc74308e234b21dbc349074601ac20283f1080610040558a07044204dc9de8673100e46e4164835d1fa61b1436e86d5099a09b433885b5252e3b341b1cfdb03e504de9de81cd0382))) (q (q (ReplayFast.packedGroup 6 0x1b541be837b06de3574300860902e23ebc8358ce51a4e16744bc4403826a1a941bd837906de0df49b584030dbe354c63f865705ae132c8a68043256220e40ed90f5209648d46314403826a4a1422b8135095e1b9a161c04305ae1014201831b04760b0a214d3b918dd05ee6418c890e121bec1bc836f245648d41598c6f08f21e4c639823b02f5109e317842708510b0e8a68839107e43d480688df2096335c161862f11fa118463590ad02e111863e3947a8587357c633844d006e3c2c16190ae88af0de409a936b06f60bf422b8d5318fe0b5c4d0445786f21c2409a87b701960dec17e86a50df60dbc1a6834b06921b5463c922b051618b422b82d71ab631246b0845b08ba31a447782b320d611e43c98d0d0efa2c1a22ecc49004240cc045877d1066343443982ad20d60c7a22dc307089a34341598c69004240cc3e3898288af0dec1bc813505fa2682214cc29004e40cca9b883310e6237c18d87c711f910966238c4b0e121bec1bc836f185a11e43c98424880721ac7a4914d1a750e761ce8f5881a32e545998b990cca17945c940cb826a032c1b7837b04e60fa49b540cb826a0fa438486fb06f20dbc36f86d50806034467e8d61084e11e43c980cb1a19109e156922a884b11343be8b9081a304d41f486110c3a1b7c36a840304c24fdc1a484a3255203446778c2b004a0ab467d862f1dee1a94676877d206648d462840d18d4a04d41f486110c3a1b7c36a84030692128c9548041046210141bc87090df60dbc15684790f260342202c2d709964ac2201c37b06de4dac13543e98c16288a1eccc6f247631d21ebc03128c90806664859d19dd067e1c9819e826b04d47eb83d9026a1b2438686fb06f60dbc1a6834b07ae08046a786d10d9a33ec1398753048a0fa42e190510d26088a1ebcca107ad0fa61a4906c87af0f6436481350d9a0f5c1b7837b04e61c3437d83e907e2025c2e18cc92732165c4bc43f19dee1c2437d837906de0d2c1a484790f2633b43be811b22bd0fa61b786fb0ea60dec139870906f20d241f8809708f21e4c1f4824512fe25ac4b7898107be1f6478743f18e1a1bec0ed85c312f2143c254897087af04d4366836f06f60f6436482730e1a1bec67c83d7012e076c2e18ecd12f21674a008d1c87af1c2437d879307ad0fa662580cb18590f7628789ff1326280c19685ed04450f665d7813487af0bfc1b7837908f2355c0658d08876f113c8af4135869a0d2c09a936b0d2641421cec59128590cde1a788f085c74ccca9b802919a1051e0189463096e4dda09bcd5b08a24b2c0af816302de325a09ac6cd0d8a1b4493586c90d4a04dc09a8c671a9e08046418d5b1f3d04d61b7837b04e60de41be82e3028e195c6108c4b257e40e409a8c29185a0ab41034147869a0d2c19b8c7f028e313219bc34d06960e746319003106620ac4698f49066e194a1cec043069a0d2c1228e8125620c6425f927f10d90da69ea831885c70b8c1a1c59106f60de41b7837d0cae165c2ca8c2904fe30c219bc4bf1d023d12198c59118fe165c2ca8c6f04fe31d2171cd310b22165c9dc834d0696313c0a3ce811f3d04de1b7837b0da21b2413986c524d61a946388cfb19f231440a38043209620cc415882f11a63d247d98f9519de04dc93d86531992164413fc03f28c904de1a6834b097e04da111c97f12f617944bc4221a9d61d243bb8a30840f49ac91542018d8a311a0edd57d06f60de41b7837d0cae08f4614417b8efa11345834171806e51920a3c6d1185504de74080a2826b1df422688cf0cb1046e4da83cd138503466448c73019711348af4093a052004425591670c7e124424984dd223101ce2dc922080e327e44fd87c113f901ae035846d08b20704049840108060fc420280d1018e4f4c22f846080db01ac1ae80710e6201ac20083f1074601b406580732a2e0a1a039c06d00e201cc3079531074601ac1f8806d0802032c14140d38e7e04d2036c3a300e2031c06880730126081c398806b08020fc41a480d308ae01b408d8629220638ac7ab94ca823712ec036c06b07e2100c1d18071018e10142008731040e024c03980d101a648cc111811b00da00742c485c32a2e19ba08dc4570692046c1c3825082371cc4200840307e210145038e2b0e861d04a47817b145e23b46a440d388fe10cc069951703b5034e267806d097200742c4813680e701c41d1820100e6046c0694137a30e1722069c4d7012704dc0388093018e03441d183d90402034c398806b0f4e12442e486ff0b1238ac92e84572b1904de0358405080207341d18071026e024c100943902370cc4308847f06fe09b2049c3a3039a04dc04980cb00d610041f88147099a2d0a049c0710e6201ac200840507460d7404983e9023612ec25b8480823719bc25d84b70b0e171a049c06b06ba03440498137039a034c10380710e62100420183f1080a0e8c0bd822108fe10cc08d8585259e01c41d18137039a01ac20283f108061004398820701260d740bd822102e105ee3a086ff220623b423d817b0b85088603580c70746115c0688e2b04fe1c5c08d42158f82260a0f9d1930b91046e04981cd040e01c4035840108060fc4202862911da1cc41ae811b02f6421c2e1417b936e3f4c7ed411ba85e0b242404093812601ac20182071289024e03584030746073409b811b0196) (ReplayFast.packedGroup 6 0x31a4a16807f1a4d034606580910dc60dbc37d837906fa0dec09a86dd1aba354c38684cd01a20cb412c85c319ca165c5aa40d1826a024436e86e50dc613340658d6106de1bec3a98d5314461c3438492970b862ee40a382b9065e331c6868793076d032e09a80910dca1b8c1b786fb0ea61b746a98a230e1a0d341a480cb099a076c94b85c301a217020edc091069a0d2c0ed40cb826a3124048834d0696032c0edc327065a0a0a065c13501220de41be837b06de1b746ae86e31aa60d341a480cb048233945148c6900c2349c068c03f223d032e09a80910dca3584371836f0df61d4c1bc87090f6e1b74065832f15c22bb43e58ae8819735841bc87090f6e1bec58081370f260a9c57087e515d1024609a80910daa288c065936b281e133494f836f06f6024436a82730df61b643a983790e1204d43db80d10d4a0d2c1668fd7067e474491b81db0cce11e409b8c6b1aae3e7c625413796022cb43e387d90fbe3002048cd350122080409b42e380524dba100c1350dbe288c06880cb040231a4631862f26d60cc4610926118ad080609a86df01a20804171839b09a10b8e06881350dbe288c06586a50df60dbc1be862f26f6015c253801f015e02b470987570ac24ccc81982cd10661ddc43982e28737354ca0184a91a4d0b8e839880c84031b7c0658575099a471a09bc0d1019604d435286e7026e08046a1836f06f211fc17183d7106621cc916863285c70de438487b706f60dbc3818349198e0b8c41988a12096309453e8f4f1952326c014839b24a50b8e317836f06f211fc37d837b06960d24469887310ce45047ac87771946164420a82ad19364bcc654942d04d630943aa82e287af54dc046813d291a53e41568cd684ff12ec26842018196080426685771c5a4c2a100c1352b0a1b9a09bcc5d01234d847e080cb01224dea068c13507ae04dc6288baf026a0f5c09b8c511fae04d41eb813718a2034461586a519f641bc6648023040245ec6774201826a032c1eb813718a2015c6a540d18b2209fc67d80d11f5e33bc2ce8171a0de3322068c0d10b22187425a8171040109fe37d837b06de1b5436c8fbd144633e4139875304fe33221ebccfd0e121bec1bd837906de0d2c3178cfb0daa1b6419f91d1246e288c67c87b71dee1d4c1368cc90cca199c6768479252e13345ce827f0277240c5184137819604d4352870d0e121bec1bd837906de0d2c09b813b14fa0f5c3298cfb0daa1b6419f91d1144633e43db8ef70ea609b42e38667252e13343a48a3087af29f4677802906f60de41b787030692234446a8fb3106a122c1cdc08f09d604f41cd413b826e1a94615813b0daa49f467d413b985604dc09a80cb0d4a1c3437d837b06de288c67c8273027633249cc83d719f61b6477b87530662171c3a48b1e87af3ee467783318952503a09dc13b19f63ee4677803f26f504ee01092db23ba33ba09bc0cb026a1bec1bd836f069604dc67d86d50db2288c67c8753027609cc13f833f199109fe2c892970b3212a4677413b94fa4b7499f8cee826f03442c88137277233242ce93d919dd04de09a80cb07d21874a0740d18b220dec1b78cf90b2e16546648cef285a09cc13f40cb826a1a94384837b06f20d341a5834f05fa032c0688cfd18e2132c09b8cfb0c5e2eac615804307ae0cc4628904b004220cc415882f11be3d247f480a102be0a2c261813b191648f497a8c9f19ee15dc2b3879d0f6e1a0436f8cf90bce4682198c59119f605c466483310b3a565467743d781a21a9409b8cfb026a33f43178bab185649f4628922b246a0acc19886df07e10cc66158cfb0e1a1bec67c8fb919de170ca00417b94464daa09bc1352509034609b936b06f60de409a82fd02f603449618c8281a305ec09b840306f60de409a82fd0d4a0dbc1be80d1048a010c20292c31ab903460bd8137080617841bd8379026a0bf438486fb06de312462382d70db21edc3a98c4b01a213344d189a70f9626aa0bdc13708061784065837b06f204d417e86a502f60cc41eb8c49068630843178653119a23547a488351efa000404543d7869a0d2c122804324b610146938c69209620cc25488d309460a2c008862d22b90cc66428c2306623134161d04b182e3d620bdc1370806032c91a85e1026a1a940ed817b0586165c67292eb08090b0e32385e10df61c342e181db12f105ee32385e10df61c342e18c85184618bc930940118e904de0658379026a1a943848a230c0e180436f86d50f6e04dc6428c8919060b0c611817b190a18bc6268021209640cc419887308520b8e11d93950f8e1f6459742c3975e0f5ca168c4d18de510c1ec4137826a0dec51186d50dbe180430485cd01960de417e86a506de0df41618baf00a20f5ca1684a105c6357c633813719824e0471642e3826a1a941a6834b084a31a46728d2705c6167441988d323de194a212c2d7099618bc34288d921ea40341718c4f2476315a161c13514461b5436f86010c121734065837b06f20bf435282c31892312c62382d7099618bc2128685084e2364610900d02e23ebc614923b18610b0e1bc8709026a288c36f87b70daa032c1bd82fd0d4a0dbc1a6837d06960b0c6ae8d6108ae31a4915828b08b618b4686844d08b9116e825883310e60dec1bc82fd069a0d2c915828b055a18b4835845d08b60c6222bca2306f2)) (q (ReplayFast.packedGroup 6 0x5ec02e8647026a0dec1b7827328c505ee04893ea82e3032c19b8cc881972eac06541378d5240ca065c0cb19f204d604894e481970794065870d0df617849cc81350b86171c33484a90bc21bec38685c30c8e0dec1b7826b01220d2c1a4813711da288c33a8aef15e62c4458a8b130e3a1d7c1ea87d50d7e1e0445d88e2826f1bec96b41358bc20dec0f2836f04d6024437d81350b3233bc2548757259904d69cc85e106f607941b7826b01220de41a5834915ee2bc409a8cfb0c7648dc3358ced079a2c0c23c88010ff6178ca808a22826b0dec0f2836f04d64e643238091163a04d43538cfd0d660d2c57b85e10df60d34828891316421a6c09b413586922bc41a58af7019607941bc836f07960f34165815508ee2c0a065c1e501221c3437d837b06de032c67c826d23a233ec2e1859702e24e6458e86a7026905c60658cf923a233ec2cb81e50df61c342e1936318a20a7c2588b54826f1d5c2f140cba3a2032a09ac20719f9032e04880cb27f633ba065d36118a233eca70829f053a04d2048c091019605c409b8cf903d233ec0bd8cc9053e0a7462881f31dc905ee048828d069a0d24a1280cb026e05c467c8091051a0d341a486110076082209bc091051a47440bd813702e202441118293052e313c7668ccb03e7032c048828d0e121bec1bc836f06960d2436f81f2844705ec09b81710196024414687090df60de41b7834b0692353c66f8c670dbe0a3c78581f3813205643c8847f082905ee09b809105320a449248cde826f024414691d102f604dc048828d069a0d240f98611284908862448be117be22843e0932c83e705ec09b80cb01220a341a4820b0c1e1804a07922a826f032c048828d06f60dbc139813682f707940b88091051a00c4857826103d2353c14c822118c505c6048828d23a205c42f080cb01220a3438686fb06f60dbc0bd8cfb053e332409b8273006243ec9158a7d0b8105ee0b885e101960244146837b06de0a64148822319bd05c62f080cb01220a341bd836f02f607a40f981710442313c111d22b026e446c139422181220a5c065828d06f60dbc9b18273026e4e1c6654171819605c462841f381960244146837b06de337c633813726c609ca0f4d249012105ee048828d23a2032c048817b19f6319c14793871e1505ee0658091053a0a4c09acee5270e3142065c091051a1c2437d834d06960d2436e86e5055204d40f2817b18ce032c141832903d105ee04886e30dba0aa409a817b0df61c340f285c306de1b943a983790e121b443db8a23051a0d341a5829f1abe0a0c1938329252e1334a3782231416179c502417b98c60a7c6a741358dc61b74048828d069a0d2c09a817b19bd04d637286dd0e121bec3c886dd0dc60244146834d069604d40bdc1f3026f1c3437d834d06920824105803f0b8104d61548091051a0d341a583490196105419482828197032c14f82a11995032e627829d18a902460658137012204d438687090df60de41b783490dc61b743728a231a9e357c3db8753253e0cc419383230b820884105817b0bca2df2110cb57170e2e1426687cb16e90806010903283d31e4420a40d180ae4c2c30484a6819702443718091026e032c191929e8197024409b923301963eac06840cb8c8e024438686fb069a0d2c06585c30b8200fc10040cb86de1bec04886e50ea604dc09a8a2324660dec1a4850104e205ec0658d5716e633a20bdcb7f15d22cf45c285e703d1032e048813724660dec1b783490a0209c41bc8709026a1b943db80cb17062d04576853f03d1032e048813724660dec1b783490a0209c437d86e50ea604d451180cb0c5e191c352879f0f821f2c0bd834304424a5c2668a8c84430d2c1a48ecd18c6351c0118b3b205a3fbc2bb8fda82f71bec3848791170104de0488135026e1b8c0bd41db859a051e47c904a826f051c09b803f01220d341a581db040342bc0f9c3270505076e1528090826f024436e813703b63c5c03f8c6683b70244371813703b634740308c6283b704dc065862f028e024437286a5069a0d2c0ed8fb918ae31d469480212096132c021882b20663d243be80a31a020b3415c828283b7024436e8137186201fc610414781221b8c36e813701961a940a381f304023c5c0ed8cdf190646ac633420181221b8c1b7813514461bec37287530dba1c342e186a5019604dc0a383dd03e70dec1bc836f06fa353c68e865718c63894766414781221b8c36e803d0df61c342e184a9092504de09b9151012104de04886e301a3024409a870d0e121bec1bd837906de288c0688c311a3a1b743728a290b82348c3db87531a5209c46688b73252e090419782bf099a1e4c09b40d181221c3437d814703ca07cc36e837b06de051c0f2827100561bec068875306f21c2409a87b71446032c04886a50402166494b8b7d26de133419782bf03b6357c3c98241026d080601594691a9d051e04886dd0402051c5148ecc840328a466f41db8dba311a0a3c0cb01221a943178fb9145230a2068c6e50121032e04881350d4a1c2437d837906de1b8c36e86e50f6e1d4c6b080cb01a2051c0ed82a506f20df41bd836f1aba354c38686fb0b863394a1685970442349a0edc37906fa0dec1b78d5d1aa6288c38686fb1772170c5b98ce4828f04d404886e3019648cc36e870d0df60cb412c93630b86) (q (ReplayFast.packedGroup 6 0x264e670936b285a4f943028afd2afd25863e387cd14251c5e31786ab0e2d1ebe36f85750f5d08b627c8ce0844f089c116801c92b311046434947a1ce55e43dc45f3940217cc506430199c20a9c4a389591b1e258415382ad056a365c1598301051a23aa4acc947054e0ad46708d9712c20ab46c082b306020fa44ac8d98931f3a2409f8e56809f013c117498790564a424b0c2b3054e37944a38d95056a3bf41568ecd00a21284256896092e30efc0a790a90515251e4b882b300ba0a9c156957d06020ad44a38efd1d9a0084146808b105e3ecc4ac8f911dd526162af90e692e30ab4abe82b5054e251c77e82b300ba0c04766895b12c32064775495b89521284a8d849e928f090415382ad2afa0a34159805d06020ad475b88eb1d620084045883311a6251c75c89598952128424f80110bb64c948b08492928f4f742c884a9233e12821c7c28b07ee0a121a9c38f06a525161428a1b2399250e35a90e492830a5c75d45c3853a170a49fc93d1e623bcc3578f36927b24f477886a71de924f635586b51e6524e61ba90a092631ad43558f10925b0ddc1c18478925310447f34911852e14ea484c6df0daa1e5a483c377070611da482c3a905d9240e2cc859d1df923fe0e68f5c91f300a491847ff9e163abc7048b3886a70f7c1a9475f86ea0e14139473188720cfa389c7310b8d108610f9440876b1d7c21083d10769159626185648db704fc3ff459f8c721c4a15fc2bf18b901be16086da80db0ea4037406b80d601b21f3c2ef0b3d0f8e1f183e6909b00a4244432f8e420cba2aec4e30ab90656426819481c7008407147afa9b21eba40ac2b5102923de98d930a91eb1cf4a2f4527898e149a479c051295d23be0b98e4291cb155c0ce48e388864fca468c72b0e5a037a467c3ff217910ce2198e969187103c6ac48bb91763b8c2288e90917711342278e86915b516c6f58ddf051e374a44cc23126b1224e01090149117008c70c4889848a1092442c62f1b1a45ea2e0c7290b811ffe00580071e8e3d243ff487d8482402243bc3752001212e02894a8900f29a41e683df14f120160a7817d2571109e31a84269007036ca4d80d690031b649e747ff82c64eb23fdcf7b0a090cbe3fd832e8fe314bc9a647a3aa7226523cdc6ab0532101416b80011f390dae1b582ca8f2712ac8b346f1875a1bc23c2c4450d4a0c4c4b4451983ba0ab49ce40bf8f36145428c8b62809b013405f4781891a1d4e397874b89be13da39dc435086602c22a1c3250a850a0e07b8d02825704ac21d828286570e9c19584788c1b1c8c30643918e760e42347d5790d1d02ce91180b287230e441a9473ba79221da200c39f080211e239ad00724491c9e34e822b0d4119b62de866c8e3b16dca29471b9e2e56647624717a29a0b5c265923e8e2b20dc8d047138da61e1c3354703889605149d346f1843e0bb236bc7690f211afe2ca8ccc8d7b00a499946bb9ea6459c0088a24883b0d74162841c8d372fe45fd87d9178900267a4862f10fe00247be467f855a415233cc7430e82127a339d12b21f119a69528e4a8ccb300460187d91795195e2ed947e8c9f12c4a8f464d886210cc828464b858a52aa31fc1e105de4fb2319c23b00461092314c37f06e209ca311c66b051a536a2aec55d265118763058f428c1f18d436295a48bdb12a41a643e98c5e0fa22f5c2991eb2233446a8f49106a3df4000933289670144259807a8bcb00cca8f45c385263b92201c2930476100a2dac6d70cdd15fe0a891f48a870e9c10f826a88af087c22b82728a7712e41468dcd0a763c2c1478fbb1d0514fe89f93248a7712e49c38dcc89730a6425c8ea28a27515c05c9448878319141e090bc89b722dc63644b989b60a4425c8e7f0b7a3a62287c04b224113c629684c489730a3426d829505fe13c425c8e928a031e34a1844b9867e18ec50d843903ba16c48e883c10076515c10f8cb509724d34a24939d017a0c8c07480f9009a03ea1dbc6d50b5a0edc33744db89b613c61488e7e89d30efc14481e307b5136e1468291052a514c31d8e7b0ce20774a12863b0cda0cfc3b586d91fb912fe87a889d256e04f41f04225844a0bf225cc33f0782077450f945326b20d742c8934d043e480405e8fc5027a2fba24cc6c5288d125635782452715122e5cb87bb17d511ee26482d70f3e1a22235d49f03391176122802508b91186021925a88bb45648d0445b8d8a4faa22bc37105f910a602d85dd0945109e36286a0884b010c8f944158bae5502201c6ab27150fc614f904a87d31a9c93d43dd9eee442a1ecc0431f190f5e01e8495244e01ca1dbc7890e210e6e0418e40869b54148e34343925a250c1898934866f00eca2c432f87561d4a194c35d007651e2191c43f22e10bb621f945c81f303e496f428387fe497a134c76d1fd619ba12ac0d901ba0d740ae407980f2013c026826880f301dc03c8255021d088e0bd8d1302e305c414180cb04460c8a0b8c0cb01220ca403f82ed29ca05c2176c09109a905c606582ed02e10cb62f0800e86533d9406543239eca319a15fc13f191d0a0e06582a90196018462e42718c5e132c45642238552032a103cf4b27bd07ce3d5908283d304fc0b1892a82e30df402b90411c2504d608289288197032c0b88c2a8197032c664834b026a0cfc67d41358196332401d80cb1992) (ReplayFast.packedGroup 6 0x165c71b4ad5847a165cab24a9981263b6a52bd24b14ad2a565b4880a94f309ec26244ad8df2559a246d3e5285a3eac89c84ad0919269608290da908354ac25344ad83fe12b21f7c31307dd038607e80e08caf18f432b47bb9e3a165c76347b582c65112217c299047a2caa1cac0c3292d0db625585d72a7e1e4a10cc48d27c9011e14c86ab0c5e0b5c26585eb0f363df447e924f072a1a1410c8ee7008e10bc1b6476fa6e212723b6c84104e10c2639683088b071db43da84498ede131211cca110f762692119c29512d105d616b86b1098e1e7c1b3903905224e6ca0e8833105608e4119887311be3d2418d847b0d0e493c22487390b06174c0ba836c92d3438c976414f856a18ec0a78d0e840f081c825439b89963d24a1a839a829f053c99048bda5ea1f6645e8d768fab02047a4887f0cee3d123b5c76b0fa902fe05f87d88f0b2a64262476b9fd617ca1f1cbd507c61dac3f287d318351dae1f18bd517a21f2c5e643f98be23bc2184c76b07f21e52183c969060e1e14184430793a20c1c4d24a658c760ac43374a6181c6412a51eca1f143b1cc4ad049f793ee1f8450687cb142127de4fe89f90f9227da29ec0870a79170e17f85c2933b0ac453048e9a3fe29923f3ca791d491c0e1a588e88bcb3e943f3434189860d02210c743133904862618120864b0c9421043b78b420eda0cac43f03290026041800884ab00ec12a43d5852a1c0a1c8c3d5072111ee358847a891b12342f24271810609c209dc56d027526ce3a289b28e67509c3994399a8d60e62184c309133d068e8b781a2942b0ddc1c382729427004c5f7424d96f62d3c3e38b7880d700c41c28373049a3ff4035915491d31dd427387108fc70e7c10542fb85f6278a3eccb6114391f563ec87d50fba1f8c50947d593a61f544ea47f18a5a1fc23f3c8e91f5a082a3edc7db0fcd280e86a946f29421f9450a49e1a98a25823e0ca0d14221f0450747e18fc21f3c50a43418eea0d023e6c9d1147a283a2f9c5f30f9a1f8c3e88a148f9b28343e68a108fb3283c50687d913a10f361e68bb1174a0f545e747e78fc21f9c5e9469b8d3627845ff87e3179127863ee87db0faa2f1a4b0d1b512c2528c4e94215930208544bf49af8886251a17dc9e10f8227920c7c18f05f51996332952d17fe1f1c5e349ada8de46d23c3c7870f16202a2f9c9d113a61f244eb45f1952a17cc2fa85f114050f365cf8bad079a2efa08dc9af02360f441ef89ac959b07741588210953f37f45948f088d43110c21f86a0953b00845634a438ed23f921f1cbd517fa2fe43e68bc487a7290c1e985f515390f4e55585f1153d0f3e1e78b3707c62e9c1e98bb2879f11141e78b36959302ec01d904701bd2b1e02184c9234220de41b80a2958b3bdc3a48ef08d27015c94f88fb0d26437a560c03527192afe22192929577001c8ad4ab7905e3fa48d04ab59d6a0a547834851852252b497b446b88d602b2256d2a709590b6e428884f108e3d2416d4a7f94fe0e2a559c02f14e92ac602091d8955f112c8df41ef804e37640f784eb2191298e1668a6295530a6c75982951d790a6e14d8aa8955b3d5c53a4aa985223b92256c4ad22f244e42148f5e915f00ec1ae8157021622ba53fc02f282523be0b788ee80370b1453f801b29552a9e8cc95910a6e1be42e34aa3817a02ec29b4aa19faa0cfa3f6c7650fda1e5254cc769137726ec3ca4a97a48e1312524c2411d6d26fe35c89be948f00ec06e911114b1290e5238a430bde292254ac97d12f217bc4bf4a938e564fba548c01702652a363a489e126ce2832545c36f06f609cc8574a89a8a62a1a53dc0bb02f600fc15c835d14f64cf42d592a8950f0a8414c8ee4950b074c0eb86f106712a0e64380b29503050c7074a7f86ba055c5f74a7da69e3c0a53dc3c3227e1ba253cc1451e1929de09e92b694eb02ec00e451386ba00ec0ee8641055a42f428c93571ffa0eec97483231eae144c07480f901f51b0e16286c294e7055c1944a558562469a009c01325f918e631c8a5494e318ec15a93428d871b0c98f4a6f9d7a3b2ca938e4c94db36248f58ed494d745bc0d04a399472391a3c3c787101529a6118831326f201ea4a0c6412109170e2e1894090fb009443e4a6784762d420f9d24303e5299682d86410241298e1d9959e8dc31b849414a6183ba16d252fc48117b92976149828f1e15296e29184c4946328c472d4a59a92244ea52bd35b2269295629784c494a72a9c78d4a4f88fa113c4e34a4d8c82307a525c25928ae4bba522c5311f1529068f68d66889f281477b844f1dc928fe1b98c86947b1f1c5084a398a464ad2519c2a7077e4d7a518c0bb209a3bea517c4f307864462512c64113ff490c4ff4a1ba0b6490c7c74a0b8ace4d442b14a09aa0e3af2503c63b1f0d27c64f88f2c940b112caab49ffa31e3e0426249f38f1a1b4c33749f182be058c9448e6c8c9b0bac326833a93df1d0439e862693db1da429b428787760bcc14349eb8f1e13a24f3c599053623e2367c6cf29a5276e2968ff4938b10fc7fb82fc824304841444225851210fc11245b58c7616d24e1c9c31d351fbe0078e98886f10dc3f792929387003c6e549c1a45e02ca4dfc44d063d26ee37c8536936b052c9e949ab8c760a2a4d4d163203518de31b84c4934f12e497649a38a6a42324cec72f2169)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd4a438549054e37042918b5304fa3f3401e8a6a87cb1114371862f07ca533c34244a3aab6128a1f2c28d054e37b41f2803d0cb2164496349119bfe12bc26593a91ace008c08280430dc6481470c8821103e057c0b1889d1e9237047c880a30a6237cc16695a91466380c6f687970d521df45f4488b9baa132c52f8dfb02de24446b381051115297e6ff8dfd0d4e37544888d67008604140118f8d16ca20843a4889d1c063e44372857527c637ca488cdd51bfe37f42cb86a7122212c49378a5e922337546ff8dfd0b2e19d43728e030e924dac258926f299212045ef48cd8ae6507a464c4a921d600fc4ad93250b56137442dc5050bbf0e142ef8bf08fb316ac59b4761994a453238bd3b10c2a41f2074c0e902310006317910d1f320004a9088cc891743047ca43cd80462d9a199c23d0d5e0a4c199800108090cce11e82d70d5e0a4c1e642df83ba0a9485b833305c20b7c53f433383ba0a9419943bda29a0414aa54219843250b200fc01f077a122c70a906f05523a2438b8e991cfe18cc6bd802d28ce3dbc751471785523a2425a91f927ee3a8c73f8403284235ea2a0c6331b3d125677786331b51122e0aa83bd803e19d46df8dc9095e508c6b394e71bc20b5c1de8dff0daa133c2bb857b1bf6380c243c6b109150ef68a6883f11be20e444e8c5b18be100c38b88fd1baa4fdc6f980250a8210942448761090e164c2cd91491dcd0e766f9900d07390a764889010818b2274a63401f803e37247508e15018a35ec1548e89092a091431984251cfe009404b8e991d2650042de8910818b19d404a802d00ef0144258807726e2031200fd42302aa31846df8dfd18ba359c04184cb053a378424a82450c6610946ea801f004a37cc254932521d646cc27a84f30b5637fc3888297078237b214ecdfd0cea2dac14e83bd1bfe3e1436e82bd0af6380c2f286ad22491d762b787d88a57425c26243cd880a0c64003885b10d90ef60aa8df3004a37f462e86a70b2a3e549b788a1051a234c7708777297a37b43be8e030dca11d42bd8a8502960f3214ec1551be637f46ea82410b320a746ff8f850af6380c35687490bfe232444e8b62853b37546fe8df30b320904011848318b6318462f862f0d4e3e4444288cb1142226c14e85cf11a6206c43f8ded1dc217fc1de875d0e921d1c2958dc096d7256c01e84a9264a4e049b8849d2a8122a635688a896d354744c94b678e922d96120859700ca55dc2ff4a8588ea4a0ca6c8a8496c7462c6fe4b61851a0f825afc16324152cb604e807e95ab3b945968ef690b7216c56a4b578062077417785190645086e10d88429593054c56445c98de61bfc2e49286859f0b3c7ad4b55a5aa2fca4dec9fd122626f2474c1dd055e23a25a9c13d249643f2302d4ab0c0a4d625a7d37115652d2e0ee8b4a969b16348f288c0969750341044b49832e0bcc48a4b47807a4612004cf4900112aee0ac938483db2aec0f64047808e400a351c7ab210a1a8c261849722e92c9e17f957d27f92c6e6f6828f1ba92c262eb916717e21412566d0c51b392b2e2c891da8467112c1194883a61a058c58d473782fa26d40a583c52925016e31d801900b60a248fd93ec8e2b4cdc0d940e18476456c07080668d0f077458494568c630ac419f8a1f23622b3431f843915951606182830f0e2a3d12260c7370c62130434386850ec2160444147378e6e1ce43444191832223ea199d4a5164e4a841994b458efa2baa5a1cee5150e05147464609894e18242504b418076287c5668359066d256639f895893b718e450389db1f152cf601d8a74966707741e082ad16664e5a54cd5871de51ec692186cb0cad13ee0b192152479039e02284fb01cd1eb69528dd4894b1d0c2524793804648423bad42b1dc9195e6f8913d09ea195c89f420d807e287c2de82b103ba115c10647738eee11be31d846e8c6f1dcc3ba42538b72094a1ebc63907ae18dc89f428583c60a12365c4f3244d19b60f59146864f0aac31d803f0b7a287c33683272251094e8eb8a968127024c25586790f59024e36584ab0f26175c33c850309fe024c34e8fed0f62094c88c86248f5b1b2c25587ad15312cee118948a967312ac7d785a305461e4c1b68b37a486108259ac4f309ea486a599c35b0e211dd63ba84c493e70ad431d89f2965f48ec807924e95930d74564476d8eda4c52425d5ab109510c62188435268d2cb63be8ef296570a7c4754b29852a0a647854b25818e004a590d0cb1c512c7614c804701152c6e7a5924e963340c44064b15a3be1d2c06c4b138ffa4dfa1b2c3650186450a3ecc7d923c5011e419804710552c4614a90e301192c2631d82b523f9122e3cf848a90271df4714478b8f1619aa398c73127490b8e54382e288b3119422c838a879b203c4098b2527620f32259c03109652c1e2ca88f8960b00a435f4b01804e4f5a57ccf030286398a51eca3d23612bd6012921095e712ac1b682a2894b1d042524aef9de24a9c77a404790e6237c7a4804695db0bdc7da909095cb0a4c14c8dd295bf4c5c4158bf495a7066c5694add805205bc14a844b028a022c418906120e11db6925944d26a50b6e264852902820b6a259c26109650b6e16d944483433f34925946103411506241876d22990e5624f8bf1072900262a0800895b3052c0e8454191fa15049274ad79c3a) (ReplayFast.packedGroup 6 0x344468a8b1d1e2e1b542a08f130cea54ec78d86b10f3e08e21cdc2d70cea3b2c7628cd519b200a458e8ecf0daa12bca08857b090e3b4a0a7c53f00f2011c0bf8223000219d47748cf51d663bbc24184531b22010c40c8ef30daa18ec2579411098a15b42bd85231dee160c3cf88bd17d6395c1cd814f10560a6c82544539dd254ec77b94510eb909fe78a95531d89011e03c853f0aee1a043d0827f0002114c01482d7008e18cca088760808f132c6c3804719b6335c0a3863b051a490c278848b9fea3dd2229c2d70996114c0138291028e504424544539b0a0084a0884528a83150476247a18d0215dc03c853f00023ba4759881928223bca13fc57704fd1d760148eb31de60a7ca2a468180f214fc0bfc17f284600043d086810c66474c6d5468185220b5c2659553028e368a0bfc0790a7e508c0bf8eb31dd23bc48d58d9082ff37946e78ddf10fa358a03cc53f0fd20004440868100f205fc03c9587004e18cc3b0417fab0e011a03cc2d7096a50b49f2953b0b221cbc2d185eb110e47ac019805d14da338c66f8edf0eba01e4728817f0cd91a06440853f0fd200044248eb31dde36444358ef70f3e2a6425a84cb0c5e0a7c1f886a9106649f446f85910d024b1c2e692649117051c6d94887a73620ac7a48f7d008241d2440c7e90cea0e4e254937112b600f424884dd072521ae2bd9094909319d45b447e98a7e1fa42bb93f12a3a000402380270ec218cca8e857727e2009c3b084b5099e1a94779862f053e20de93e88258b224f623f4d51d0a7e00043b987a10fd218cc1118cf50c76490c25484f124891fa66c895531b551e867598d87082700842094773aaf619d449f8047004e1d843b7829127151dbe77883e91de51d866c885479b5a30ec61b8b1c808f3b3c7598cd919aa011c6c3453f8002151ca73876f0a7d1bbe13493388d5b2a9c262453f8dde1e8429f800f0a7e1b742cc91ab109a228445a87a50ef61d8435687490f3e15bc3b987e88f4b508c6d4453f8ef614fa3d0c6dd0cea3b2c766877b1da61e4e35687490f3e28349598a108ef715ec7c2476fa8961bba3b0cf352356511c6d8453f8dba19d478a8f130a7e3c6a377c68b0dda047c1f48f148ddb01fc78b468b9d9e047c76245d39e36047c79c45b98b7213d484f4547a9ce56b4aa7803d0a0312a428093248a7f1d24356879f19860aac7d282691835147e50693bb141d1476a6489f48a371b8ca774501892645842c284a2895712ac01e919c814f3d247a380a714c60492260c4ed09de1302245cd8f185e30cc58e8da487330e6424580270a0232ec65b8ea9163a3a2a280c3990916009c28091d31d1a0a7c01545019956329c74e8b1d1d0d13f614f90da891739e42f58e8288a7334c6678eb1163a3b22209d57d0849100e68d8b1d1e3d0f960078e9a877315bc5fc439d88960a3c18a439381f2141219ac023008608ec8dd41ab804648120b6c16312ad05a61e581a502c6253c051c735133d012622582d7099618bc3558297063649c4436886b10de05bc0b1816d02d240344468f49114e22ac32c80a311fa52dc342877d0ef61e94024890d121e221c46288b10772174c37686ef09fa4ecc083851d0a360e4c0d583ea864f1abc31782971f71052622581630282431c92740c582c654a2015c6a700562212000c01f1b7e132c05b8001230605249fb8df3018a290213ec4b119c21dbc9b541499bfa36fc05b80012306007c33a81491bc209f41de8d6684fb12c49b58731134105268c184cb064e37cc7aa8d67018b010c41b92aa800302dc6df801f1bfe03146f0800127ee37cc11f81491acd08fe021876082934fdc6f984830d560b5c31784cb01064dac2e68685248222044708dc10a4621d48628ac91bd900060628de11bfe02dc6df86751bfa00040a488c8800319d46f984611ace00049b5828d052e07743028dec818b02dc6df801f047e4fdc12d8df3018a3d546b340c58086009495580c5104108fe05b867504fa08fc464427d9bfa37fc6df801f1be609f42458d6684fb292c05b423f816e052662e8675007e256c254932501cf1f6487540b79b7e132c00f8dd5016e378407381491bf605bcad18571107a22e431d86331ace3384262823589f2148c2a341499b7e37846ea81491bfa18cca278d6682930b5c6ea84cb047a1abc31d8f7b1b82058c9279273107e0a3458d8873063a11442808e0281cf37546ff83630806359c0738dfb02de568c597839d1071039e6ea8dff066637f42018d6701ce519c6f940e798ba4f94a1685a3166e338205bcdd51b7e007c05b86dd01ce05246fd917d1be62bd4a238d66829345f46f9802b04c60522073c6dd1b7e007c0738dfb288e1e4c6b340e781ce37cc01594370293359c082841302c629146e040e79bfa1b7433a80e71ace04140218f8d104a12a44ad88b32646133c27c8e030ada1d2428f40e7896e4f9a05bcdd51b7e007c6ff888b122237ec05b8df315ea4ea46b340b7803e36fc2578dfb0ae205bc371862f05fe132c62e8c5b18c2317c0d286751326133c6b3857d00860414a0592190f7e20e441f883b107a403446f8fe920c222e4ace81b9046208d411f8445094617342ea83e504fa1a2c3d083350796114c44b88951086212407380b702910cd609e90fd017600f48e2853e84fb04f46df8dfb02de132c0d282cd0cfa)) (q (ReplayFast.packedGroup 6 0x501c3bd83250bca09a42a284690dba0cfc661940514c90c9636e82bd0cea1dec6d585e504d222a46d843098012069404e801f010e011c15e8137065a00a40c0867500761b746d4800f0bc21dec2f28269067e287c0ee8a650a8a0c941848208865b069404e801f010e011c23d8009065a1b542d88d171a261e82196c1810012069404e801f010e11ec0238137068a0d1c1968ee8868f0af4a0386dd0cea1dec78a86ef1e350d160d2809d003e021c25f432d8ba6367a09bc1a5013a007c0438398810712ec432400982aa00240d2809d008e079409b84830106007c014825b065a010c260914d068a0d1c9b9432d8012100c6d6425b813a01fc7794009813a011c201825b026e069404e801f00521b840048137065a1b842f0809d034a007c31781e5090611d4021886319e633c472b80e327561b2a370c09d034a007c014818109961b8416b8299028e310461f8b1c8dc30604777432d826e02740d2801f00520cb43708009a66620cc41588df00111b861968137013a069400f862f090619d423a804310c624f47788e571f724eac5434475826e02740d28761003d0cb604e81a5003e04dc0c084cb1dde0b5c14c88eb1115096e09b81a5013a047c00f413782aa069404e847b1e2e1d3409b81a5013a11eca118d9f0042076e6888d15163a3ba209bc74d034a0274023832d04b61b8ca61862f08f6508c26587870042076c7818f1b14a60a8409b41db88ea1b8419d828d03b51e1e0d2809d08f6367a3a6c1a5013a007a196c1a5013a11eca11801f0e9a367c1968ee88e9b1d3404e81a5003e011c23d94230f0e0ae43f485e51e2a3c6c353856f15191fa637291cf2506367c166823115391e1e04e81a5003e18bc023847b28461e1c6cf8f151e06294c01086a723111e1e3728f151e061a9c15094f48e9b02740d284bf88f606047894403813a0e66023874d013a011c01881810cea09f20c0c155034a0274000839903ca060420184bf0c8e0d9c26087868b0316c452a44c18052120c16b84cb0106453444481470b0220e441f889d11be122426090588f0f12fc0c081a5013a0bfc1cc94230cea13841628c39187a18ec0ee924309e247f42628611a69a082c46193bc89c318ec9218f7b09c1151e317943c897f069404e8001080600a40c082d70732508c2658547229a051c41c828d097e2ca22a3c0290a8d109614c8f308807069404e8001030211ec1cc94230806184436a85b10fd200842128231250e1e1a3f4cc350f0f1b5431d82b123a2337427883b68c23069404e8001030211eca118d9f229a008441c90f526663c5a201c1a5013a00040c0847b0806174e01088891e29100e0d2809d08f6508c6cf432d8042222468f840283030cb4a2581a5013a0e6433a81810f0d0cb604e81a5000215dc2e9847b2846088c1cc87e9065a17840f2889f19e23bcc67980e320961b2c54494570c22185c26748a781fa2cea44fc09d034a00042e9847b2846088c1cc87e9065a1d8601487608ba7069404e839908f6000411185d30a363ba244ac2a114c1038601180e08013132c004488d80ba2c9a3b6c1530ed914fe7b2853e910f00ec5a54737a8121cda14dc29b15691fbe38387ee894712a425144e185621382440c2ff167d21f626195628d031bec340486b8b22178a424c67921110ede1db8f74832b446c0ca48378296295a3f7c6fd13451fa62e987ef1de21fbc33a8d9103021e1c0c080430906132c0418e571de618bc7ca889f2405174e77487e91a2e3c54a2581dd054a21e42f285d30e92265c150916d1e051e1e0ee87868fdf512c03f47e9a8961bb23d0d45319b91e1e50f82b1248628749ac84e08e9b0984a7b46cb950e412a340c6f30df21bd427a8df08c674ffc7d28be48a8b0cf419c85f304620b345638f2e8a83514c594447b82ea4fdc33a95ad1191104e0a581d287cb1b2c9218df1213244fa0bac001008e0e641f28413099639fc74c8cb1196a3a7c2a086d50d023a249cd81750c6620ac7538d7b0c7627cc7a488a519c24daca9184c5249e13e427185d50ada148c47785450a0a07ac3ce89390e9a1e1a209c04707320f9425a94e509a21b7c2be43e58732011c000841308f60f9473f447b882611ec24ac4951cfd121e2588051169d104e23d8e7f090e009c2658ea1196232d474f8d7b0482104c31d8b511d1223bc54b8cc288f711ec75083e91d4511ee33a839308f5121e33a89928733011c1cc84870002150473f87e91d1218cc3d08d7a8fd3178417f8223001e32b429f47a18c765044670854f098915062a080270d021d766578cb31d462c7474446818bc21fba2a0ce7d193a32647418029163a018473c453f998618ec92184f11fe9121e1cc9587008e0e6400084871cfe56a46bd8ea31d4e18bc14f86a9106d121ea1691eb0b223f2c229cea30bd63a221ccc0470002114c73f839907cb121c1f28e99235635ea1ccc0470002114c73f8399092b50dc243cea11d32474c7444399873201fc74c447b9cfa01fc1cc44538002011c03c8e7f1d4232c465a8d7b08260fa47448ea30737330c11cd25507ad05fe2549322829f1b947b440798cea0862023c53f00f2011c0bf814f00020e6c01382390c66114c24a876102ea50442bd8db088a70a44976883311a648ec46f953b08a651449b58f390b9a11ea229d4511e5508e61cd802705ae) (ReplayFast.packedGroup 6 0x32c08284f31d6633d4011871108c6490c777422981d208a2155cecf0d56431450442a78cea2322074c0030012132c15382ab01d23a1a155c087013a05d402e80030cea4fdc1068021000600243ae42a78042000c2658105240a118c4498e1910420b5c0b190f51dde395c2988f8b1de60fc436593ab1d6505c636f8f6881d30b5c071c4b9028d02de5878d7319024ada001c0e3016e13046d680e9187a0a9c2f082ff02e200241968002816f027405b84c101c603a4323807f1b3d0a9e04e80b70982038c07484be82e305c461840e981d2178416f800281d3000c07184c127ee36aa073c4a909fe0c92071c0e301ce041405b80210006132c04e92051126386441082cd02c643d450f807f08ea398c825942905423c0a071c0e301ce041405b80210006132c33a80e91126118c70c82cd02c6324473383450e6503a6001803f02f61374071c09d016e178400780030d82008402180e70012132c0718e63023a2d7a071c0b7013a178400784cb01ce000c36080e91e26344468a8105004207942988e1901c6057c847808881d3027405b85e1001e000c36080e729f614aa001c0e901ce000c08280b709960b841e182ab054e0e6423a863b09f50e6605b80030042010c0738009099601841cc811d2416058c73242ab87860b8407480b7073611d431d82ab0dba330c33785b50e5247321e1c2e101d2039c00180b7001202742f0800f023a008402184cb2416058c73142e181d2039c0018105016e0024265809d05c20f0c1cd84750c760aac27dc6dd198619bc394855b128911d604e86ec8737039c0018105016e01841cd42e1854e0efc95a815309860fb4144801505c10f0e04e80b70006178400786e301d2039c1e1852b09f614c423a452ba432051478144fb998616842d68f65013a02dc2f0800f0dc603a468c81eb08e90f0e1e1809d016e178400780e91e2d0f0e04e80b70006178400780e901ce04141cdceab21b503a6254803d07360a9c0018545078619d424884930e5e13cca8b8b4d01d2256a1cdc54502f6039c0018105016e008400484cb09f640ac90c8e1902c639ac648839b1ccd13ee0018545078600f40bd84dd8cea0a96254895b264a19e49b8849301f2137439782a4878700f40bd80b701ce0024371917d096a4b1c24883c3097a02ac69b8a2e878700f425a849109e64b1c2d985a3020a132c90c83c3096a19e426784ab0ada13ec73843c38cf207ac29542e1854e02ec95a8e530786054c1df84c30a660b843fa93d305120e2493b455b859a224a2a2d4e70952151405b862f0c8e000c26586751d9a256c9b883f1053e20cc415814711a600f4992849301f2458427985910b0a4264282927d0cf6148c2ad867d12321f522a2c0b701ce000c082802109960fa486d84631c320a840af816314dd130602e8f55000511ee33a93f7119212a44ad924309fe30f41924257811a305c9ee4219975604da001c003016e095c10c809d1b5636b48be84be88eb330c8d4846e843302dc04e867504324ea423a42578006095c05b809d08f612fe0078d9e88f702dc073800304ae361c948882b187230f423d862f096a00f496384910b4616cc279913f212e490c6d48a5b2ad511ee0018daa84af02dc9d4809d04ae11d60078f1484af191c937400388ea095c2f080b701ce132c31d82ab0dba50dc661846f0b221ca49a2894507660b346cf9201000635cc40a8ed888eb095c2f0867502f612a44ad803d264a124c2798239094614141c288c0847300f424986790471095e05b809d00fe095c376839987d23b1212bc5e10cea00f4254895b264a124c27991610b0a161c074cbf10a0a13142a784d081cf02dc0438009013a05d407380e9001e3a6c12b94071d39095e00480e701d2027405b8399001e3a6c04381751956329c0f294fb112a3a42074c0b70732021c04e817501ce002412b80e8880748045ad8231030317842c891150301095e2f082ff0446132c50f8cc3059a16447a28839113a2134656832c81d30e642f080b700860174043809d02ea00ec0738009099601fc74e862f0d4e0774201823104ae40fc5ad80e91042207c09e90f51e92412c7a282a1059a3a44897835d28a6190c7e480da880700eca2b91291d221644150927c8733039c05b8087013a05d40048403001e0e6209bc259026e292a201c0b7010e02740ba80e705fe088c00485e108063d54613832d9eaa1b7401d81dd19ba0cb498e80e88807039c05b8087013a05d4004807f07333d546bc40e7816e021c04e817527ee0bfc11180e6868f14cc29a934d25150d1627f895a865b00ec36e863b19860cfc50f8cdd08de0b8426285bb0b5220543818d7c864b44f4875430994f64d4c1c4837702310b7e0bd80e7807e19d425493251192039c4ad42a5a12e1fea128c927124613344924229813a000205bc09d016e28a400041378dc612ec88181368303164443593b10415029e7a38005014d02de154809d016d04de12c803b054a0774a2b82df0dd642dc556404d8dfe1624026912304a1016e01d863b05620cfc50f81dd147a10e450e85a90b760bf4a2b8209070e0dcc11495b3008f1c0c2624009801204dc0d2809d003e021c02381810cea18ec158833f143e016c26284390e62129c17e84e3070a141209bc137013a069400f832d0052021c0238009030219d415e83090dba))) (q (q (ReplayFast.packedGroup 6 0x18ec15a83bf14e2089495c4005800e0124001809d04520004002802b0006001c024800909960ad431d8e57131e058c986882b098a148c053402b805e121405d81532452054c05d80cb056a0efc95a8a71257233d422f82ed1629001604e80010056000c02480071dca051495b882b1e8e3d24265863b1cae13140b192810a460012015c09d000208a4003804900063b940a292b710562294265863b1ef63bbc2b8816f19c208d47c54007818a00ac00382d701c6000c00484cb0cea02746d6809526c605440ad828d1cd63c2c0b1844b24e205a449f89c5097605b20f7c1510129076e29890bf0ba103160158007009202740628001110639ac05d88f100560124003809d0002220c7358d371a6a03141b18ecf25da474c4158f311e92212c12b41b58176163c17e8385147d0316153802b8056012400386ab05ae038c26581b526c60254146815102b6076c15780c483b7519c02440c59c9a031475e41b58d560b5c07c8b2f249e361c41f809710e62b3207cc15f02c605bc6b992891b5100ae00386ab05ae132c04e802b00020a6415582a4805701240718003013a1d84000400780063bcc003906f01c6000c6c89363051a0124759942100563bc2003c09d000208a4017800300123bcc0038eef01f205143ba898e81f3000c01780071dde012490192b71de220cc25d88d301420984a2b8ee5228205c477b40a190323aca003c003009218bc265857111ae395c00381451dca4ad49d585231d6655ac4c3400791ae395c05d816f00524adc9058833105620c4003804110be55ac8308a750a4606d40ee92b501fa3acc543859d03dd01ce38691608093038c024807301f207fc050857f1b3e398c2588ce1234a155c0b640a18142012403980f903fe038c0ed41ff8cea07fc1389363285a12dca8c427181c6000c33a8639006a5004254932512b616f42d39323084209bcaa680911886288c47641ff8952256c33c8e2d0291076ea0b82c91b3636842b8816f05b615fc6b840738092000c33a809d00b6028402480f900e6027413f800081f3514402440738cea00f42d784a9264a256c9f593710cf2124c27980f9012201cc8cb404980923c5c02481db01c607fcaae8d9e83ff01240ed80a101c63b146cf833328423c52024c1db0142038c02481ff1b5a07fc9fb809705ae038c26586750d563674225829724e2057c0b188c9251235ca051d401264a256c3ec88c88093076c05082d701c6000c0048675013a01246d68095096e05440ad8e6b1e1605b422589c5014501260ed80a10d5601249b18095096e0a345a38edd00fa01041188404809302840ed803501c6361c1998dab096a4b1c151859109d60124a838d9c83b70284071800304e23c5c0ed803b013a000416b84cb0d560a642f5879b0556164411885470b9a179c6cf8f150976189431386df2372426a0edcf17013a00040ed80271d890aae46c88e111be43d443a92bb24ea0232152d36d0a8d09c633a809d000209c4ab885910b5617ac15393e51a6a34dc106913e84e30274000800904e249bc00182a50b2217ac153c0e31b590a96a16877284e300f425a92c7092216441b184f30bd634d47678d37223209c425e8a2f015509c6013808f1056490c7a48257ab463caa05ec03d27560ab4a2b945307822a2c3af8a150b5644f480e913f017a095211fc0bb02a60efc1f683db07120e0c3fa40a18142000c774800301c612346c841ffa6c650b49f284b703fe3f0c03e40a18006028477482290006032c33a8cf501d108a600180e31b2103a6ac589928143000c071809d000203a477480031de64fdc00180cb00120284114942d27ca33d4778898f0b2216ac12b913f07822a1a114c0030196038c23d40a1a7ee00ec00180cb01c6132c0ee93ab14ea2a1c7728041028a02344158f4901420a9c0af92430a6215ac84c8d91227e4f92074cee9019619d401e80e90922124c2798cf51b223acc3b79119041b490c4c940e9896e12d46cb8d8107d23652071c0e9013a0a94074800301c619d404e805b02e903a607480432556208487a80250996041470c816302be2bd411f80e30006027410680010afe08a2106d2b7027a3bbc8278e5681c7083413880090996027416b80e3003d0a96043801e84e3002410680031d11083607480432556208444e90f5004a132c0828e1902c6057c4148af5047e000c004820d04524a247774229800603a411f80250996041470c81631cad08360128483013a000495b904b027a0a345a18a3107c23e4451c8270829300e42d7940109524c944ad937109e603e4039850481d3052404e80e9003d0526082820d04520a9415582df058e0522155c2a5229a20fc4398229041a0aac16fc2a5020a0cd41068ec482930b245608f030292398a155c2d7012e3c5ca888f02854b08340018ee8841b041415282292abe08341de83351f7a3b32106c2a50452557c02e80030cea0274106800301960a94114955f00ba132c7598cf52af6008c5a892bd02c63bbc1eb85311cad0a96001867504520a949fb82ab05ae0ef48a6883f10e624fc79890c5012e3c22155c097000633d406582af20c6077409e8151243204841f28eee854b08a408282a505ae453419a883f10e60aaa152c03900060b7c065805d099619d4759957b00462d440b182a51cad0b7e01c92c70b4612d4248872f0006) (ReplayFast.packedGroup 6 0x39ac79880ab020a09140b190b284cf1344a848299298a2694921947d1b623fc417d42599bfa4d947014247809202740a983ed27d212a433c8b35012503160d580498006096412380491b5a37fc05580c48093012413382990d7a23ac4178fe9262255846d542679ace00949889263104251d46ea4247aac2091c7988dad1bfe3c5c8e980431d9e45942884247848e01266f980491b3d091e13382990d7a23ac41782471b55099e6b380252622498c4108dd5113a1dc43744259800609646ff8f1704ce4a9c79842679a6a34dc8e985131d9d0966079800326d6338495384b10e8209641388d1304cd09c614c88eb1a62144c711425998ba0962133ce631e2a4b2441586db085e144c76242599be637046fe81630b2a1904289848115a2095e2ae84c481e750ac0a980bb245202741f6802f26d633843a085dd01e614141c58533249502f638e80bc846b21540d9422594a21cd45164219882210344b1835312a1056e4af894b0626255204ac57321d9024e9f584a90431012614c89a4801712bc35d84af0829000e00080491dea012404980031bc2056c6c8802d012a4d8c953813d1de24e3c72b816320de3bcc2ca828d1d663e4482d889b0a463d1c091800b1f0607d6118930482b73bcc02192ab15ea2084777889d1f2207d475940e78a9e416a065c26519c1012604980030002032c0248f6b1c01012602480cb855200046ff8e011ace010c9558821113a3e443d64093800600040498ef51bc23ba40658095254e08cc9f284b7202e490c71f8ac527462fb40ad8ad48197024c0018de11dd200e40008ef5019602746c8810501ce3bbc2b8816f281620ec7f488ab09522ce49928ef109d6233429080671dee55ec2fa86cd016e2b4a073c0931b22041402180031bc23ba401c8ef300023bd467a80cb01ce3bc425487b12a123acc1128ef6841b46941069446846712dc269820d2a8508b659c80b7045300e4a0084a90cf24c94256872f22c24234ac8858502a221241328394844b1acc1e641f5812e23a2073c6c901cd024e0018093055237ca0d3c03d096a069a073c4b5258e124439780e68127000c0ba800122a23802001c09300063bca049c003009a4a9400184750006024c02641a7a58e55bc248404d80023cda001c003034e01340fa41ff9d722cac77f41f5800207d409f920315dd07d609b800103ea07fc7788e5711d6293454341ff95de2cac75941f5a54e04da0d3c003005201340508d91008604149558821018a436c44e813d16c22d0a026cb2d0007069c02680031dd2012636894468007013402481a70006038c6cf40039caa35c40018668834f01340d381ab82f606ac9f284f3096e50b40198ce100a219e43d88265018607d403d41aba54e49ba0d3c04d034e04fc0ff92a503550866268820d8d9a15f20ffc13f012606ae0628d90834f01340248e5702eb4a94049c4a9007a124c24884f30125039e2d18a2481271cbc36884cf02f6024c33c91610c7a161434e84a30aaa127a026c049009a000478c4077896201448f4404d81ce4f94a16817b000213cc0268077027e05d467f820d227905d625b825900fa2d1c49b40779eaa3972026c0e700023bd425b942d006600047e59515135216240b684d109a615b402680fd034e01f2026c163027e01dc026416d800239b209bc0011de9039e0008e6d1b5e038e09f80c58042487c04440a780023cb2026cfe301190126024804d014e03147748219018b2eac05b40a7809a01245d580a71dd2031424086d120ba1e747628f150e364a44500882b0d66229478d86cf1e2615c40b784c9045a152a062c6d10976099c7b38cb90c9a4872053c02f175602ec9ed942d27ca13d42798eb319ea4a4490d863d10563bbc2628f4903d64834020911c809b01245d58001009a029c09b8eec814f4fdc243404d8092000478c8bab00023bd425b942d005e3f2c02689a88093012405380c51dd2032c05b40c5814e01240628d8f27122692062cf7901960312053c0011dea012602492a5014d02de34084a927d21fbc33c84f30cad029e0008f1900020c246d78001020a436c1508f0c8093012405b80e3014e367a071c17b018b00f425493e90cf2124c27a84f32436549425140b7a7f20122053c0430042430c9488ec4812705ec0494077853e3b42024c001009220bc7f48ed1035636ba024d2911da100261f890f707b1000e08284fc8003000404e801f010e05d4001867500b6000404e801f010e05d407180030012012474c80290eb90126024942d0b22114a024cd751afe17ac2c89570800f025401a942100ed0016073895a8003001ca798049000a027400082d7000e038c0018009099619d405380c5016e05a615a92370c764dac258805119c212947c584e3076e16349f68fcf274903160538049000a02740008883000e000c33a805b018a05a42b8816f2b4620e441e90f520c24e6c5578e4882d3220c16b84b11cce4c8c72f8e6f0d6208ca062c049013a000416b80e30012132c05b40a7800e000c33a809d0056001c31d809d0002001402480030cea016c7bd80a7018a568c41c90f515524bb2062c02f05ae3c1c14d844b028a08cc97686a5106620ac41888731e92418418a8f7d008212c4a91856d14d1029e00380e3014e15c40b795a3107220f487a906127362abc6c140a78c763dec6d4402b82a6)) (q (ReplayFast.packedGroup 6 0x1e04abd826f129625cc350855d289a25d4285891a80df18d4362918f00de0b0416c887d252a1ca492b404f805e02ec0018635098a14cc362918f2412013c0798d05254e3384258805104fe01ee132807b03e20d1a027c00301e650dc77240499b3a2bd47814015aa161e341468acb25a5002e2be95008007000c00580150092026c02780cf019a14e422580011b5e39b469d8d3f13e204140a081b310a63fa487c931124863ccc0d38f18819b112c06640cf8016001c024409b809200d40a8809b03b6033c001810d0896002c066c0011b5e0334796410d802a002c02740cf83de0126001800b002a01240678001165226946d740cf8016032a066c1050ae205bca0592130371012600180010016005402480cb16523c34225802f02ba43f417f809d011a20cc418887320c2033473681630962014411281b3204e0b2c07e84b3127d033600087b51cd9032e0008e00809300540058003000201240658e010fce00047008b290a620234419883111224184027844b019a057c0c9818d036e15b48248d3b11ba121a066c0bb005e14c400093470ad60d2c1d983eb06a203741e384eb00a22acc0ee81e31da244fc12340cb802a002c00180011c022ca43f3804f000202fc046883120c201de845816f1e59013e0008f0c809303f400a800b00060bfc000809d005e02ec08681151a76380469f80f91e1a1f9c225808d106241840dd81b3017e057c0da9347078a0e2c0f087a7044e013a00ad3870016000c00a80010091005600a8076816f12c48bb406d9c3e380200ac00b0006000400a80499c0236bc07c89a4802b012400a800b0006000408680b7019e4f940368e6d02c6255c79b8e0101f23c6425d88eb1e65031e2288f3a80db012408680b7019e4f9400a83cb0016000c000809d0332107c2218435087601b42b98f371c0203e479d8f1911d612c40b88f32816f00540058001016e39b40f48e00816f00541e5800b0006000404e8199083e110c21a843b00da15cc7008e6d027e2524489893280db14e40368451019a26f2036c9b913ae1d8c3d44049802a0f2c005800305fe000404e819b009202fc05b93092b02257417e857d129e1efc169827112ca244c4a9823f129a0c0c182895500da257a05bc0b70002002c00a8049013a066c00180010196101c1fd841112aa254c4b18219278e0ed205bc001001602fc00a8049013a066c00182ff1256257415f80b70afa068406383bb04f20a04ad0894d26b20a4c76840c78f7e0454086802f0796254c4898965158625643fb80c7082d068604e819b00921efc05b83cb129e0b4c0d08ed10526253411f895312262594138c7f70fe62554185895e847f466c1fb83fd07e625944a8896312aa0d4c43d929c83430ab4065c0f9129900560a980bb0016000c17f809d01964ad41df84c327a60684843828b047e00548ef41a1887e28dc1c282fc819750ac04e80cb2612054ca2693928197032ca1581a0848f3cdc7008ff91e31068657e8ce0819750ac0a9809d034214cc06540f99e6e0a6470040cd8aae338205fc5711e5902de706813f1ced01260b1816f1ce5002e00182ff013a012400580b703b20bfc23e85750f561b34483843120f611dc1b9839f0756202405f92430b9502fe17f90b1148e220416580be816f000c02480f90016405c05b91ff24861e5c502810500ba3f0449080cd2612434c08d8f0b1e1e15cc35b90ec81f3002c024800305fe02748ff80f903b311f439a86cd0f5615d4a8485690ace125c8a540f9848e002c024800303b2281407c89cd04e236ac36489d11b621adc6d64271a14e1ad435c8dbc848f002c0f9d1a526d63384a23854f0d1a131205bc00b0092000c0ec8a05016d0766366857503e503e62b98db0816f47fc039c15d21fa24d2005c04903b2002c0908072801703e40058247000601240ec81212ac2017417f826f090255f44bc8d8d0f75002e0ec803501f2041402e8049000615c40b78af52816486441d883d027a3fa48308ba30372112c87c800b27d20db411480b71535002e0058f0483b3000c02481d91e0e0bfc6f180f9134a37ea0ecc0f900060414024857102de2bd4a058839107a43d483081b908963c2c80180931bd503e613880f903b201ce9f4940106da01cc11441d981f209c4024800305fe220416581d905423de46c4826f1b6608f44b341d9835603e61068da9041a36b40b7857104e2076410680350092000c17f809d1b3a0b6c6b9905b0176054458a800b261256047e284812af6513407c41d984e2012400182ff11020b2c0ec82a11ad236d46d088191b110a8617f809d02de25348668989089636720ecc02f00060124440936b19c24a9c0ec829b9d9637ec78991d31e510766953857102de12740ec827f053605140468fe1155d0a6e6ea8df31eda37f213fcf031bda3af48e98f0884e3024c0248121009209c4785800304ce36d46d28add1ad509c6049804904e2048615781dd20c6416c0a8812084e3000c024826704e20bfc54382971ac909c6133803b00920774138815d013a066c6b381e91ae509c653a8d671b3e2ac46d44267a4b23382024d387009108a659c8228848f3c5c57a8f2a81f303e46d58d870b2e2af2062cbab0a25012602480c5048e000c7bc803d27d212a433c809327d613d4279849309a2542404894c50c7a15b412c82671b5a) (q (ReplayFast.packedGroup 6 0xb34485903b06ca0f147fd4149906a29dc0a44151851a0f845944149804a20d4414904b23423ea414688a716510506012800308c20a649998fff23b6436c415882f09d6164407e8f491fd2468411891f71e5200ec48592f51cd1028604e802b019a01fc02e814101423adc8d580e31df902860a0809d00fe02820a0c09d00fe096c111810d11463e544268ef11dde33d42c886c9095e4ed42eb84c923ee2a2458480590c42051c12f86f904260b342158754821b009402188351052412c365806303ba0a3444c40cd9bfe0334015805d0006050417f846124c604347664141819a00ac0218003029215dc84e80251bae12244518829024205020a4c0cd005601740a493f901c712bc07180e716110526066802b004a375c24488a31052010c6ea8f8d1bf905066e78f8d1bc903366ff802b0006033436484af29da12bc8b384f900061b2433c84290bae120c7168b0909c6010c6fd88370992370497a88630a5205cc41e862d1172153434e40cd805603342308dfc82431b44a7740cda54a3782015c0bf005636b2062c59101c500ae062802b017e000c08f80cd021b12bc07180e7161203ce2bb909c81cf1be48b440e3895e10a42eb86c923ee3d8c31040cd80560314001811f017e033ca5840c59ace02fea118002805700ac6d6802b017e031414c88eb0199033e14c88eb1b55033632091050b2230f461c8dab23ee1b249da904504be016497440c58006047c6c840bf9ace00ae00181dd006212c49c0802a809300940ab835d0652284c27580fd2319000e001800100923a9204dc2b509d1012604d845b0091029e0109003048a2ada04dc09b0006190482d804f1d41026e02484a9237a026c82d85e10952024c268854f0942127c008858522c24c9204dc4a90cf200fc87585ab264a16fc04993eb0122286a024c00300923a62027c6c90bae12bc24f869d17e2468a024c04f0092026c3628a07056e4a5439493631fae0f7482d8641231e000c6bd8e891d4200944ed91910b423a7c73f81eb099223bc533409b809e1b140248a07056e16449b183dd000635ec22e8e888093029c04d80bf014e026c00180491b91026e02786c5254a026c661846f1f2e178403d40a7809e000c6e480c50bc2029a062c0031962125432086c5231e031466e404f8106013c1ee80031d1235ec75192631cfe031e04b8120809f020c027809b017f000c7448dc91af63a8401484b9134e010c8ed882f0b223fa489b91f68137000c04e93f91385013e001809b0006027402740a780064a9c750409b9d12372475184b911d5020e0f9820c80933a246bd89a700860122037c3472351013e74c807f1b91012612291ac802b50dc03f400b8e921ae4506400380060054024800b000234ec69f81488017002c00a804f00060124037817b095208e2037c00100da029c90c8dae809f012400180150002013c4c94049802a002c001804900de0b24154816d00023c6409b8163000236bc786810526220504225823480df002c00a804902da00040378df901c6369a037c015001600040368049019638446d740498006505c02480150016000c000806f0976098c04193230ada01b40658f19000239b495b883120c200040b181b7018e3bd2037c0030016005400094371e32000403680cb256e20c48308ef511ce39b40b1947109623c349b892010b22192c7998ef523a63b42024c06f002a012400a802f04f901bea288002802b000ca80800308b601bc0018575002a1b1431a800b013a026c16482a9098a490ca3e81d90a9e1a742eb8a070c1e1b142278fe5252a0b1c877809f2af6171204dc06f000615d43628635013614bc2a785510d3a175c2ed860f019e19ac05f806f0aea002c06640bf8f1e02fa066d17f0199033e001806f0aea18d4362809b0aa21a742eb860f0bb6153c297852d231e002c7a6878109360334067878f00f61c4401d902e819f1b1415a9294819b057487e893a81373e24001406f800653cc049956101360274005819b00de43f40ae892a8137000ca80857d0016000c36286350f1a026ca8540bf8d8a18d491b89fe814b1b1467080e72a45026e33582c50d5901ee39485850b8d01de4f684c480df058c0b78e6680a30ce419e82eb049500ae670849d26d5002e001857f00062914005802b000600f4ac384a927d219e44ad849309e638b4129404f9a7634fcac5402b8016000c0158a450093000478c800100922bd47964049800236ba015c003148a002c00180010056032c78c8145000202fca1b92b71062418403b8ef48057000c0059437000202740158f0c8017002c2bf80028017002c22d80028017002c0018635098a148c9048049009e36a46fd8f13028a3842027c57102de013c4158051028a486495b8d9e80a3359c57a8df28093000c9048635098a148c299800b017600bc02494371dde482431a84c51a5614cc362918f254e3384258805100f60a6a024c0030ae205bc0248145009e20ac42792b7286e422c774404f89921b147a488a5014a1524166879d24cd01261e580030d8a50dc67084b12a4637842828283089624e4567400b800615fc00540158932000a005c00308b6000c31a84c52412013c0248da91e0e37ec7898015001501260018635098a013c29985350d8a463c904809d02de01240a983ed00de134ca80857d2a161e3416292d31fea) (ReplayFast.packedGroup 6 0x24432d94fc800301340278059013a010c00480011dea46bc768409d80b20124004809d00b5016600480011e320164027804d0012000404e800f23563b4202cc0030092512c36e804d009e002400082bd280e3c643bd8f331e7609a42f285f313ee00ec0e681c508d2100c99a888e809f0024001800102aa3802026c009000202fc6d74049809a00040048f370006013c2bb8049019612d426780910cf212aa027c0490196016402794e7096a00240008679007a4fa496384f50b46038c801882b1e923cb4004800300024bd49ef815f1a7619b4736404f809e00040048dae8197000c02495ad0012012401e80a791921402027c04900122da40014049809201360aa80028093016405f80010012013478c800100123cdc3bb809d00020024001807f0052206477a86bd0532500c419882f1ffe441479988911fd236bc76884eb0b2212bc7d491a1007603f428a82311216012497f87971e1a223c48483510af60fbc5eb404d819e013c004804c809f013c06580590006047c01480090002508c05388191dea1af414c9403220a20bc7ff8f330b223fa42758daf1da21b7c8d08fa9046203f428a851717b24bfa071c009026d032e02780590196033e00080091e31032e00480011e6e133c053c09d0002002403f84af1dea500c79940598012032a027c0030aee0004004800300b213342bd804f017e380478c8001001234e479b8daf1dea34f47968f3b053213248ed90db13c6081c7ff81470b36164c08481010ef205dc27682ce80b3000400480030aee15ec027858329ca016479b893d0f823cea02cc003288e0004004857b2372027426994e50c3e4ffc7d28a270eb23ec4700837306e2016417e80a7060e4bfc0ff8f00814f00240008eed1e4a029c7904059801200046cc8da7019e36ea027c00900020274700807f1e310026004845b009e002431a8003098a038c3b495010e4215dc2bd941b28e61d2c02c80da81c718d426286c50cd6540436286350aee15ecad2860310f901660a581571375013e0048635098a013c004800300b2027e36294ee80b30024a8080090d8a18d4001857b013e052c0ab80590f0a19aa062cdfd0b32375202cc003013e052c0048059154e3e2a02cc0090006027c0a586c502ae2672028c2ff0446038c7a686c50c6a463c2dd82bd0d8e1fb4028869d092e02e402c80fa813f0024001857b0d8a18d40628433039a028404f8f7f0cd61004204955501b5027e36286350866463c0b19199013e0aec0a440a18d8a18d40508f7f0cd60c8421b8426814307342bd81630142466415d410b8e561d2a062c0090d8a18d404e8003021619ac7bf857b018a0ad4aaa8a3501b5031600486c50c6a0274001810b0cd605442bd8111018a09bc0b6929308820c1c13783f882db000c0048151022203140e1809d0216000c00486c51efe109c13c89b50af617cc1378ef70be2056c73a81731e7d03160048003013a042c06241638d8a00ec2dd880306ba08145219294821715ec3628635231e042c0e786a102c6466404f88e302931c9c34e85db0291058e36286350d42463c01d85bb27a2200c10281f9252a01bc0d1410b8af6042c08981c302c605b47ea89b501c505b63628635231e109c34e85db0b8e1bec97441638af62a8401d93d10d8a18d48c7811302164ba421341518af61b1431a942302a2073c0b18f7f0cd60b0451a8a9301b5058e2bd80a111c62afc363919882a30bfc11186c50c6a463c085811305d21a7c19c833b0bba0af496240a185fe088c2bd86c50c6a463c21387270d3a0bac7fd85db029228ac397809f0e221b1c0508e168293296438980da82831da415a879481c72a9c7c440c585623dfa004c00302aa0022015c5971e09002601580092b5a000a01fc6f91b6d00260158f7900560024798800309522404aa693651e710026015810d00560314071803f000600243d280a71e51002600194231b263be400484a91d6a240431993651ded00fe01584a90cf205042648003018a508c0718149053200fc801814710560b347a492f527be057c0538f351a6239a4320905b0a6614d44b8832505961e5c784826f2afa2d1201fd54d0006508c6d88dab0952000ca11874917ce024401f826f2af625fa01fc4a90cf200fc87593250b5616fc82d84df03d60c946b983c115be36720a4d54d09523bdc9b28ef0828300ac00184a9120104362eb84a281c700ac7bc802b000612a4480954d04b10316a86802b818a00acab08f151e2e038c05f8d9f014e3ba2071c0bf0da2135478a8f170da2000c2bd8f1b0e921acc6cf800901c61ddc52994bd0d15038e2bd851e819b09bc4bc40c5805637ca050c469057222bc028402b8056033405080e30086031408681631042456c767410d8292228c4268591021a08c412291f71e6104360a488a3004a010c0318b5b104204f487a8151209503160018577013a01fc0128299266603147ff91db21b620bc275859101fa145c28a8fe9234208c48fb92ff276227e2071c0a10056033404e807f1de6027403f88191d66000c2bb810d11463e5484e8ef08143027401580cd00fe009402e80a10282058c41091a101c655f20b1d0f506c6412a062c05d1032118414c8ecd018a476a0a0c02502820524451905909d6058c41c90f520964adc09e815082c73cac69a8d370076000c97a91c31cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x31e463e8e3901ea03a471740f5800238dc07a86d91c7a000417f8675282e36fc976883310e604a40b48e288253000422689bf063608f41668a1f1c3903d60008e37282e36fc976882f1f662654158918b1c390316000806b0136031471c84bb0daa277a062c06b289e34d469b84bb2969026e3529446813334cc756406b80d603d435586af1b5a561c6d5406b800235bc6cf80991b561abc00d806b013636b46b394a711aa21d494f82cd025102666cf8163018a00046b7906f1b0e519c6d68f6f0c760adc7b8801101320a24337812b015903166cf8d6701361ac46d886ab1b5a05bc976882f1f6620cc448887302e615d46d484c702da058c062417382c613520b7c29502863672062c84d000216446b788011af630e461e863b013a050c3358d871b3a3b643bb80c5260e0e720b6c09b0d5636b40408483060a19dc976863b105648e426241638d4a1b5404d8dad1ace519c8378d8681eb00046b7953d00ae00046b7809b1ace01ac6d680af059a03d442b8873025305549c38acd1af503d60008d6f0136359c056815f0ada05549c38fc11af649b46ce40a184ee007204dc06b1b5a18bc00d809b1b0e4a4493d88331b56234c7ac92f30b224f646cf409b80d636b400d809b1066234c7ac8591014255c46cf40b584be4f0a050c00100d636b400d809b1066234c7ac85951b56164c24188670e32164446f8873105607943178c39187a30dc61d8d6f095e1694a07930b0bb2028418d831f059a0b44118891501ee02d41c6824910c203c46d890110ef2367440e84d9166503c636f874f0c5502d60008c39187a35bc883922f1ae61dfc6d440a1800235bc9168001088a35bc257940f0bb2173498587770c5e30e4ab486831b521f1c28187af1b61026e17f86bd011a367c000813d187a35bc0678ed90a7a1cdc6bd406b803603c40008d6f05fe02846c380b51ace03d404d883310e60c6c166806a813735ec31d8c39187a4bb45808d9f1db22c3c2dc809a80d718ec262806b016202bc15a812881eb00040508d8705fe35bc05a8d67004e18ec262806b056a367407a82cd016202bc094d173003226aa07ac0011ade30f418d886d21ea1cdca198d728143000461c8c3d1ade3ef450f80a11ace0b344b48d9e81e3006c33a80c51b3a03c416280f51af620046d8833f087a266c3cf87d31b5215dc4c840f5818a367422881431b6103c600d8d87018a367417f82b500d50316226844b1b6220046bd40b5856e01ae4ca86d52b3655ca00dc67500d602d40b18dad0036361c148828f1ace36749c881431af611446d8401b8002058c6d68d6f187230f4222828d1f76359c14a81731b3a18fc31d833f02860a1c21e8db108a212e481083ad075e17cc4b08663003502d614680f1016a03c41469363018a31746308129006212c407a4129851a03c49b1944f0cea2c6c31d8143098a380c2288dc9100a02fa062c28d01e2012c22282ff052204a455480c520a6513c0a1863f0c7609b4a4f8ed3098a0ebc22889850be6280c25c84cd20e904a633a863f0c760cfc094905322e61312094c4450a320f049a780310096077400e8a1f067e18ec88d905302861314191843d1a8a139c29b85530e7a280a078c001051a0bfc33a80f080d7000414682ff0cea05b403580f1a6c636fc14a8299052238a471c86871c3901ae146806b016b4d8c829906706c6446c05a8b29053234dc5ab40b5851a4d8c1b1911b20ce414c6ff8c61052e2d5c6f6406b80d60a44025828d016a0314018888700e90316025949f051a492466d863f198902d683382cd0096527c829944f00d60a4414682ff0462087c18e863b23a221b42628847016a2aa413691e702860ebc4c28ed313ae280c3cf85531d9502d631d84c50a46419c10f905302be00c412e81dd067e143c19183b3026202d40948c9080d70a349b1804b18ba3184756944f20a6419ca4f806b043e18ec26280c5289203c428740c59be60bfc0628b1b04da479c0a183af13a2273c7018fdf130a2582035c04b051a4d8ca4f8c611d5a37cc8339053289e31740b7896f12fa1b64701806b018a18ec4bc84c50cc618344c2821480d700c4035890500e905be9b1944f1bfa08f46ea8031260905b6146816d02de0c74118817326c2359a0b9c29505223674a2b8d8682df00040b18dad1ade30e461e828d10da43d49b08d67052a0a446ce8d8707824d3c31f863b014235cc26282871b3e4c3495b84b9027a06248109109022629620b6c00102c636b46b7828d059a41949f64163851a0a641498d671f76361a0a4c1490989054646d854a829315942b181478a5e55e2091cfb70245050e36c81378c760ad480941018c5e0402093c0d901b602e4a7f41238b2a3b82088d097050a1c4202cc4a9007a0164922410994fa3b12053cfcb014d0406354911681f70a5494d40e3820a4bda067c35d007a0f04a299457055a16dc2df85ab15162854388913f20bd032e0a1812702460f440af9145162102fe02b8189253e23ecac8855d2b5d008e11d80231fd221740f640a18b7a027601d8b4100a618c202cc4f30921013e7c280a102a101367c485330a6a02ec3628635231e00ec0ef934d03d62344335404996aa1ffa021c2bd068d002655d88e88007339c6758782800301240009587007a002400184a927d2256c33c849309e6169c2ef850529da) (ReplayFast.packedGroup 6 0x11340bb867f013606ec01140018312058c01381a101e605a4359809f02e60054a8e8117013204840c98001031a00249c3809b006e0734a7540018b2a058c3a486b3053200a497286bf1142000440d867f0bfe08f404d40f38312146c079817302230054953811681e706240c98027034215dc04f80f3022214b427f81488223045c003818d0532400c41988d31eb21644317802102c61adc81980012486023403c81110986425c08f809925e6026c156908106b60d7c1dd843d1416093c105411f811a01e40d34111822e001c0c68299200620cc4698f590b2221cc317802102c61adc81980010eee023403c9357013612bc6aa859d272a133c3888099088a1f7c2478f510e4a0a2c21e8664804f490c2bb809f03123e1431d84f11ef606640879411004e05a2087c0152a02045a013c193143e026c11e81630d721784a79818d0522009c31d808d00f20174137810f02ee0ad48c3811115ce2b843c786c50ce22bac3db87230859043e35c94f3031a50cc7cd8128813f06241668577248601e4046816303e6130c296810f03423e140c9809f022e0054358805d2822115c0b4811f0136138415881dd0c21047ea7990390319043e0c4810f02aa0632087c18902c6047c17281930d6e0bd41788577059a0a6408781731f3e42740b4410f8312023403c8577254e043ca8e816901322c145838001027a075c0e8818508b1047e0c48163248615dc16681171d82005431786a9000e06340fa811f032507d6010816320060a64419903310e61ddc000831b063211143ef823b049a0ab404d41f38312058c9218577059a416c26281171d8218b431d827b002a06843548007031a00840f9819320060a64419903310e61ddc18d84450fbe09320f9c5770312047e08f84d103e312a404c41ef8e72086a0f6d57d149107a6390879080d34adc034882e83c700f42f6833127d6180496341df80ae23ec985949f01ee23920edc46502ae3fec0d1857b03ad068e23281571ff60d5c06d802d145602bc71f8178832f1fc4a29416f8ade21120b6cbc3151e11f4203840b136d05462a4854b0a4613e442084c48203054408040978f6e065c04b40cb93fa27942668a10816f11044a340a3a51a1ef404bc441016100e600a8dae806f05dc147809a803f19cc7ca400780720aa4003862f002a026c0c986ab006e05a49fb8099004a025c8bd8591002a021c00f8105011a01e40d284af1246032c12f9034812f0a5c04b8176806f0054043801f020a0aa40c98039013600dc03c86750bc243e4410889d1f2a028c04c40398552021c0f280390bc2007c05b81928073021c0b4801f02da0aa400a8099032600e425a92c70d560a4c11d81050b2205bc0b186df13bd05be22893e1063e073443882b320c250bc09e933082db0aa4a338192816f02dc00a957d0199001e33a8006819b0bfc02e91b6816f12a405b8675019a05bc003816d1f2a0914a4040cd816e17843238481034619d417f823d000e033205bc4af095202dca338ecc839f1be4a36411982a6036a065d3090232483ca0c400d9e8e14a43bf800d019500060008b20839b000440941bb80022b5a0dcc00109b506d60008be28347000471941a1800238e20ccc0011c1d065600082dc83270004713418d800236fa0bdc00118f505de0008e2882e700046b7416f8002386a0b6c0011ad905a60008e3682c7000471e4117800238ea07ac0011c2903a60008e34816f0004718409b8002387204cc0011c5d02360008c7c80fb000463b4079800231e2035c35721c20e3a009c361002500ce4e489d30a12272a016c0170022035a00dc01923910056000801b005a2eac00a8e2719ea551200ac001005a48cc03c8e2f1ed600546df402d800235bc00d91331b21006e035809b0d56006c019804b293e00b48339053223600c4aae81dd05de45bc03e8c61011901f60168033016e00c482981dd22de419c177804b293e446c03e8099022e562481089dd21e102de8339053223622dc5ab40998062414c0ee916f20ce0bbcaae804b293e446c0a6808da892065203ec0310096077400e9067059a1aac046935d106608c446980751eb216445924033800200b4018955d03ba36fc019826127ee38bc976883311a63d642c888f3041d00ce0008e37005a00cc16680011c6e55746df80310cea4dac3279305016e23c47a1942d04ea421ca298e2f078a38a45408fd08067000401680310d5618bc33a864f260a50b41188e2f20f20c62016c6ab005a508404c804b20a6419c25d949f059a0bbc0198cdb19ae03d46ea8029011620cc46988731eb20c6418d8591046201f408782ed1cfe03c42288ed28067012c0199067293e12ec82986ab0c5e03a497988d5106a1af462e8c61296903a616684bb0d5637cc68b8d131f424e6c118883300fa234c439810f05da3d6418d8e990b2211440788f1a806712ec019936881330004355862f1c3a36fc9cd883311a63d649798591285a38ba016c02d000238dc04c8ecd28ce3c52016c6ab0c5e19d401682cd000e419c062402d8d5618bc01680c501d203d493c8dd481d3165c11e83690ca503160008e1d24f636fa016c001018a0bfc016848d1c5d00b6016804b05fe419c17784b11ec1031601686ab0c5e3e4c46a887503ea0c6204dc06b0136006c06294b301d103d666d8ead1d8903a6000809b0cea)) (q (ReplayFast.packedGroup 6 0x2b203ec57d09a901e629a91ca80df185c94540618e3636347428ece80b7381c4f44059924e2484189891a80a320b4a74404f91a6514c14e8e92809b44cc0034049855a02d201eceaf009100a67478dc51d1a0b8c745400f9442001a005c057000d002657680078012001ca2881688013002408b800f000e53cc0c68079013200f401c800b01ea0414021809b00b2064c034813d027e01340cc400b8132178400394f3031a00040058f85009e04f40ab814b039607240df817700a2279c8ca809a8017000407480070d8a18d42f08193005215ec0b195a5001500a60c9800729e606348e9809b005201e43628635231e016c0b88cdc80b7001c36286350bc2058cad287490d720ee202cc079000e1b1431a918f29e606348ca86c7057a16440378061240100f600394f3031a1784a1b80c504ce0294003400f801e12a47a68006801f045c004c5e1001e19d4003808d00f2005402c895b0952017438387050012216a007c00f0cea001ca79818d011a01e400a809901ea0174082800900b603a42b89583033200f404d8043a3e20904a40403d800e1b7402e800929e6063401d82bd008602f43b681b4801f003c01e805b8cea001ca79818d0132064c8e9805b013500f600086750bc20e4a007c0070dba000433a877b01d21e4c0b14007800e00e403f81ab001d001e03e8093000e068408b807f007a12a42498591018e029c0c940c785320b0a053c0a700fd024e04980f500fa01fc0868148812701f403f81a5012501f603f84a9000e01f401c8021000203d4082800900f2023403f803d0922542427984f502c6486c0cc813f011220c4830933102ea064a03ec00101ea001c0d08079011a01f40bd807f00ba12dc9f2800f002a542427984f527ea058c90d81930ae61adc228819905324b2409f8833106221cc830831f063606dc998821702c205940838128800f01fc0c682a902aa023403c800701e6031c92181a7019a00e425b93e52676550ca84951522fe47fc0ec93a302c651f44b040cd831a0aa40c9808d00f201fc00380f32486069c0b480c7013608f425480cc81e70634003807900fe08b40c682a90326055407a807f000e08cc01c810501d201e401e81990336059c5798229095205a41b28923048a3f1455c40838c523f1452c407f80fe02640d08169010600e40798193022203a407f818d02d6001a07fc1a101e6064c2418079011a01f40bd80810532400c8ed8fff105620642c9859b09d613b404d803b2ac2045c31784c70a4e1dfc43f88bf0332148c05d86e9228605dc41b80ff01e90446041807f02d2558400440c7818e0632079c2a901e5020e03f816900ba044203fc0830132068407a8155031a01fc0a74083810602640bf818d00fe064a0c0c4b1007105fe04182a90325020e0bf8039034a020c007417f83424294410889d1f2a02620b9d423007105c636686350f1a188ca18416ba4c6031c04d414fa806064a0a4c16909522404ab68162800f53cc00381168253210c434819481ff1aac14c8021266620cc43981291062418422583d5028a431412182d5102e05ac07f81b2818b03140b44121928e3072062c19323a6026a030c13f0331003e00a81168013045c004818d29e6001e00381a080130024043800f0bc2045c03081a100fe18bc35380c5013212a40a790eb02c63e949b2406180c2002205ed2b7240220bc6c5818080c3000407a808d00f218ec6618f7b0b2253f40cc934b0131002600080f5001e00e40c9824500c2068400481050132474c034809b0d0e06d2030c1170072003c0c986af048a000407a80870c5e0a641ea80c51f7205dc05e8098801f003c0008117007201840c980f502d20524ad493f70342058c04d80070d561144149823b031a2cc4825406180c20684046853f02d101860078117000e18bc0c681692b524fdc0b1809b0d520482007c11702e2003c003818d00c20262007c1a1013253cc007818c82e305a40c981490342045c003818d053200e4801883311a63d642c88001013203d4257923b02e2293ca29809a8293000408b80390daa41a426a8163032603d42b686b108a2041412890a7261223fa094c2d1046e0c62090c29f252220cc46988250ca5029e01e80a6807300e40b940cf817602b405893d30022014c1a5843923aa2a0a05ec0bd02ae033a01cca210071047e1ac90aa821f10ec098819c81e701840c6409f8c7613840cb84c4806f18ecad240278b3e1e2a011c05715b623ea004c5e12ab212a48db40058a3a4d9a000c0010af20624004818d0046009c7c28193000a0a5409b8176800b06240008009031a009c2bc8f850326001404c803702d2474c04d810f0046023403c91db0b221e8201bc0010af25044013c1890002068401b8193004e41dc08b403790f20002013c189000200240c680150c5e008c2bc800505321aac04c8fb9297205a2011c189000200240c686df0db21b3437281690342045c0c98299002a53440028098801353cc9e781a10d9a001c08b400583120004921800502fe0682002d5a902d2023403c84a92a12045c00283e9013500060c48577004e06840008121022e53bc2688007031a551c0f84001800206240b18027034203cc0b486b32486023403c809f0326002408b862f000e063414c88eb018a001404c4009831205a43598155031a0a6480190e5105e) (ReplayFast.packedGroup 6 0x2d740f38b16826306645f082210f3e0742081c005001e1914112952b0dbe54cc12984af09863e2c09393270c5a1a940cc802503ea167411040058d4a08340cc80c30b9a040c2fc800f041a030c08185e10b1a049c112822b0b9a1a9401482cd04660664111816b000a1b640ba80b5098a3e54a68862f099a048c450828d0eee237c14486850d0645cc263879d02e20aa4233823c800b00a410680c3020617841298749016a00142b7857302610016266800f0b9a0012098c169000205c2081c20d018600a400581030262053c7664103801e08942e686a5059a08340af800b048e0174a288f8b0db202d40da898504a6133408181cd0f3e131c2b7868911b60542098c20d0d4a002c098814f84ae1822098c00f0052066401281b503c604c444241278d4a003c0148199004a532436c81270c0e06d476681e30c5e455c098c28d053e4d840a74127801e532436c82250e8a4c9c2e686a5005201740cc85e102ee049c0ba80ff051e25e2093c5e11b1a3e5482185f68187002c061412190163074129411f9002071409040839b1a0a3c0ba402980525144112820d0466002c11180832a02047c2ae84a71f4e0aaa08fcf8b0051020e106800b048e08cc0cc8485023e049c103905b010615f413382170386565c52c41278052514405a8225041a002c7c5833f0aa6157409882d2823f00a4a2880b5099a08cc111813719b900a61068029095e08dc08c81dd023e155c093411f8052002c1238225032a088c10684af046e4d4412f811909ae180408f412780761272014c00f0051030e12b84a68107020c06182a70989030e041820d2a061312041c225041a002c34b8691094e155c26a4029846608940ca820d0446030c11e800b047e090400081dd20de01740cc84850076049c1ac825921fa057401481050106082484d828d0b2223e40b0408386b240741d38083143228ac2e583c9100d049e061803b0482000411281950016091c119805d0332121411182ad28a6515c80e95350e2e049c1568233044a06541068223047a07740058199090a514ca2b8605039e0e9c25382830ac20aa408d88ce855320344d682528243048412940c383ba089400582d10076007415480c305a7029c25342d180162cf2167c0a30c8a112205cc01701720a820a3c147012d0b2e2a885590d3202c2164c16715b10b1e0cc8ecd1f22078a0ccc111033107c6a2881d3817e3e2a0ddd4d503a6075c0b181131ff6043402a80ae82c3053c0f88161022206eca688235846a00e2161cba121f10b069c190028237161c2e040cf82360962026c1a5053a062c4b74029809a00a2004c04d0011020e0268082800f033c00342bf8e6e001a0d1c1a3000d077e0ef80068147028c0034097812e001a006c00d000d008e011800683b7076c003416d809a05b200dc01b000d0af6a89800680d701ac00340bf817e001a04ec09d000d0ae65a480068323064400342b78e2a001a157c805000d0aae5a0800685534704003418f831e001a153c693000d0a96026892c854750ec00342a188d6001a14ec04d089d0a6e82b8006852f2704003428f809a240a145c04d12710a1e02688fe850b013445d4281809a24f213fc04d127d09f686c800684eb01344564273809a0daa138c04d10ed09be31f800684db0134200426b8e76001a134d0ff000d0346068800684cf4b04003426587ce001a131d32f000d096e026957a84b301347724253809a3bda127d575000d0936aa4800681db03b4003424baa0a001a124d409000d091ea4f800684870cdc00342419a5e001a11fcec3000d08f69178006847352640034237a616001a11ad4b3000d08ce45b8006845b40940034229a042001a113d495000d089694f8006843f4e5c003421b809a4e7a10cc04d25f5085e9a48006842723dc003420f809a4c4a106c8fb000d081e17c8006840b424400341ff809a42e20fcc823000d07d60268f0083e70134373405580aa001a029c053000d07c60268de683db013477941e3809a3bf20ecc04d1d1907460268efa839b013477c41bf809a3bba0ddc04d1bbd06d60268efe8367013472c41ab809a314a0d3c04d1de906860268de0833701347444199809a3ba20cbc04d1cad06561778006815302a4003419385ee001a0c6c04d08ed062e026847c8313013423f4187809a11e20c2c04d1de1060e02682ca82ff0bcc003417d809a09ca0bdc04d04d5012e025800682ef01341374175809a3ada0b8c04d1d6905be0268eb282d7013475c4169809a39e2058c0b1000d02b60568006815f02bc003416782fa001a0b2c183000d058e0c3800682c301346f4414f809a37920a4c553025a5642094c7fd0dad0466a078006822f055c978411183c6001a086d0e1000d041e026847d140a01ca081c007009a3bdc01c80011a5e3a2c0828573124a032c513902328dd03fe026957d03da3bf201ec04d007903d60038055043e02ba079cae315d217bc57340b7800e26bc05b80b081d34a8c00340e5a1a2001a066c04d083250fc20d40c58c6e04c40818710817b013474384b91b8d02d61a68006816726cc55280e51555029e86b858b2b22131202bc0070c5e015c3cf86a902dd029634d87db014a1f7c3eb8bcc814b1f6c5e787e51831026e0039107016502667848ea1028a37f2049c357023102362b9856f1d3d01fe00380530316))) (q (q (ReplayFast.packedGroup 6 0x40fc1668041015d028eabe81691d9a21444bb4091809e200405b80910d8a0812048d4511f16002c13380be80ab3724002804f00a9015e0bf8163016101560958dff025608340b280910cea015c08886ab1bfa010c09180cf02363e542ca85cd0e72173c4508037103614142ff84d90e0e073c3a38749014605ec02a81f282f7303c3ad8c5b0f0501562bd82330b2a0b3c02a412b80ae002c13380910cea074a048c00f1c01015e6fd80910a5204ac0bd84af00ae5334701417baac23802095d4511bfd024600582671b81013e0c2812b000200144d3882f1fd212e47ff809109ae2764027851501ce3a82095c56d001e008c10940df85360022027c001000a269c41988d30d921b7c43281190c023a947518ea72476013c73f40918002001425c91db0b2200d465a84af1d42474ca018e7f013a3a8a01ac12b02225304048803513d2037c111837b06f20dbc0ca84d520de05ac4b9817b061e072c0c684071319065601a80df027a06544738c5c832b04446894035806a04ae025802f205d00d608880df298202441b7837d06920d3c01a803b01ba1c7c0e484d4806b0444a60836f06fa0d241a7812b0e3e037401a822318ba335c0718cb082570dbc1bd816b044600040aa8e2d18ba335c11d92f70a1625d206fc11129821c24387834901be00040aa824927a2036c29b803b005e03f47c5812b1a6a317440c8cd682f7088c04889e9036625ca06fc11129820dbc1be8349069e036c06f871f005d04ae1118c5725ee3342032c26b08e608a202ac0050c8e12142f086b5019e3e5402185cd1142015440d85ff0e8a0194408846d04d611cc0bd822880cb010c00286b51f2a228440d85ff0e8a228c41488d3019e1734012812b00ca0462095c0050d6a033c2e680550122010c7ca88a1103617fc3a2826302ca04ac58c4055832a03d40f0805482573e5445088d3000a1ad43bb8b130256048c32886590c5a0a34149828903ba376a032c4cd01221a9407e80ed00ca010405780ad0466065458c8777203e030a0efc0f500b9054621a82a2822b04540a8807483b72c2c5e083a700b907661d8871e83a30e840fd816a839b3a8ca338e7e838713147c5869103e506d666e8dd483670c4c4e4419d82ee490c8c04185800237220bec1051b9105ee62b8c5518ce31a408d8c6282f305e401d803d030624ba0bcc0db01ae200c3978013041e00f4497416187521c7a0a7c031029e05240b04177809602ba023c1dd067e18ec023801c82eb012c01780ad015e00e60b086f1007102d60c080b482e30ab40ee860480bb01740be416b80ba05ea0b4c05d02ed00e68bb803882c34c0c01c407580ea00e208ac1150071054612e8038829f098401c4149897600e2017c02f007100c601880388097012c01c414786ee076a013c6d3004d041e0d2810680d70d2403541298e5604a2034c069000904c6463800481f303e40d34127911a001205dd0e50009007e00f8004817302ec05c4121828e160a08fc0432145046e193800482072b940cc41018b860662077c93104b1039e87c8004819f010c46540c58cc2046a053c1931281024e29d81d880ab01541174075809601d2041c17f230d010e1228004806f002c2534029874e0622002c00b006e00a411f8005001e010c26a8023895e08940ca80228087077c26b4029808600dc002800f0052002c1238225041a08cc02e8199090a088c04180f70a0a4cac0ce86f90e0e039c94680a7095e135c086857d01e21d3c80e854301261e6409040a78332121407b850501ce1c2c38386f9265605dc95781850bc64ec40778757075642c404980db04b21e6494c8273079d020e1128237095e003c00584a7255e1bdc385952b006e001410682330446135405384c50afa03140a48083276230143fc8179019d020e0cc8037001e08dc2578043044a002c253952b0b1a4abc38582230dee08cc10680a7018a0a2400284d50afa1efc262814900fe1c14946805d005205dc7d3808302421e640b788c306020a3c57b8b1f15e207f45814083833212141128237095e003c00584a7255e2c8c02e822b048e08341198e2b1f7e036a021c083006e00a40cc816f0086066a041d451030900de002800f0052002c1238225041a017400082670106514440084d309aa029c0bb80bf006e047c26286610bc60612041c0050016099c000800f005206642418083020206d416381e3039a040c0d94101841a059400082250466088c25794cd046e135c08682531f46141499582170386071401f8c1d074a036a041c0290332178409380830201049e2f0802900ba096a081d49d113504060148199090a1784240805d02ee001410681650016099c000800f044a009458684891142206c08081030e8a17ec2e684a70a0a1be438387510eae4a342bd8473101d040e05385e28203066400285e1001e01740148177090a12040058267017e089426285e12a561d9c26a85e30ff207a2002c199090a00a40028101023212bc081865b0901040e08181010052017408c8219095e06640c2825b2829040e014816e82030014261800f00520894166820d02be002ca958f8b095e1b7c30484d10496094c27c856d020605ac0ba81710f3e131c0804103800a1914112952b0dbe54cc12984af049609ec30584c31f16049c993862d0d4a06640128103033204c42ce81d10f3e) (ReplayFast.packedGroup 6 0x4443df801b0e7a1c847b9814106e20dcc0d1879680371efc0098001032a006c4948fe707fa072401781770cce00fc13d8076805f004c3df8195003624a47f383fd03920444159866700063c5c01f86a500021ddc0cc80770c5a195446a8835200637ca00dc7bf000203442f94013832a1efc009801b056600bc09080711fce1da43ca87210be501c601787bf024201c412082b300ea00144b081d900e6134c3e6861f02520c4c3ee898080e7258400284cd21e601ca03ac04b03f202b2039c4cd0f7e531430d800513c601cc36a8ea30efa3a4a039c7bf23724ffc4f292ff0f8e55f457d407185661efc038402f85661efc017407180e601c200dc013032a1efc04b801b005f15f4046807300ea001401789cc80eb1efc2be80a500ea26b2039cfe709a900be3df829d089a3a4a00dc0350f7e090415e815d21fa01cc0bb802f00ea067400d80d703061e5c0a7811503e6043439f80b281af012c05687bf039e3e2c2a9813b135901ce08887bf000a01cc083804f0509025e009819501ae04e404b80d902ea07d404ac00508a202520fac111009e3a620bac00502221adc0948451009e3a72094c7bf13aa1f0c09089d681b30ad40ca409782221efc208840f012e402c06d8a2b02163e2c0f440978f7e035c04b84110272280c2f98667025203640fa409787fa1d9404b41398f7e04840bb81930f7e01d402580ad027207e44d64075805e00d439e8075029305240ba4139809602b401781110f7e10442078139027607e62a98a7902ed074e37986fd0f2104ee3df83e30cce07cc0a484d082731c84805880281af035c3df857d0222280c0388721201646e47b9841107fa0dd406d802d054204e427b40d78f7e02da052c04b02ee091c05240d1a76e2afc058407180e2275c4ea87c5139901c60388a170fbe27f2038c7c70fa627ea009c1950f7e086c135818b04e20214014826d08120eac1d481d3002601c43df857d01b6048c8cb8005042a27dc068957c80e302e45f740138f7e065410d80290316102404283ab0752074c5de81f904d609b40889387005a036c2758123042a010c7ed81fb1006035c397801303ea01c44fb813b0daa08747ff811c83f71efc0ca821b03f200a40c58409010a0eac1d481d3177a4e1c0918005042a010c7ed826b04da00b405782cd0222036c59184eb088a00ec0fa807113ee1f8436a831b22d621b409d889d043a416408e41f5815a02bc2a98a7883a702141d4818b07e609ac136821b03a6044406d8a2b012f006c04b41d3810a0ea41d58271022215f415d87071456141a03ac75907620ebc03a40a58f7e15f42c193b70f721a5437a84d703a602920f3caf91be5078e3cb8e170c7601da0e9c1490ea106560f1899b032a26243e887d3132a074c4c8419583c6266c0ca87bf010a0eac4c589970f921f2c4ca84cd1321078e3df81e1816e048609082cb0f66135434786950abe02c20e7c121059654020cac7bf0002065405b899a832b000c00081110f3a073c4c881950f9e265478986c90f3e3c620e7c1cf132a074e266898a839f1f0c3e487d11332265c9df898881cb039400c822c8393059c54882668037006c116418986ee0e0c0c441b3897237220cac99113361f2c3e987c5132e26241978998820706640818df705223b220c2c1991e0a1ad4785402b80563aea004c6cd001105ee14c894282c7175408c40d9802e004402991d50e3e03620a3c991123a06c44c4412b80521daa075c0eb0e3d048e017807481ff09c40b040cfaac23a92048c367197d02161358188805309ac014400380060214a2880b4810b000c0d281550121000e0aa81a5000601540b94003800600d40888d3703da0214594826500ae048a042c00301fe34dc01a8fff23b613ac2c8800b041a0894123815f02ca04340008f2b1a6e0afc735852903da00d40888373028e323404282310476033c76740ff809600541168f3681bf12040b480ff12f1032e119810c809308cc1144003834a05cc001815500a9000e0b980050532012400180a3859a0892001c173000a0a647ff84eb220a36342c89003105e3ecc7ca8d33010e191c01a826500ae08a400182bf28a6033c06f8a9f04620a049ae4049895e06940438091000600148ed94cd13be262c02482ad000a4bb44178fe91066217c7ff80a310321adc76940a389d60014767815701c101263cb89e3001e192479c86b11e6d000e0d2800525da20bc7f4883310e6476c2c88fff09d6021c01a86a5017e08c404880030092099402b84af13de262c11480cf0305012600292ed105e3fa441988730d4a02fc02181a5010e0244002800f0145000e0d2800525da20bc7f4883310e61a9405f823123b616447ff84eb010e02440018a732af9000e1e5800525da20bc7f4883310e61a9405f823b0462476c2c88fff09d600d436486df0256000c132805700920ab4114898b0e861cf4266850c800700148ed85930002160c976882f1fd220cc43980bf047620ac4698fff09da13bc040848302f6058c76880cb0a4e219c2b7800282f7000476541638102001476885270f3e000c433412b82ae0ca47674123828e08a2051c03503e615ec0518fff11ce0a64594813d1aa211b40dd40a3884a1a94976883310e620bc7f480bf0462476c2c884eb03e615ec051805704ca00d41198229019f3feca3b40bf8632)) (q (ReplayFast.packedGroup 6 0x4c407386af01223ffc0318423072e011422a889703de17f200cc0070336005425c92ed105e3ecc0068ea11f2a47c48ed85911d4e3a8c73f86c31d4900360cd8019005e006c00a8e93049a00a40188dc9134e20cc469882b097206e475291db0b22002c019802d1d46500c433862f0d563a841ef800d0dbe12bc7218ba916b207dc59e4033806a027473f91d328a23a82018d4f320de00b2017c0071c9e3a9a016c1cd1d4900a60888e988033006400dc0071d4d006600a84d502223a4c36c86cd0dbe3a8c74c8ea502363a8200ac04b002a08b4752401386ee0e1c0b5401186fe0dc402e400780260a349b08013000e006c14687bf003218ec0f0866f0ce21b54008800502d255f401782148023004400d8019000e004c146863b0ce204447c5866f0daa2a9c3df81e1005a012c05694c50aa600a44d6401980260a34072801900e6004c00d83628053021401483a902450066009801b06c60012008c013051a001c00d802d0f7e004401e94bf077e05fc0a980cc8023004c003801b005a0a343df863b0cde1b5400c80ad048e004200cc28d0032012c144800502d255f41df804d036500460038013051a18ec33786d50ce206443df81e11f1601fc00d802d0222043c0969345019a1c8c0c58010805f1efc7d2402d851a04440008003005a040c13a863b1f160abc33786710daa2a9a016c11100060664a79938702022974764401b803600b4009828d006a099402b802f0e7a012411483af041500be3df81e1000e00cc4b0401b805a004c14680070f7e006c0f08961010a00a43f1401b805a004c14687bf003607748dc821080371efc00d8031000a001c00987bf03c200e401783110f9900e60168013051a1efc30d8ed6805b001c3df81e1006600e40188203000a278401640498e7a0e94114403980260a3401c907d00661efc0f091b9002100e601987bf03c2001c060896080670994009828d1f7600d408887bf04d600ec0198029074e00040018229030e066462c86fd0e0208e414c85371f163492019c26b0f7e004c1468265006a41f41cf8049010900464b080078066004c146805b0022001c7dd8dc8800f1efc01a8013051a099402d81dd007200cc7dd8007000a06ac0258177006202b408a832280730e041c1837102fe087c9f68796800f1144009828d00b63eec00887bf007201b40c58797067e3e2c003812f126901b603f826500260a34072805b002200d43df934f078250ac0e981e90f220e2c394872d06b6082c0f9812a8073004c14680e50f7e2bfc02d8fbb020e016c1e080110f7e515ca2980291fe203042f940338022004c01980050972114414c828d00b63eec3df80e503ba00e40388107015601b419f864b0d620fd433189d080e3001c9d58796800f04f419f8f8b00f24d3c8b9917f029a001a01cc011002600cc00284b908a20a3402d8fbb0f7e00e40c58797020e24d419f812f1f1500e6019800500e2004495b883310e6004c14680e50972114402d8fbb0f7e0f0401c833f210203e43c882cd0d621ca439694f1063901c60098033000a0a5400884b908a20a6402d81e502223c0c78b8109067e047401cc3ff07ea24d2019c013051a00cc07280728067004c008807108a2016c0a781110f7e4eec01c874303123afc019403980b600d40188177009602b40c0803880e312e40cd405b80260a349b0805b0342016c009828d01ca00443df8dc91c0215cc358801502fa025407f825080b7004c14680e500b6004c1b1807480b7016c009828d01ca004401a807100ea18ec1468295052212e409f8cdb1d7a27ac72640718022004c0388075800a01ce00a81a680e30a4425c92b710623b44830930f0029016e00981110332040c13a805b05223b1202dc63b1f161e243c78013051a039400880350222316402d84e908e1016e0cc81111bf21ac40088013017a15cc62c810b08a21ddc14687bf00b637d43a487eb122e216498780b480b700d47ba848b0daa4d0430984e300b605b2008c013051a04443df800300e201cc008810301ca0abc0f840118f7e004c038807304721efc009807100e600d4088826500ea005c00880770f1e3e2c19f874b07fe139203bc3c100ae074c3c882290e520d5203ac7bf002601c4039826500ae00d4088807503a6068c1144075815a05943df801300e201cc1e0826500ae000401a8f8b067e14dc1ff870109ce44b2039c00300020a3408882750ed23f747f292a904ce078a038c001051a089c8a7815903c500fe8848f8a805b01c403a401b87560212009c01b032a1efc1358013000604440168647007e01cc68b846504d600d4132822880e705541368187054a0cac1d482bf03ce05e201fc1bd041900b63df826b04da000c0008111005a06f40a581c7015a005c00880dd145644247c58f16805b1efc135826d005a00d401f81c1075203b4056826903fe005c1c5840907e604cc069403f8006000408880db059228ac88484d51e2e197c262402d84d6072c0e28287005a02b2017c07113a9006e00d801300021efc05b8961002600043df80b70036000c0cc802f007e134c30f807300eb1f344c0831313a901ce3df803f000202dc038c7cd0fba1f0c4eb403f8dea1be43df8001016e00fc4f189e50f8e271a01fc0010c32002c05782670a6e070a017c7bf0ea2539430c86070231006e0098195006a) (q (ReplayFast.packedGroup 6 0x6400b8003002648042c894531d46006e00980e31d9d006600280170006004c055813d004200640458fff106620bc275885f1fd21ba40708ece803302ac04393ab06c5004600082330026005c001800500223cdc35780bb012604140184011800e3ce40098005002e474c0018011097a0a6c76740118002004c00b800b00060084044883120c209f40af80110ada06dc75140118002004c0108017000a022441988730086000c900859100d2007c2a08315059a002c13e88e709d603f400c800100761b3402180050bc2002c04386a300360d940118011031e28ec97f80c904a9008e01a803b2906095406e83590135006e04381512906006c9a98254803f004c002801723a63b3a00dc08716520a2c0c682e706e60e9c1d5839f07a603cc523812d0059006600080130086005c47380690bc210a428a81da802f044478b40138026005c36f94e50025005e0038f38802704446ff906f00c2037a000c0130002008c22280b50dbe00e4a2888f48003004c0118001034a00142258019003e08c400b801b006e3c2c9b082c11bd900de9a0806f1f15006e07a811102d2077c0088fbb007607741bb83a1075a084452395350ea63e2a00bc001034a004c002844b003e005c0248022802f03d40e8828d046204440b481df002241bc1588377075a3c2c523801b09d6005c7ff8184803f001c00081a50046004c002844b003211141838041006e007c4be803d032609e4077896d1e1641a4167898312261abc784403d803e00040d28023002600142258019008200dc22283070bc2012c02c81b1035e06b44bb834302b615d405480b9007a00fc06a80a0807b001c00081a50046004c002844b0032007c2228307008200dc2f0804b00b209e44b681b112ee111c0cf803d0ff2011a025c007000206940118013000a112c00c80ed0e3e07641d1803d033e00fa00fc00100260014225801f00460694024c01929c9007e00280430002004c2258f088033001408886a50dbe1b64ad3801920de006c7848b290086005a00dc1111bd605f400f8dee802f00148018833105e21cc7f480be8027008c0888017046a001400981692afa006c36c848100c225e200dc017046a004c0b48005000206942228041006e006c025803e8037001c00b8235002605a42228005060e049cabe83cb0046044400d803d033e17a42f8897b00f62a5200dc235002e004c0b48041006e11140008005060e55f40d2827912da012402c80ed03b1004e01186df003604dc009404b86ae10341a181a9035e056c0758058807f00fc002401b800e17840008235002e0f2c01180f502d61d3c1ab83ad0036067c48f401b846a005c07a816b075a04d400040138222005c11a80230dbe004c0008005088a006c0038235000a013418980230dbe11140008307008200dc13d82770bc20f2c0d280ed00d6076402589b0809b001c01186df088a000411a8005060e010401b827b04f209dc2f083cb034a25b4024805901da01ac0ec896b0097067c01e4049846a010401b8001000a111c22281af06861034208896b008f0e444c04041800a0c34188897c806f1e8c00240138026172200bc023006a044401d814328a6005c0258177029e045412186f329ad005ea2b945327560a6c0b882650046050c9c380170dbe185c26940178c2a008c0888001034a111402e9535075a095400b80b9015a15d401b8561101a0314061403f92d60c4c4d8403d800a25fc1898a0c804b0094a2994570b2208c4a4084888047001c000829d270e380c0038001022208cc0118f1b000e094c01a8ed323a63cd40718148807300d40a4402380020a7401182c506ba00ec01a8445007200fc93486371f16020c04e945704de00f42d485bb1546011c06e8053274100fe0118001053a00d40d28f8b28a6198c3f8807c8073008c01c803d806a027a01cc111145600e401f80228073008c000829d02220694222942b02a61ba42be841d0216131432e84d48047000414e93ab00020a74011803d006d008e0038041023200e400084af0466002c14e835d270e094c01a8111034a111405780ad01ee0a840118045055a514ca2b82430b2254d41d680db028e04f414c92011e4d01160038e028083000414e803d82e200e6000829b053900c6034801f058602ac25e93ab1d9d00be6f9801f1bfd00b695a81828057050c781401b820a016200ccf0b000a05a4240957d12f23634015400d800e3c6a000c00d0002001c08880031e35002619f82b1068100060068173001a00640018111088a000400d804300123c5200dc57b03ae044c07e8111006a000c400802d02ca00840cc8f17200620bc7f4805f0082032c05740098af600d436f94d90375000600681110006200478b800d000204440018801088a15ec00d8019005a057c09e81570332437441988d310563d1c7898e631e0614a409283d110ce3c6400680191002055c222857b0036021c004402d803600840cc8087022e07540568b2903ce03f402080508037059c2094019801a05540068003002b04446f9400d801a00549c38dc8802b00a400a819b001a006406784b925da20cc469882b010e013c24180810796006c31780c710ce166c2c98007195e32cc74f84c70a4e149443f401b800e3a9c0a18ea28033005400c8ea1000e066c25c92ed105e3fa4419881b004200341e594d10086) (ReplayFast.packedGroup 5 0x8d400780010012191c0018dfd002e04140174003800a003400080091032001c00780030c8e011c801829900563a84419882f10623ffc882810510e63fa483084eb0b22019c118800b007a010c79486a5014e09fa005c13d06520262003c001001205bc0238ecc80030024003800500260a640059561044a000416680111da1004e006800f000605f4257820d124608dc07b8161006d002e009800500120a6400384af2ac2000408c823704ca002a009c00500120a64003800d000655847528001801218bc35584af0232176411b86df2006031c10088330b221ddc439801f004a08c416680f1016200fc22184350002203a005c1dd0016003c0068003046600243238e0101f2400c7ff882f23b613ac7f48591007605c459e90a3003a12740ae8231164a0ae452c4007801e002400380452ac2400c14c803110661aac4398012801f0034004906f000a03a40078015003212bc0b194e50476167412781190c3a25e200ad551001f0024323800520de00cc020957d02d225e2006c2330012191c0cc800d002a41bc112800f04ca006c166802d052608ec355802110de3fa4aa88027006601040b4811f007200d401440158332002400a804720060a6401388332ac221cc01686ab0027028c012401184760a449cd8f9b004500260088009002500be088802e800300048534047800205ea01ac03500c9010e00082b6808304440304007800e094a01fc03526a100f6000907e8073000458140378002271a019c111090100c60038f3a805b044478c402b800e3cd2013c1111e290036088800c804b000418d402380020c52010c001062d007e000831e803704447624019800e3b4a00bc11100aa37ca009d4510146001c00994f31c05004e0098003002e53cc6e44017802e0014021957d1f7a37f200bc0010db2001411990a3104e21cc18a831d051a4d846fe80170d5e37b4a858e00802f00d41e5839d0369004e08894f31be500260038111002200240cc8f1b10023a64a288f15023e208487a80fb0055002611980030012001425c91db0b22000c01980048013004c003800501c604141198f8b002e3b4c00581dd004a2cf40044017806a1b640a18cdd1d9a3af40a280688027001c08282330daa005c2c08ed3095e058ca089323002615b476595831c99005e003810501c6094c257816328224c8c2b681bf2b06065c009c0351f1618ec0f585330b5a009a008c0110466001c00080350026001400580170006008400c84bd1652023c47c882f106216447f490611e623ce475184af214641fc00d811904623cac2ec80f10572090c14b401983da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32653 : (runProg 6 (evenMask 217) (s32653,get4 s32653 0) p32653).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4707 := (m.poolC true [50, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h46 h72 h74 h85 h99 h102 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s32653 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R (R Z4890 u8 8) u72 72),Z924,Z924⟩,⟨Z1537,Z5851,Z1537,Z1537⟩,⟨Z2674,(R (R Z7025 u46 46) u110 110),Z2674,Z2674⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3575,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1079 85),(R Z5152 u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1658,Z6156,Z1658,Z1658⟩,⟨Z2827,Z7407,Z2827,Z2827⟩⟩,⟨⟨(R u44 Z574 44),Z3874,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1202,Z5366,Z1202,Z1202⟩,⟨(R u99 Z2211 99),Z6494,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2937 121),Z7685,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z754,(R (R Z4797 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1388 91),Z5497,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2490 57),Z6794,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3180⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),Z5021,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1554 27),Z5954,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2694,Z7092,Z2694,Z2694⟩⟩,⟨⟨(R Z322 u8 8),Z3639,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1115,Z5181,Z1115,Z1115⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6305,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R Z2856 u103 103),(R (R Z7475 u46 46) u110 110),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z639,(R (R Z4740 u8 8) u72 72),Z639,Z639⟩,⟨Z1229,Z5407,Z1229,Z1229⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6556,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2973 121),Z7764,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z775,(R (R (R Z4816 u8 8) u36 36) u72 72),Z775,Z775⟩,⟨(R u91 Z1422 91),Z5596,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2568,Z6843,Z2568,Z2568⟩,Z3231⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z1005,Z5080,Z1005,Z1005⟩,⟨(R u91 Z1597 91),Z6011,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7172,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3780,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1136,Z5213,Z1136,Z1136⟩,⟨(R (R u37 Z1888 37) u38 38),Z6338,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2886,Z7519,Z2886,Z2886⟩⟩,⟨⟨Z674,(R (R Z4763 u8 8) u72 72),Z674,Z674⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5442,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2398,(R (R Z6669 u46 46) u110 110),Z2398,Z2398⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7851,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z809,(R (R Z4846 u8 8) u72 72),Z809,Z809⟩,⟨(R u85 Z1482 85),(R Z5710 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2588,(R (R Z6926 u46 46) u110 110),Z2588,Z2588⟩,Z3265⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3508,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1031,Z5101,Z1031,Z1031⟩,⟨Z1642,(R (R Z6080 u46 46) u110 110),Z1642,Z1642⟩,⟨Z2784,Z7349,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z511 74),Z3825,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1176 85),Z5320,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2100 121),Z6391,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2903,Z7566,Z2903,Z2903⟩⟩,⟨⟨Z725,(R (R Z4781 u8 8) u72 72),Z725,Z725⟩,⟨(R u74 Z1353 74),Z5474,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2427,Z6710,Z2427,Z2427⟩,(R u57 Z3117 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1514,(R Z5778 u36 36),Z1514,Z1514⟩,⟨Z2647,(R (R Z6976 u46 46) u110 110),Z2647,Z2647⟩,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3311,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,(R (R Z4895 u8 8) u72 72),Z930,Z930⟩,⟨Z1541,Z5855,Z1541,Z1541⟩,⟨Z2679,Z7031,Z2679,Z2679⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3593,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5162,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6166,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2831,(R (R Z7428 u46 46) u110 110),Z2831,Z2831⟩⟩,⟨⟨(R u44 Z585 44),Z3880,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1208,Z5372,Z1208,Z1208⟩,⟨(R u44 Z2226 44),Z6518,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2941 121),(R (R Z7719 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z759,(R (R Z4802 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1392 91),Z5505,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2523 121),Z6801,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3193⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),Z5033,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1566 27),Z5974,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2698,(R (R Z7122 u46 46) u110 110),Z2698,Z2698⟩⟩,⟨⟨Z343,Z3665,Z343,Z343⟩,⟨(R u85 Z1124 85),Z5185,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6310,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨Z2861,Z7483,Z2861,Z2861⟩⟩,⟨⟨Z644,(R (R Z4748 u8 8) u72 72),Z644,Z644⟩,⟨Z1236,Z5411,Z1236,Z1236⟩,⟨(R u37 Z2291 37),Z6566,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),(R (R Z7833 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z780,(R (R Z4824 u8 8) u72 72),Z780,Z780⟩,⟨(R u91 Z1426 91),(R Z5613 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2574,(R (R Z6869 u46 46) u110 110),Z2574,Z2574⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1013,Z5085,Z1013,Z1013⟩,⟨Z1615,Z6022,Z1615,Z1615⟩,⟨Z2764,Z7309,Z2764,Z2764⟩⟩,⟨⟨(R u74 Z491 74),Z3794,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1141,Z5219,Z1141,Z1141⟩,⟨(R u37 Z1973 37),Z6354,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u104 Z2891 104),Z7528,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z696 u10 10) u46 46),(R (R Z4767 u8 8) u72 72),(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5451,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2406,Z6676,Z2406,Z2406⟩,(R u44 Z3069 44)⟩,⟨⟨Z816,(R (R Z4850 u8 8) u72 72),Z816,Z816⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨Z2592,(R (R Z6940 u46 46) u110 110),Z2592,Z2592⟩,Z3269⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3539,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1035,Z5127,Z1035,Z1035⟩,⟨Z1646,Z6094,Z1646,Z1646⟩,⟨Z2797,(R (R Z7384 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z541 91),Z3833,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1181,Z5324,Z1181,Z1181⟩,⟨(R Z2112 u97 97),Z6398,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2918 57),(R (R Z7646 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z729,(R (R Z4785 u8 8) u72 72),Z729,Z729⟩,⟨(R u27 Z1368 27),Z5481,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2433 u103 103),Z6726,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u121 Z3137 121)⟩,⟨⟨Z898,(R (R Z4872 u8 8) u72 72),Z898,Z898⟩,⟨Z1520,(R Z5784 u36 36),Z1520,Z1520⟩,⟨Z2652,Z6980,Z2652,Z2652⟩,Z3285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3315,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4900 u8 8) u72 72),Z934,Z934⟩,⟨Z1546,Z5860,Z1546,Z1546⟩,⟨Z2686,Z7068,Z2686,Z2686⟩⟩,⟨⟨Z290,Z3603,Z290,Z290⟩,⟨Z1107,Z5170,Z1107,Z1107⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z6272 u46 46) u110 110),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2836,Z7434,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z602 74),Z3884,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1216,(R Z5378 u36 36),Z1216,Z1216⟩,⟨(R u44 Z2233 44),(R (R Z6545 u46 46) u110 110),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2945 121),Z7728,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z765,(R (R Z4806 u8 8) u72 72),Z765,Z765⟩,⟨(R u27 Z1397 27),Z5540,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2541,(R (R Z6823 u46 46) u110 110),Z2541,Z2541⟩,(R Z3205 u110 110)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z5066,Z989,Z989⟩,⟨(R u91 Z1580 91),Z5990,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2712 37),Z7133,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3719,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1128 85),Z5190,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u99 Z1851 99) 104),(R (R Z6326 u46 46) u110 110),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2868,Z7502,Z2868,Z2868⟩⟩,⟨⟨Z660,(R (R Z4754 u8 8) u72 72),Z660,Z660⟩,⟨Z1245,Z5417,Z1245,Z1245⟩,⟨(R u101 Z2317 101),(R (R Z6658 u46 46) u110 110),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),(R (R Z7837 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z796,(R (R Z4834 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1430 91),Z5659,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2580,(R (R Z6873 u46 46) u110 110),Z2580,Z2580⟩,Z3251⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3470,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1021,Z5091,Z1021,Z1021⟩,⟨Z1626,Z6054,Z1626,Z1626⟩,⟨(R Z2774 u38 38),Z7317,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u74 Z499 74),Z3813,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1155,(R Z5271 u36 36),Z1155,Z1155⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6362,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u104 Z2895 104),(R (R Z7555 u46 46) u110 110),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4771 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1307,Z5462,Z1307,Z1307⟩,⟨Z2411,Z6692,Z2411,Z2411⟩,(R Z3099 u108 108)⟩,⟨⟨(R Z825 u72 72),(R (R Z4855 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1504,Z5749,Z1504,Z1504⟩,⟨Z2616,Z6948,Z2616,Z2616⟩,Z3273⟩⟩,⟨⟨⟨Z182,Z3548,Z182,Z182⟩,⟨Z1039,Z5132,Z1039,Z1039⟩,⟨Z1650,Z6122,Z1650,Z1650⟩,⟨(R Z2804 u102 102),Z7389,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u91 Z550 91),Z3854,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1187 85),Z5346,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2142 u10 10) u46 46),(R (R Z6469 u46 46) u110 110),(R (R Z2142 u10 10) u46 46),(R (R Z2142 u10 10) u46 46)⟩,⟨(R u57 Z2929 57),(R (R Z7674 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z737,(R (R (R Z4789 u8 8) u36 36) u72 72),Z737,Z737⟩,⟨(R u91 Z1379 91),Z5487,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2442 44),Z6769,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z910,(R (R Z4882 u8 8) u72 72),Z910,Z910⟩,⟨Z1527,Z5793,Z1527,Z1527⟩,⟨Z2660,Z6989,Z2660,Z2660⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z4908,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1550,Z5869,Z1550,Z1550⟩,⟨Z2690,Z7084,Z2690,Z2690⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3620,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1111,Z5177,Z1111,Z1111⟩,⟨(R u99 Z1800 99),Z6293,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2847,(R (R Z7447 u46 46) u110 110),Z2847,Z2847⟩⟩,⟨⟨(R Z616 u108 108),Z4707,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1224 u8 8),Z5401,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2242 44),Z6552,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2951 57),(R (R Z7757 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z771,(R (R Z4811 u8 8) u72 72),Z771,Z771⟩,⟨(R u27 Z1401 27),(R Z5548 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2557,Z6827,Z2557,Z2557⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1000,Z5076,Z1000,Z1000⟩,⟨(R u91 Z1590 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2734 101),(R (R Z7160 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3754,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1132,(R Z5198 u36 36),Z1132,Z1132⟩,⟨Z1860,Z6334,Z1860,Z1860⟩,⟨Z2877,Z7510,Z2877,Z2877⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4759 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1251 u72 72),Z5432,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2382,(R (R Z6665 u46 46) u110 110),Z2382,Z2382⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7841 u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4838 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1473 u21 21),Z5691,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2584,Z6880,Z2584,Z2584⟩,Z3260⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3475,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1027,Z5097,Z1027,Z1027⟩,⟨Z1635,Z6064,Z1635,Z1635⟩,⟨(R Z2779 u38 38),Z7339,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u74 Z507 74),Z3820,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z2064,(R (R Z6379 u46 46) u110 110),Z2064,Z2064⟩,⟨(R u104 Z2899 104),Z7562,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z711,(R (R Z4775 u8 8) u72 72),Z711,Z711⟩,⟨(R u74 Z1347 74),(R Z5469 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2418,Z6699,Z2418,Z2418⟩,(R Z3103 u108 108)⟩,⟨⟨Z830,(R (R (R Z4861 u8 8) u36 36) u72 72),Z830,Z830⟩,⟨Z1509,(R Z5771 u36 36),Z1509,Z1509⟩,⟨(R u99 Z2630 99),Z6956,(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3277⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3564,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1070 85),Z5136,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1654,(R (R Z6146 u46 46) u110 110),Z1654,Z1654⟩,⟨Z2811,Z7399,Z2811,Z2811⟩⟩,⟨⟨(R u91 Z558 91),Z3861,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1193,Z5361,Z1193,Z1193⟩,⟨Z2170,Z6478,Z2170,Z2170⟩,⟨(R u121 Z2933 121),Z7678,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z749,(R (R Z4793 u8 8) u72 72),Z749,Z749⟩,⟨(R u91 Z1383 91),Z5492,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2471,Z6783,Z2471,Z2471⟩,Z3160⟩,⟨⟨Z918,(R (R Z4886 u8 8) u72 72),Z918,Z918⟩,⟨Z1533,Z5847,Z1533,Z1533⟩,⟨(R Z2670 u36 36),Z6999,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,(R (R Z4891 u8 8) u72 72),Z925,Z925⟩,⟨Z1538,Z5852,Z1538,Z1538⟩,⟨Z2675,(R (R Z7026 u46 46) u110 110),Z2675,Z2675⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3577,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5154 u36 36),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6158,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2828,Z7408,Z2828,Z2828⟩⟩,⟨⟨Z582,Z3875,Z582,Z582⟩,⟨Z1203,Z5367,Z1203,Z1203⟩,⟨(R u99 Z2214 99),(R (R Z6509 u46 46) u110 110),(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2938 121),(R (R Z7691 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z755,(R (R Z4798 u8 8) u72 72),Z755,Z755⟩,⟨(R u91 Z1389 91),Z5498,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2499 57),Z6795,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R Z3181 u46 46)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z5022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1558 27),Z5958,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2695,Z7093,Z2695,Z2695⟩⟩,⟨⟨(R Z323 u8 8),Z3641,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1117 u21 21),Z5182,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6306,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R Z2857 u103 103),(R (R Z7476 u46 46) u110 110),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z640,(R (R (R Z4741 u8 8) u36 36) u72 72),Z640,Z640⟩,⟨Z1231,Z5408,Z1231,Z1231⟩,⟨Z2276,Z6558,Z2276,Z2276⟩,⟨(R u121 Z2974 121),Z7765,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z776,(R (R Z4819 u8 8) u72 72),Z776,Z776⟩,⟨(R u91 Z1423 91),Z5601,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2570,Z6844,Z2570,Z2570⟩,Z3233⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,Z5082,Z1006,Z1006⟩,⟨(R u91 Z1598 91),Z6014,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7301 u46 46) u110 110),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z3786,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1138,Z5214,Z1138,Z1138⟩,⟨(R u101 Z1901 101),Z6339,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2887,Z7520,Z2887,Z2887⟩⟩,⟨⟨Z679,(R (R Z4764 u8 8) u72 72),Z679,Z679⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5443,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2401,(R (R Z6670 u46 46) u110 110),Z2401,Z2401⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z810,(R (R Z4847 u8 8) u72 72),Z810,Z810⟩,⟨Z1483,Z5728,Z1483,Z1483⟩,⟨Z2589,Z6928,Z2589,Z2589⟩,Z3266⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3509,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1032,Z5103,Z1032,Z1032⟩,⟨Z1643,Z6086,Z1643,Z1643⟩,⟨Z2790,(R (R Z7356 u46 46) u110 110),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z518 27),Z3827,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1177 85),Z5321,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2102 121),Z6392,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u104 Z2904 104),Z7633,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z726,(R (R Z4782 u8 8) u72 72),Z726,Z726⟩,⟨Z1355,Z5478,Z1355,Z1355⟩,⟨(R Z2429 u103 103),Z6719,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1515,(R Z5779 u36 36),Z1515,Z1515⟩,⟨Z2648,Z6977,Z2648,Z2648⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3312,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,(R (R Z4897 u8 8) u72 72),Z931,Z931⟩,⟨Z1542,Z5856,Z1542,Z1542⟩,⟨Z2680,Z7033,Z2680,Z2680⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3596,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5163,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1737 u38 38),Z6246,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2832,Z7430,Z2832,Z2832⟩⟩,⟨⟨(R u74 Z592 74),Z3881,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1210,(R Z5375 u36 36),Z1210,Z1210⟩,⟨(R u44 Z2227 44),Z6520,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2942 121),(R (R Z7720 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z761,(R (R (R Z4803 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨(R u91 Z1393 91),Z5506,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2525 121),Z6803,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z5039,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1570 27),Z5982,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2699,Z7124,Z2699,Z2699⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3668,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z5187,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u99 Z1847 99),Z6311,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2863,Z7484,Z2863,Z2863⟩⟩,⟨⟨Z647,(R (R Z4751 u8 8) u72 72),Z647,Z647⟩,⟨Z1238,Z5412,Z1238,Z1238⟩,⟨(R u37 Z2294 37),(R (R Z6654 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2978 121),(R (R Z7834 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z781,(R (R Z4825 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1427 91),Z5636,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2577,(R (R Z6870 u46 46) u110 110),Z2577,Z2577⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z5086,Z1016,Z1016⟩,⟨Z1620,Z6026,Z1620,Z1620⟩,⟨Z2766,Z7310,Z2766,Z2766⟩⟩,⟨⟨(R u74 Z496 74),Z3799,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1147,Z5221,Z1147,Z1147⟩,⟨(R u37 Z1974 37),Z6358,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2892,(R (R Z7552 u46 46) u110 110),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4768 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5452,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2407,Z6678,Z2407,Z2407⟩,Z3074⟩,⟨⟨Z819,(R (R Z4851 u8 8) u72 72),Z819,Z819⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨Z2593,Z6942,Z2593,Z2593⟩,Z3270⟩⟩,⟨⟨⟨Z175,Z3545,Z175,Z175⟩,⟨Z1036,(R Z5128 u36 36),Z1036,Z1036⟩,⟨Z1647,Z6098,Z1647,Z1647⟩,⟨(R Z2800 u102 102),(R (R Z7385 u46 46) u110 110),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u91 Z544 91),Z3835,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1183,Z5325,Z1183,Z1183⟩,⟨Z2117,Z6399,Z2117,Z2117⟩,⟨(R u57 Z2925 57),Z7648,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z731,(R (R Z4786 u8 8) u72 72),Z731,Z731⟩,⟨(R u27 Z1369 27),Z5484,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2434 u103 103),Z6728,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u121 Z3138 121)⟩,⟨⟨Z904,(R (R Z4874 u8 8) u72 72),Z904,Z904⟩,⟨Z1521,(R Z5785 u36 36),Z1521,Z1521⟩,⟨Z2654,Z6982,Z2654,Z2654⟩,Z3290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z4901 u8 8) u72 72),Z935,Z935⟩,⟨Z1547,Z5861,Z1547,Z1547⟩,⟨Z2687,Z7071,Z2687,Z2687⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3613,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,Z5171,Z1108,Z1108⟩,⟨(R (R Z1761 u97 97) u102 102),Z6276,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2839,(R (R Z7438 u46 46) u110 110),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z603 74),Z3886,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1219,(R Z5379 u36 36),Z1219,Z1219⟩,⟨(R u44 Z2235 44),(R (R Z6546 u46 46) u110 110),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2947 57),(R (R Z7754 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z766,(R (R Z4807 u8 8) u72 72),Z766,Z766⟩,⟨(R u27 Z1398 27),(R Z5545 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2547,Z6824,Z2547,Z2547⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3378,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,Z5067,Z990,Z990⟩,⟨(R u91 Z1584 91),Z5991,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2714 37),Z7134,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3727,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1129 85),Z5191,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u99 Z1854 99),(R (R Z6327 u46 46) u110 110),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2870,(R (R Z7506 u46 46) u110 110),Z2870,Z2870⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4756 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1248 u72 72),(R Z5421 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2320 101),(R (R Z6660 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R (R Z7838 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4835 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨Z2581,Z6874,Z2581,Z2581⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3471,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1022,(R Z5092 u36 36),Z1022,Z1022⟩,⟨Z1628,Z6056,Z1628,Z1628⟩,⟨(R Z2776 u38 38),Z7318,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u74 Z501 74),Z3816,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1156,(R Z5273 u36 36),Z1156,Z1156⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6363,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨Z2896,(R (R Z7556 u46 46) u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4772 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1330 u10 10),(R Z5465 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2412,Z6694,Z2412,Z2412⟩,Z3100⟩,⟨⟨(R Z827 u72 72),(R (R Z4856 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1505,Z5750,Z1505,Z1505⟩,⟨(R Z2618 u35 35),Z6949,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3274⟩⟩,⟨⟨⟨Z187,Z3550,Z187,Z187⟩,⟨Z1040,Z5133,Z1040,Z1040⟩,⟨Z1651,Z6126,Z1651,Z1651⟩,⟨(R Z2805 u102 102),Z7390,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z554 91),Z3858,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1188 85),(R Z5353 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u74 Z2152 74),(R (R Z6471 u46 46) u110 110),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2930 121),(R (R Z7675 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z739,(R (R Z4790 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1380 91),Z5488,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2454 44),(R (R Z6773 u46 46) u110 110),(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z911,(R (R Z4883 u8 8) u72 72),Z911,Z911⟩,⟨Z1528,Z5799,Z1528,Z1528⟩,⟨Z2662,(R (R Z6995 u46 46) u110 110),Z2662,Z2662⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4957,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1551,Z5870,Z1551,Z1551⟩,⟨Z2691,Z7085,Z2691,Z2691⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3632,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1112,Z5178,Z1112,Z1112⟩,⟨(R u99 Z1801 99),Z6294,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2850,Z7449,Z2850,Z2850⟩⟩,⟨⟨Z618,(R (R Z4735 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1225 u8 8),Z5403,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6553,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R (R Z7758 u46 46) u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z772,(R (R Z4812 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1402 27),Z5587,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2558,Z6829,Z2558,Z2558⟩,(R Z3210 u110 110)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3385,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1001,Z5077,Z1001,Z1001⟩,⟨(R u91 Z1591 91),(R (R Z6007 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7161 u46 46) u110 110),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3756,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1133,Z5199,Z1133,Z1133⟩,⟨(R u104 Z1863 104),Z6335,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2880 u40 40),Z7512,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4760 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1252 u72 72),Z5436,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2388,(R (R Z6666 u46 46) u110 110),Z2388,Z2388⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7842 u46 46) u110 110),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4840 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1475 85),Z5693,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2585,Z6881,Z2585,Z2585⟩,Z3262⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3489,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1028,Z5098,Z1028,Z1028⟩,⟨Z1636,(R (R Z6077 u46 46) u110 110),Z1636,Z1636⟩,⟨Z2780,Z7340,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z508 74),Z3822,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1170 u21 21),Z5312,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2067 57),(R (R Z6380 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2900,Z7563,Z2900,Z2900⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4776 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1348,(R Z5470 u36 36),Z1348,Z1348⟩,⟨Z2420,Z6702,Z2420,Z2420⟩,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1510,(R Z5774 u36 36),Z1510,Z1510⟩,⟨(R u99 Z2632 99),Z6957,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3278⟩⟩,⟨⟨⟨Z191,Z3566,Z191,Z191⟩,⟨(R u85 Z1072 85),Z5137,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1655,(R (R Z6147 u46 46) u110 110),Z1655,Z1655⟩,⟨Z2813,Z7400,Z2813,Z2813⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨Z1194,(R Z5363 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2177 44),Z6482,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2934 121),Z7679,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z751,(R (R Z4794 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1384 91),Z5493,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u104 Z2481 104),(R (R Z6787 u46 46) u110 110),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3167⟩,⟨⟨Z920,(R (R Z4887 u8 8) u72 72),Z920,Z920⟩,⟨Z1534,Z5848,Z1534,Z1534⟩,⟨(R Z2671 u36 36),(R (R Z7022 u46 46) u110 110),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3309,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,(R (R Z4893 u8 8) u72 72),Z927,Z927⟩,⟨Z1539,Z5853,Z1539,Z1539⟩,⟨Z2677,Z7027,Z2677,Z2677⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3589,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5155 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨Z2829,Z7409,Z2829,Z2829⟩⟩,⟨⟨(R u44 Z583 44),Z3876,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1205,Z5370,Z1205,Z1205⟩,⟨(R Z2219 u108 108),(R (R Z6510 u46 46) u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2939 121),Z7693,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z757,(R (R Z4799 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1390 91),Z5500,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2516 121),Z6796,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),Z5026,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1564 27),Z5970,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2696,Z7094,Z2696,Z2696⟩⟩,⟨⟨(R Z324 u8 8),Z3661,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1122 85),Z5183,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6307,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2859,(R (R Z7477 u46 46) u110 110),Z2859,Z2859⟩⟩,⟨⟨Z642,(R (R Z4744 u8 8) u72 72),Z642,Z642⟩,⟨Z1232,Z5409,Z1232,Z1232⟩,⟨(R u37 Z2287 37),Z6560,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2975 121),Z7766,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z777,(R (R Z4822 u8 8) u72 72),Z777,Z777⟩,⟨(R u91 Z1424 91),Z5604,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2571,Z6845,Z2571,Z2571⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3441,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1008,Z5083,Z1008,Z1008⟩,⟨Z1606,Z6016,Z1606,Z1606⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7303,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u74 Z486 74),Z3787,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1139,Z5215,Z1139,Z1139⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6340,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u104 Z2888 104),(R (R Z7525 u46 46) u110 110),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z685,(R (R Z4765 u8 8) u72 72),Z685,Z685⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5445,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2403,(R (R Z6672 u46 46) u110 110),Z2403,Z2403⟩,Z3052⟩,⟨⟨Z813,(R (R Z4848 u8 8) u72 72),Z813,Z813⟩,⟨(R u85 Z1487 85),Z5734,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2590,Z6934,Z2590,Z2590⟩,Z3267⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3528,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1033,(R Z5105 u36 36),Z1033,Z1033⟩,⟨Z1644,Z6088,Z1644,Z1644⟩,⟨Z2792,Z7358,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z531 27),Z3829,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1178 85),Z5322,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),Z6394,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u104 Z2905 104),(R (R Z7637 u46 46) u110 110),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z727,(R (R Z4783 u8 8) u72 72),Z727,Z727⟩,⟨(R u27 Z1362 27),Z5479,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2430 u103 103),Z6720,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u121 Z3132 121)⟩,⟨⟨Z883,(R (R (R Z4867 u8 8) u36 36) u72 72),Z883,Z883⟩,⟨Z1516,(R Z5780 u36 36),Z1516,Z1516⟩,⟨Z2649,Z6978,Z2649,Z2649⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3313,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R (R Z4898 u8 8) u72 72),Z932,Z932⟩,⟨Z1543,Z5857,Z1543,Z1543⟩,⟨Z2684,Z7034,Z2684,Z2684⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3599,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1095,Z5165,Z1095,Z1095⟩,⟨Z1752,(R (R Z6269 u46 46) u110 110),Z1752,Z1752⟩,⟨Z2833,Z7431,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z593 74),Z3882,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1212,(R Z5376 u36 36),Z1212,Z1212⟩,⟨(R u44 Z2229 44),Z6526,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2943 121),(R (R Z7721 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z763,(R (R Z4804 u8 8) u72 72),Z763,Z763⟩,⟨Z1394,Z5507,Z1394,Z1394⟩,⟨(R u121 Z2529 121),Z6805,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z5058,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1571 27),Z5986,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2700,Z7126,Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3670,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1126 85),Z5188,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u99 Z1848 99),Z6312,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2864,Z7486,Z2864,Z2864⟩⟩,⟨⟨Z648,(R (R Z4752 u8 8) u72 72),Z648,Z648⟩,⟨Z1240,Z5415,Z1240,Z1240⟩,⟨(R u101 Z2313 101),(R (R Z6656 u46 46) u110 110),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R (R Z7835 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z783,(R (R Z4826 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1428 91),Z5648,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2578,(R (R Z6871 u46 46) u110 110),Z2578,Z2578⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z5088,Z1018,Z1018⟩,⟨Z1621,Z6030,Z1621,Z1621⟩,⟨Z2768,(R (R Z7314 u46 46) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u74 Z497 74),Z3810,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1148,Z5233,Z1148,Z1148⟩,⟨(R u104 Z2054 104),Z6360,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u104 Z2893 104),(R (R Z7553 u46 46) u110 110),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z699,(R (R Z4769 u8 8) u72 72),Z699,Z699⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5453,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2408,Z6688,Z2408,Z2408⟩,Z3089⟩,⟨⟨Z822,(R (R Z4852 u8 8) u72 72),Z822,Z822⟩,⟨Z1501,Z5747,Z1501,Z1501⟩,⟨Z2594,Z6943,Z2594,Z2594⟩,Z3271⟩⟩,⟨⟨⟨Z176,Z3546,Z176,Z176⟩,⟨Z1037,Z5129,Z1037,Z1037⟩,⟨Z1648,Z6112,Z1648,Z1648⟩,⟨(R Z2802 u102 102),(R (R Z7386 u46 46) u110 110),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u91 Z546 91),Z3837,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1184,Z5326,Z1184,Z1184⟩,⟨(R u44 Z2119 44),Z6450,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2926 57),Z7650,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z732,(R (R Z4787 u8 8) u72 72),Z732,Z732⟩,⟨(R u27 Z1377 27),Z5485,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2435,Z6734,Z2435,Z2435⟩,(R u121 Z3142 121)⟩,⟨⟨Z906,(R (R Z4875 u8 8) u72 72),Z906,Z906⟩,⟨Z1525,(R Z5786 u36 36),Z1525,Z1525⟩,⟨Z2656,(R (R Z6986 u46 46) u110 110),Z2656,Z2656⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R (R Z4902 u8 8) u72 72),Z936,Z936⟩,⟨Z1548,Z5862,Z1548,Z1548⟩,⟨Z2688,(R (R Z7076 u46 46) u110 110),Z2688,Z2688⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3615,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1109,Z5175,Z1109,Z1109⟩,⟨(R (R Z1763 u97 97) u102 102),Z6280,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2841,Z7440,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z605 74),Z3891,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1222 u8 8),(R Z5380 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2236 44),(R (R Z6547 u46 46) u110 110),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2949 57),(R (R Z7755 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z768,(R (R Z4809 u8 8) u72 72),Z768,Z768⟩,⟨(R u27 Z1399 27),(R Z5546 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2553,Z6825,Z2553,Z2553⟩,(R Z3207 u110 110)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3380,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z992,Z5072,Z992,Z992⟩,⟨(R u91 Z1585 91),Z5992,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2729 101),(R (R Z7158 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z406,Z3729,Z406,Z406⟩,⟨(R u85 Z1130 85),Z5192,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 Z1856 104),(R (R Z6328 u46 46) u110 110),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2872,Z7507,Z2872,Z2872⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4757 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1249,Z5428,Z1249,Z1249⟩,⟨(R u101 Z2322 101),(R (R Z6662 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7839 u46 46) u110 110),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4836 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1469 u21 21),Z5675,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2582,Z6875,Z2582,Z2582⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3472,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5093,Z1025,Z1025⟩,⟨Z1629,Z6058,Z1629,Z1629⟩,⟨(R Z2777 u38 38),Z7333,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u74 Z502 74),Z3817,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1157,Z5282,Z1157,Z1157⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R (R Z6377 u46 46) u110 110),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u104 Z2897 104),Z7558,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4773 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1344,(R Z5467 u36 36),Z1344,Z1344⟩,⟨Z2414,Z6697,Z2414,Z2414⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z828 u72 72),(R (R Z4857 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1507,Z5751,Z1507,Z1507⟩,⟨(R u99 Z2623 99),(R (R Z6953 u46 46) u110 110),(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3275⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3551,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1041,Z5134,Z1041,Z1041⟩,⟨Z1652,Z6130,Z1652,Z1652⟩,⟨Z2806,Z7394,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1189 85),Z5354,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u74 Z2163 74),(R (R Z6472 u46 46) u110 110),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2931 121),(R (R Z7676 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z742,(R (R Z4791 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1381 91),Z5489,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u104 Z2469 104),Z6781,(R u104 Z2469 104),(R u104 Z2469 104)⟩,(R u121 Z3150 121)⟩,⟨⟨Z913,(R (R Z4884 u8 8) u72 72),Z913,Z913⟩,⟨Z1530,Z5820,Z1530,Z1530⟩,⟨Z2665,Z6997,Z2665,Z2665⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3341,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z964 91),Z4959,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1552,Z5871,Z1552,Z1552⟩,⟨Z2692,(R (R Z7089 u46 46) u110 110),Z2692,Z2692⟩⟩,⟨⟨Z300,Z3633,Z300,Z300⟩,⟨Z1113,Z5179,Z1113,Z1113⟩,⟨(R u99 Z1811 99),Z6295,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2853 u103 103),Z7450,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z621,(R (R Z4736 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1226 u8 8),Z5404,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6554,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 Z2953 57),Z7759,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z773,(R (R Z4814 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1403 27),Z5591,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2560,(R (R Z6833 u46 46) u110 110),Z2560,Z2560⟩,Z3211⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3386,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1002,(R Z5078 u36 36),Z1002,Z1002⟩,⟨(R u91 Z1592 91),(R (R Z6008 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2738 101),(R (R Z7162 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3757,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1134,Z5202,Z1134,Z1134⟩,⟨(R u37 Z1879 37),Z6336,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2881,(R (R Z7516 u46 46) u110 110),Z2881,Z2881⟩⟩,⟨⟨Z671,(R (R Z4761 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1253 u72 72),Z5440,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2389,(R (R Z6667 u46 46) u110 110),Z2389,Z2389⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7843,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z806,(R (R Z4842 u8 8) u72 72),Z806,Z806⟩,⟨Z1476,Z5700,Z1476,Z1476⟩,⟨Z2586,Z6882,Z2586,Z2586⟩,Z3263⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z1029,Z5099,Z1029,Z1029⟩,⟨Z1640,(R (R Z6078 u46 46) u110 110),Z1640,Z1640⟩,⟨Z2781,Z7341,Z2781,Z2781⟩⟩,⟨⟨(R u74 Z509 74),Z3823,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1174 u21 21),Z5315,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2093 121),Z6389,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2901 104),Z7564,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4777 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u74 Z1350 74),(R Z5472 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2421,Z6704,Z2421,Z2421⟩,(R u57 Z3111 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1511,(R Z5775 u36 36),Z1511,Z1511⟩,⟨(R u99 Z2639 99),Z6971,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3279⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3572,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1073 85),Z5146,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1656,(R (R Z6148 u46 46) u110 110),Z1656,Z1656⟩,⟨Z2815,Z7401,Z2815,Z2815⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨Z1199,Z5364,Z1199,Z1199⟩,⟨(R Z2196 u35 35),Z6486,(R Z2196 u35 35),(R Z2196 u35 35)⟩,⟨(R u121 Z2935 121),Z7682,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z752,(R (R Z4795 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1385 91),Z5494,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2484 u108 108) u110 110),Z6789,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3173⟩,⟨⟨Z921,(R (R Z4888 u8 8) u72 72),Z921,Z921⟩,⟨Z1535,Z5849,Z1535,Z1535⟩,⟨(R Z2672 u36 36),(R (R Z7023 u46 46) u110 110),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3310,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,(R (R Z4894 u8 8) u72 72),Z929,Z929⟩,⟨Z1540,Z5854,Z1540,Z1540⟩,⟨Z2678,Z7028,Z2678,Z2678⟩⟩,⟨⟨Z247,Z3591,Z247,Z247⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5159,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6164,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2830,Z7424,Z2830,Z2830⟩⟩,⟨⟨(R u44 Z584 44),Z3879,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1206,Z5371,Z1206,Z1206⟩,⟨(R u44 Z2224 44),(R (R Z6512 u46 46) u110 110),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2940 121),(R (R Z7718 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z758,(R (R Z4801 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1391 91),Z5502,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2519 121),(R (R Z6800 u46 46) u110 110),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3186⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),Z5029,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1565 27),Z5972,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2697,(R (R Z7112 u46 46) u110 110),Z2697,Z2697⟩⟩,⟨⟨Z326,Z3663,Z326,Z326⟩,⟨(R u85 Z1123 85),Z5184,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6309,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2860,(R (R Z7478 u46 46) u110 110),Z2860,Z2860⟩⟩,⟨⟨Z643,(R (R Z4747 u8 8) u72 72),Z643,Z643⟩,⟨Z1234,Z5410,Z1234,Z1234⟩,⟨(R u37 Z2290 37),Z6562,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2976 121),Z7767,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z778,(R (R Z4823 u8 8) u72 72),Z778,Z778⟩,⟨(R u91 Z1425 91),Z5606,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2573,Z6846,Z2573,Z2573⟩,Z3236⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1011,Z5084,Z1011,Z1011⟩,⟨Z1614,Z6018,Z1614,Z1614⟩,⟨Z2753,Z7308,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z488 74),Z3789,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1140,Z5218,Z1140,Z1140⟩,⟨(R u37 Z1972 37),Z6342,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2889,Z7526,Z2889,Z2889⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R (R Z4766 u8 8) u72 72),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5446,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2404,Z6674,Z2404,Z2404⟩,(R u44 Z3066 44)⟩,⟨⟨Z815,(R (R (R Z4849 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨(R u85 Z1493 85),Z5735,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2591,Z6936,Z2591,Z2591⟩,Z3268⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3536,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1034,Z5113,Z1034,Z1034⟩,⟨Z1645,Z6090,Z1645,Z1645⟩,⟨Z2794,(R (R Z7383 u46 46) u110 110),Z2794,Z2794⟩⟩,⟨⟨Z534,Z3830,Z534,Z534⟩,⟨Z1180,Z5323,Z1180,Z1180⟩,⟨(R u121 Z2109 121),Z6397,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2907,Z7640,Z2907,Z2907⟩⟩,⟨⟨Z728,(R (R Z4784 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1367 27),Z5480,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2432 u103 103),(R (R Z6725 u46 46) u110 110),(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u121 Z3136 121)⟩,⟨⟨Z896,(R (R Z4870 u8 8) u72 72),Z896,Z896⟩,⟨Z1518,(R Z5783 u36 36),Z1518,Z1518⟩,⟨Z2651,Z6979,Z2651,Z2651⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3314,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,(R (R Z4899 u8 8) u72 72),Z933,Z933⟩,⟨Z1544,Z5859,Z1544,Z1544⟩,⟨Z2685,(R (R Z7062 u46 46) u110 110),Z2685,Z2685⟩⟩,⟨⟨(R Z272 u38 38),Z3602,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1106,Z5168,Z1106,Z1106⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z6270 u46 46) u110 110),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2834,Z7432,Z2834,Z2834⟩⟩,⟨⟨Z596,Z3883,Z596,Z596⟩,⟨Z1214,(R Z5377 u36 36),Z1214,Z1214⟩,⟨(R u44 Z2230 44),Z6528,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2944 121),(R (R Z7722 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z764,(R (R Z4805 u8 8) u72 72),Z764,Z764⟩,⟨(R u27 Z1395 27),Z5508,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2537 u97 97),Z6819,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3202⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3375,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z985,Z5065,Z985,Z985⟩,⟨(R u27 Z1572 27),Z5989,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2703 37),(R (R Z7131 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3710,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1127 85),Z5189,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u99 Z1850 99) 104),(R (R Z6325 u46 46) u110 110),(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,⟨Z2866,Z7501,Z2866,Z2866⟩⟩,⟨⟨Z654,(R (R Z4753 u8 8) u72 72),Z654,Z654⟩,⟨Z1242,Z5416,Z1242,Z1242⟩,⟨(R u101 Z2316 101),(R (R Z6657 u46 46) u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),(R (R Z7836 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z789,(R (R Z4827 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1429 91),Z5656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2579,(R (R Z6872 u46 46) u110 110),Z2579,Z2579⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3469,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z5090,Z1019,Z1019⟩,⟨Z1622,Z6046,Z1622,Z1622⟩,⟨Z2771,Z7316,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z498 74),Z3811,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1154,(R Z5258 u36 36),Z1154,Z1154⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6361,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z2894,(R (R Z7554 u46 46) u110 110),Z2894,Z2894⟩⟩,⟨⟨Z700,(R (R Z4770 u8 8) u72 72),Z700,Z700⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5457,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2409,Z6690,Z2409,Z2409⟩,Z3096⟩,⟨⟨(R Z824 u72 72),(R (R Z4853 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1502,Z5748,Z1502,Z1502⟩,⟨Z2595,Z6947,Z2595,Z2595⟩,Z3272⟩⟩,⟨⟨⟨Z181,Z3547,Z181,Z181⟩,⟨Z1038,Z5131,Z1038,Z1038⟩,⟨Z1649,Z6114,Z1649,Z1649⟩,⟨(R Z2803 u102 102),(R (R Z7387 u46 46) u110 110),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u91 Z548 91),Z3839,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1186 85),(R Z5342 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2131 44),Z6454,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2927 57),(R (R Z7673 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z733,(R (R Z4788 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1378 91),Z5486,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2441 44),(R (R Z6742 u46 46) u110 110),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z908,(R (R Z4876 u8 8) u72 72),Z908,Z908⟩,⟨Z1526,Z5789,Z1526,Z1526⟩,⟨Z2658,Z6988,Z2658,Z2658⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),(R (R Z4903 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1549,Z5863,Z1549,Z1549⟩,⟨Z2689,Z7078,Z2689,Z2689⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3616,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1110,Z5176,Z1110,Z1110⟩,⟨(R u99 Z1799 99),Z6282,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2845,Z7442,Z2845,Z2845⟩⟩,⟨⟨Z608,Z3892,Z608,Z608⟩,⟨Z1223,(R Z5381 u36 36),Z1223,Z1223⟩,⟨(R u44 Z2239 44),(R (R Z6548 u46 46) u110 110),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2950 57),(R (R Z7756 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,(R (R Z4810 u8 8) u72 72),Z770,Z770⟩,⟨(R u27 Z1400 27),(R Z5547 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2554,Z6826,Z2554,Z2554⟩,(R Z3208 u110 110)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,Z5073,Z995,Z995⟩,⟨(R u91 Z1586 91),(R (R Z6005 u46 46) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2732 101),(R (R Z7159 u46 46) u110 110),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z417 1),Z3750,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1131 85),Z5193,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 Z1857 104),Z6333,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2874,Z7509,Z2874,Z2874⟩⟩,⟨⟨(R Z668 u69 69),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1250 u72 72),Z5431,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2325 u110 110),(R (R Z6664 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7840 u46 46) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4837 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1470,Z5677,Z1470,Z1470⟩,⟨Z2583,Z6879,Z2583,Z2583⟩,Z3259⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3473,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1026,Z5095,Z1026,Z1026⟩,⟨Z1634,Z6062,Z1634,Z1634⟩,⟨(R Z2778 u38 38),(R (R Z7337 u46 46) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 Z506 74),Z3818,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1158,Z5305,Z1158,Z1158⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R (R Z6378 u46 46) u110 110),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨Z2898,Z7559,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z709 74),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1345 74),(R Z5468 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2415,Z6698,Z2415,Z2415⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z829 u72 72),(R (R Z4858 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1508,(R Z5770 u36 36),Z1508,Z1508⟩,⟨(R u99 Z2626 99),Z6955,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3276⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3563,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1069 85),Z5135,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1653,(R (R Z6145 u46 46) u110 110),Z1653,Z1653⟩,⟨Z2810,Z7395,Z2810,Z2810⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1190 85),Z5357,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2164 u108 108) u110 110),Z6474,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u121 Z2932 121),(R (R Z7677 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z744,(R (R Z4792 u8 8) u72 72),Z744,Z744⟩,⟨(R u91 Z1382 91),Z5491,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 Z2470 104),Z6782,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3158⟩,⟨⟨Z914,(R (R Z4885 u8 8) u72 72),Z914,Z914⟩,⟨Z1531,Z5840,Z1531,Z1531⟩,⟨(R Z2668 u36 36),Z6998,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨(R u91 Z967 91),Z4963,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1553,(R (R Z5930 u46 46) u110 110),Z1553,Z1553⟩,⟨Z2693,Z7091,Z2693,Z2693⟩⟩,⟨⟨(R Z321 u8 8),Z3635,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1114,Z5180,Z1114,Z1114⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6302,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R Z2855 u103 103),(R (R Z7474 u46 46) u110 110),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z622,(R (R Z4738 u8 8) u72 72),Z622,Z622⟩,⟨(R Z1227 u8 8),Z5405,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6555,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2954 57),Z7763,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z774,(R (R Z4815 u8 8) u72 72),Z774,Z774⟩,⟨(R u91 Z1421 91),Z5594,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2563,(R (R Z6842 u46 46) u110 110),Z2563,Z2563⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3388,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,Z5079,Z1003,Z1003⟩,⟨(R u91 Z1596 91),Z6009,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2740 101),Z7167,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3776,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1135,(R Z5212 u36 36),Z1135,Z1135⟩,⟨(R u37 Z1880 37),Z6337,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2883 u40 40),Z7518,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z673,(R (R Z4762 u8 8) u72 72),Z673,Z673⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨Z2392,(R (R Z6668 u46 46) u110 110),Z2392,Z2392⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7845,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z807,(R (R Z4845 u8 8) u72 72),Z807,Z807⟩,⟨(R u85 Z1481 85),Z5703,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2587,(R (R Z6895 u46 46) u110 110),Z2587,Z2587⟩,Z3264⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3495,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1030,Z5100,Z1030,Z1030⟩,⟨Z1641,(R (R Z6079 u46 46) u110 110),Z1641,Z1641⟩,⟨Z2783,(R (R Z7347 u46 46) u110 110),Z2783,Z2783⟩⟩,⟨⟨(R u74 Z510 74),Z3824,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1175 85),Z5318,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2096 121),Z6390,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u104 Z2902 104),Z7565,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z724,(R (R Z4780 u8 8) u72 72),Z724,Z724⟩,⟨Z1351,Z5473,Z1351,Z1351⟩,⟨Z2424,Z6706,Z2424,Z2424⟩,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1513,(R Z5776 u36 36),Z1513,Z1513⟩,⟨Z2642,Z6972,Z2642,Z2642⟩,Z3280⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3574,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1077 85),(R Z5151 u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1657,Z6154,Z1657,Z1657⟩,⟨Z2824,(R (R Z7405 u46 46) u110 110),Z2824,Z2824⟩⟩,⟨⟨Z570,Z3873,Z570,Z570⟩,⟨Z1201,Z5365,Z1201,Z1201⟩,⟨(R u99 Z2207 99),Z6488,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2936 121),Z7683,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z753,(R (R Z4796 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1387 91),Z5496,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2488,Z6790,Z2488,Z2488⟩,(R Z3179 u46 46)⟩,⟨⟨Z922,(R (R Z4889 u8 8) u72 72),Z922,Z922⟩,⟨Z1536,Z5850,Z1536,Z1536⟩,⟨(R Z2673 u36 36),(R (R Z7024 u46 46) u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3305⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32653 ok32653)
